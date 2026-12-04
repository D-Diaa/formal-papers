/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.ShiftedGammaRatio
public import PaperLib.Analysis.SpecialFunctions.StirlingGamma
public import TauCeti.Analysis.SpecialFunctions.Beta.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Cascading Ordered-Simplex Beta Integrals and Gamma-Ratio Bounds

This module develops four interconnected results on Euler's real Gamma function, cascading
ordered-simplex Beta integrals, and Stirling-type factorial bounds:

1. **Monotonicity of unshifted Gamma ratios**: for every `a > 0`, `z ↦ Real.Gamma (z + a) /
   Real.Gamma z` is strictly increasing (and hence monotone nondecreasing) on `(0, ∞)`, obtained
   by specializing `Real.strictMonoOn_shiftedGammaRatio` at shift parameter `b = 0`.
2. **Cascading ordered-simplex Beta integral**: on the open ordered `n`-simplex
   `{0 < x₀ < x₁ < ⋯ < x_{n-1} < t}` with right-neighbor map `x_i⁺ = x_{i+1}` (`i + 1 < n`)
   and `x_{n-1}⁺ = t`, the coupled Beta kernel
   `∏ i, x i ^ α i * (x_i⁺ - x i) ^ β i` is integrable and evaluates to
   `(Γ(α₀ + 1) ∏ i, Γ(β i + 1)) / Γ(∑ α + ∑ β + n + 1) * orderedSimplexBetaGammaFactor n α β *
   t ^ (∑ α + ∑ β + n)` whenever `1 ≤ n`, `0 < t`, `-1 < α₀`, `-1 < β i`, and every
   intermediate cumulative exponent `(∑ i ≤ k, (α i + β i)) + k + 2 + α_{k+1}` is positive.
3. **Stirling Gamma-factorial lower bound and fractional-factorial series**: for every `a > 0`
   and `b : ℝ`, there exist `C > 0` and `N : ℕ` with `C ^ n * (n!) ^ a ≤ Γ(a * n + 1 + b)` for
   all `n ≥ N`, and for every `a > 0` there exist `C, c > 0` with
   `∑' n, x ^ n / (n!) ^ a ≤ C * exp (c * x ^ (1 / a))` for all `x ≥ 0`.
4. **Concrete evaluations and sharpness witnesses**: explicit evaluations in dimensions `n = 1`
   and `n = 2` (at zero exponents), non-monotonicity of `z ↦ Γ(z - 1) / Γ(z)` on `(0, ∞)`, and
   endpoint non-integrability at `n = 1` when `α 0 ≤ -1`.

## Main declarations

* `Real.strictMonoOn_Gamma_add_div_Gamma`, `Real.monotoneOn_Gamma_add_div_Gamma`: strict and
  non-strict monotonicity of `z ↦ Γ(z + a) / Γ(z)` on `(0, ∞)` for `0 < a`.
* `Real.orderedSimplexBetaDomain`, `Real.orderedSimplexBetaDomain_def`,
  `Real.mem_orderedSimplexBetaDomain`: open ordered `n`-simplex bounded by `t`.
* `Real.orderedSimplexBetaNext`, `Real.orderedSimplexBetaNext_def`,
  `Real.orderedSimplexBetaNext_castSucc`, `Real.orderedSimplexBetaNext_last`: right-neighbor
  coordinate map on the ordered simplex.
* `Real.orderedSimplexBetaIntegrand`, `Real.orderedSimplexBetaIntegrand_def`,
  `Real.orderedSimplexBetaIntegral`, `Real.orderedSimplexBetaIntegral_def`,
  `Real.orderedSimplexBetaGammaFactor`: cascading Beta integrand, integral, and Gamma-ratio
  product.
* `Real.integrableOn_Ioo_rpow_mul_sub_rpow`, `Real.integral_Ioo_rpow_mul_sub_rpow_eq`: scaled
  one-dimensional Beta integrability and evaluation on `(0, t)`.
* `Real.integrableOn_orderedSimplexBetaIntegrand`, `Real.orderedSimplexBetaIntegral_eq`:
  multivariate integrability and exact Gamma-quotient evaluation on the ordered `n`-simplex.
* `Real.exists_pow_mul_factorial_rpow_le_Gamma`,
  `Real.exists_tsum_pow_div_factorial_rpow_le_exp`: Stirling Gamma-factorial lower bound and
  stretched-exponential bound for fractional-factorial power series.
* `Real.orderedSimplexBetaIntegral_one`, `Real.orderedSimplexBetaIntegral_two_zero`,
  `Real.not_monotoneOn_Gamma_add_div_Gamma_of_neg`,
  `Real.not_integrableOn_orderedSimplexBetaIntegrand_one_of_le_neg_one`: concrete evaluations
  and boundary sharpness witnesses.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Real

/-! ### Monotonicity of unshifted Gamma ratios -/

/-- For `0 < a`, the Gamma ratio `z ↦ Γ(z + a) / Γ(z)` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_Gamma_add_div_Gamma {a : ℝ} (ha : 0 < a) :
    StrictMonoOn (fun z : ℝ ↦ Gamma (z + a) / Gamma z) (Set.Ioi 0) := by
  have h := strictMonoOn_shiftedGammaRatio (a := a) (b := 0) ha
  have heq : (fun z : ℝ ↦ Gamma (z + a) / Gamma z) = shiftedGammaRatio a 0 := by
    ext z
    simp [shiftedGammaRatio_def, add_comm]
  rw [heq]
  convert h using 2
  ext z
  simp

/-- For `0 < a`, the Gamma ratio `z ↦ Γ(z + a) / Γ(z)` is monotone nondecreasing on `(0, ∞)`. -/
theorem monotoneOn_Gamma_add_div_Gamma {a : ℝ} (ha : 0 < a) :
    MonotoneOn (fun z : ℝ ↦ Gamma (z + a) / Gamma z) (Set.Ioi 0) :=
  (strictMonoOn_Gamma_add_div_Gamma ha).monotoneOn

/-! ### Cascading ordered-simplex Beta integrals -/

/-- The open ordered `n`-simplex `{x : Fin n → ℝ | 0 < x₀ < x₁ < ⋯ < x_{n-1} < t}`. -/
def orderedSimplexBetaDomain (n : ℕ) (t : ℝ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 < x i) ∧ (∀ i j : Fin n, i < j → x i < x j) ∧ ∀ i, x i < t}

/-- Definitional unfolding of `Real.orderedSimplexBetaDomain`. -/
theorem orderedSimplexBetaDomain_def (n : ℕ) (t : ℝ) :
    orderedSimplexBetaDomain n t =
      {x | (∀ i, 0 < x i) ∧ (∀ i j : Fin n, i < j → x i < x j) ∧ ∀ i, x i < t} := rfl

/-- Membership characterization for `Real.orderedSimplexBetaDomain`. -/
@[simp]
theorem mem_orderedSimplexBetaDomain {n : ℕ} {t : ℝ} {x : Fin n → ℝ} :
    x ∈ orderedSimplexBetaDomain n t ↔
      (∀ i, 0 < x i) ∧ (∀ i j : Fin n, i < j → x i < x j) ∧ ∀ i, x i < t := Iff.rfl

/-- The right-neighbor coordinate map on the ordered simplex bounded by `t`: returns
`x_{i + 1}` when `i + 1 < n` and `t` when `i` is the last index. -/
def orderedSimplexBetaNext (n : ℕ) (t : ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  if h : i.1 + 1 < n then x ⟨i.1 + 1, h⟩ else t

/-- Definitional unfolding of `Real.orderedSimplexBetaNext`. -/
theorem orderedSimplexBetaNext_def (n : ℕ) (t : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    orderedSimplexBetaNext n t x i = if h : i.1 + 1 < n then x ⟨i.1 + 1, h⟩ else t := rfl

/-- At an embedded index `i.castSucc : Fin (m + 1)`, the right neighbor is `x i.succ`. -/
@[simp]
theorem orderedSimplexBetaNext_castSucc {m : ℕ} (t : ℝ) (x : Fin (m + 1) → ℝ) (i : Fin m) :
    orderedSimplexBetaNext (m + 1) t x i.castSucc = x i.succ := by
  have h : i.castSucc.1 + 1 < m + 1 := Nat.succ_lt_succ i.2
  rw [orderedSimplexBetaNext_def]
  split_ifs
  rfl

/-- At the final index `Fin.last m : Fin (m + 1)`, the right neighbor is `t`. -/
@[simp]
theorem orderedSimplexBetaNext_last (m : ℕ) (t : ℝ) (x : Fin (m + 1) → ℝ) :
    orderedSimplexBetaNext (m + 1) t x (Fin.last m) = t := by
  simp [orderedSimplexBetaNext_def]

private lemma lt_orderedSimplexBetaNext_of_mem {n : ℕ} {t : ℝ} {x : Fin n → ℝ}
    (hx : x ∈ orderedSimplexBetaDomain n t) (i : Fin n) :
    x i < orderedSimplexBetaNext n t x i := by
  rw [orderedSimplexBetaNext_def]
  split_ifs with h
  · exact hx.2.1 i ⟨i.1 + 1, h⟩ (Nat.lt_succ_self i.1)
  · exact hx.2.2 i

private lemma measurableSet_orderedSimplexBetaDomain (n : ℕ) (t : ℝ) :
    MeasurableSet (orderedSimplexBetaDomain n t) := by
  have heq : orderedSimplexBetaDomain n t =
      (⋂ i : Fin n, {x : Fin n → ℝ | 0 < x i}) ∩
        ((⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i < j), {x : Fin n → ℝ | x i < x j}) ∩
          (⋂ i : Fin n, {x : Fin n → ℝ | x i < t})) := by
    ext x
    simp [orderedSimplexBetaDomain_def]
  rw [heq]
  refine MeasurableSet.inter (MeasurableSet.iInter fun i ↦ measurableSet_lt measurable_const
    (measurable_pi_apply i)) (MeasurableSet.inter ?_ ?_)
  · exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      MeasurableSet.iInter fun _ ↦ measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)
  · exact MeasurableSet.iInter fun i ↦ measurableSet_lt (measurable_pi_apply i) measurable_const

/-- The cascading Beta integrand
`∏ i : Fin n, x i ^ α i * (orderedSimplexBetaNext n t x i - x i) ^ β i`
on the ordered simplex `{0 < x₀ < ⋯ < x_{n-1} < t}`. -/
noncomputable def orderedSimplexBetaIntegrand (n : ℕ) (t : ℝ) (α β : Fin n → ℝ)
    (x : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, x i ^ α i * (orderedSimplexBetaNext n t x i - x i) ^ β i

/-- Definitional unfolding of `Real.orderedSimplexBetaIntegrand`. -/
theorem orderedSimplexBetaIntegrand_def (n : ℕ) (t : ℝ) (α β : Fin n → ℝ) (x : Fin n → ℝ) :
    orderedSimplexBetaIntegrand n t α β x =
      ∏ i : Fin n, x i ^ α i * (orderedSimplexBetaNext n t x i - x i) ^ β i := rfl

private lemma orderedSimplexBetaIntegrand_nonneg {n : ℕ} {t : ℝ} {α β : Fin n → ℝ}
    {x : Fin n → ℝ} (hx : x ∈ orderedSimplexBetaDomain n t) :
    0 ≤ orderedSimplexBetaIntegrand n t α β x := by
  rw [orderedSimplexBetaIntegrand_def]
  refine Finset.prod_nonneg fun i _ ↦ mul_nonneg ?_ ?_
  · exact rpow_nonneg (hx.1 i).le _
  · exact rpow_nonneg (sub_nonneg.mpr (lt_orderedSimplexBetaNext_of_mem hx i).le) _

/-- The cascading Beta integral over `{0 < x₀ < ⋯ < x_{n-1} < t}`. -/
noncomputable def orderedSimplexBetaIntegral (n : ℕ) (t : ℝ) (α β : Fin n → ℝ) : ℝ :=
  ∫ x in orderedSimplexBetaDomain n t, orderedSimplexBetaIntegrand n t α β x

/-- Definitional unfolding of `Real.orderedSimplexBetaIntegral`. -/
theorem orderedSimplexBetaIntegral_def (n : ℕ) (t : ℝ) (α β : Fin n → ℝ) :
    orderedSimplexBetaIntegral n t α β =
      ∫ x in orderedSimplexBetaDomain n t, orderedSimplexBetaIntegrand n t α β x := rfl

/-- The cascading Gamma-ratio product arising from iterated ordered-simplex Beta integration:
`∏ k : Fin (n - 1), Γ((∑ i ≤ k, (α i + β i)) + k + 2 + α_{k+1}) /
Γ((∑ i ≤ k, (α i + β i)) + k + 2)`. -/
noncomputable def orderedSimplexBetaGammaFactor (n : ℕ) (α β : Fin n → ℝ) : ℝ :=
  ∏ k : Fin (n - 1),
    Gamma ((∑ i ∈ Finset.Iic (⟨k.1, by omega⟩ : Fin n), (α i + β i)) +
        (k.1 + 2 : ℝ) + α ⟨k.1 + 1, by omega⟩) /
      Gamma ((∑ i ∈ Finset.Iic (⟨k.1, by omega⟩ : Fin n), (α i + β i)) + (k.1 + 2 : ℝ))

/-- Definitional unfolding of `Real.orderedSimplexBetaGammaFactor`. -/
theorem orderedSimplexBetaGammaFactor_def (n : ℕ) (α β : Fin n → ℝ) :
    orderedSimplexBetaGammaFactor n α β =
      ∏ k : Fin (n - 1),
        Gamma ((∑ i ∈ Finset.Iic (⟨k.1, by omega⟩ : Fin n), (α i + β i)) +
            (k.1 + 2 : ℝ) + α ⟨k.1 + 1, by omega⟩) /
          Gamma ((∑ i ∈ Finset.Iic (⟨k.1, by omega⟩ : Fin n), (α i + β i)) + (k.1 + 2 : ℝ)) :=
  rfl

private lemma rpow_mul_sub_rpow_scale {t p q u : ℝ} (ht : 0 < t) (hu : u ∈ Set.Ioo 0 t) :
    u ^ p * (t - u) ^ q = t ^ (p + q) * ((t⁻¹ * u) ^ p * (1 - t⁻¹ * u) ^ q) := by
  have hu0 : 0 < u := hu.1
  have hut : 0 < t - u := sub_pos.mpr hu.2
  have hsub : 1 - t⁻¹ * u = t⁻¹ * (t - u) := by
    field_simp [ht.ne']
  rw [hsub, mul_rpow (inv_nonneg.mpr ht.le) hu0.le, mul_rpow (inv_nonneg.mpr ht.le) hut.le,
    inv_rpow ht.le, inv_rpow ht.le, rpow_add ht]
  have htp : t ^ p ≠ 0 := (rpow_pos_of_pos ht p).ne'
  have htq : t ^ q ≠ 0 := (rpow_pos_of_pos ht q).ne'
  field_simp [htp, htq]

/-- Scaled one-dimensional Beta integrability on `(0, t)`: for `0 < t`, `-1 < p`, and `-1 < q`,
`u ↦ u ^ p * (t - u) ^ q` is integrable on `Set.Ioo 0 t`. -/
theorem integrableOn_Ioo_rpow_mul_sub_rpow {t p q : ℝ} (ht : 0 < t) (hp : -1 < p) (hq : -1 < q) :
    IntegrableOn (fun u : ℝ ↦ u ^ p * (t - u) ^ q) (Set.Ioo 0 t) := by
  have hunit : IntervalIntegrable (fun s : ℝ ↦ s ^ p * (1 - s) ^ q) volume 0 1 := by
    simpa only [add_sub_cancel_right] using
      TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow (a := p + 1) (b := q + 1)
        (by linarith) (by linarith) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have hscaled : IntervalIntegrable
      (fun u : ℝ ↦ (t⁻¹ * u) ^ p * (1 - t⁻¹ * u) ^ q) volume 0 t := by
    have h := hunit.comp_mul_left (c := t⁻¹)
    simpa [mul_zero, inv_mul_cancel₀ ht.ne'] using h
  have hmul : IntervalIntegrable
      (fun u : ℝ ↦ t ^ (p + q) * ((t⁻¹ * u) ^ p * (1 - t⁻¹ * u) ^ q)) volume 0 t :=
    hscaled.const_mul (t ^ (p + q))
  exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mp hmul).congr_fun
    (fun u hu ↦ (rpow_mul_sub_rpow_scale ht hu).symm) measurableSet_Ioo

/-- Scaled one-dimensional Beta integral on `(0, t)`: for `0 < t`, `-1 < p`, and `-1 < q`,
`∫ u in Set.Ioo 0 t, u ^ p * (t - u) ^ q =
(Γ(p + 1) * Γ(q + 1)) / Γ(p + q + 2) * t ^ (p + q + 1)`. -/
theorem integral_Ioo_rpow_mul_sub_rpow_eq {t p q : ℝ} (ht : 0 < t) (hp : -1 < p) (hq : -1 < q) :
    ∫ u in Set.Ioo 0 t, u ^ p * (t - u) ^ q =
      (Gamma (p + 1) * Gamma (q + 1)) / Gamma (p + q + 2) * t ^ (p + q + 1) := by
  have hunit : (∫ s in (0 : ℝ)..1, s ^ p * (1 - s) ^ q) =
      (Gamma (p + 1) * Gamma (q + 1)) / Gamma (p + q + 2) := by
    have h := TauCeti.integral_rpow_mul_one_sub_rpow (a := p + 1) (b := q + 1)
      (by linarith) (by linarith)
    simp only [add_sub_cancel_right] at h
    rw [ProbabilityTheory.beta] at h
    have hadd : (p + 1) + (q + 1) = p + q + 2 := by ring
    rwa [hadd] at h
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun s : ℝ ↦ s ^ p * (1 - s) ^ q) (a := 0) (b := t) (inv_ne_zero ht.ne')
  rw [mul_zero, inv_mul_cancel₀ ht.ne', inv_inv, smul_eq_mul, hunit] at hcomp
  have hcongr : ∫ u in Set.Ioo 0 t, u ^ p * (t - u) ^ q =
      t ^ (p + q) * ∫ u in (0 : ℝ)..t, (t⁻¹ * u) ^ p * (1 - t⁻¹ * u) ^ q := by
    rw [setIntegral_congr_fun measurableSet_Ioo (fun u hu ↦ rpow_mul_sub_rpow_scale ht hu),
      integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le ht.le]
  have htpow : t ^ (p + q) * t = t ^ (p + q + 1) := by
    symm
    rw [rpow_add ht, rpow_one]
  rw [hcongr, hcomp, ← mul_assoc, htpow, mul_comm]

private lemma orderedSimplexBeta_base {t : ℝ} (ht : 0 < t) {α β : Fin 1 → ℝ}
    (hα₀ : -1 < α ⟨0, by omega⟩) (hβ : ∀ i, -1 < β i) :
    0 < (∑ i, α i) + (∑ i, β i) + (1 : ℕ) + 1 ∧
      IntegrableOn (orderedSimplexBetaIntegrand 1 t α β) (orderedSimplexBetaDomain 1 t) ∧
      orderedSimplexBetaIntegral 1 t α β =
        (Gamma (α ⟨0, by omega⟩ + 1) * ∏ i : Fin 1, Gamma (β i + 1)) /
          Gamma ((∑ i, α i) + (∑ i, β i) + (1 : ℕ) + 1) *
          orderedSimplexBetaGammaFactor 1 α β *
          t ^ ((∑ i, α i) + (∑ i, β i) + (1 : ℕ)) := by
  have hpos : 0 < (∑ i, α i) + (∑ i, β i) + (1 : ℕ) + 1 := by
    simp only [Fin.sum_univ_one, Nat.cast_one]
    have h0 : -1 < α 0 := hα₀
    have hb0 : -1 < β 0 := hβ 0
    linarith
  refine ⟨hpos, ?_⟩
  set e := MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ ℝ)
  have hmp : MeasurePreserving e volume volume :=
    volume_preserving_piUnique (fun _ : Fin 1 ↦ ℝ)
  have hdom : e ⁻¹' Set.Ioo 0 t = orderedSimplexBetaDomain 1 t := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ioo, mem_orderedSimplexBetaDomain, e,
      MeasurableEquiv.piUnique_apply, Fin.forall_fin_one]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun h ↦ absurd h (lt_irrefl 0), h2⟩,
      fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩
  have hfun : ∀ x : Fin 1 → ℝ,
      orderedSimplexBetaIntegrand 1 t α β x =
        (fun u : ℝ ↦ u ^ α 0 * (t - u) ^ β 0) (e x) := by
    intro x
    simp [orderedSimplexBetaIntegrand_def, orderedSimplexBetaNext_def, e]
  have hint1d := integrableOn_Ioo_rpow_mul_sub_rpow ht hα₀ (hβ 0)
  have hint :
      IntegrableOn (orderedSimplexBetaIntegrand 1 t α β) (orderedSimplexBetaDomain 1 t) := by
    rw [← hdom]
    have hcomp := (hmp.integrableOn_comp_preimage e.measurableEmbedding (s := Set.Ioo 0 t)
      (f := fun u : ℝ ↦ u ^ α 0 * (t - u) ^ β 0)).mpr hint1d
    exact hcomp.congr_fun (fun x _ ↦ (hfun x).symm) (e.measurableSet_preimage.mpr measurableSet_Ioo)
  refine ⟨hint, ?_⟩
  rw [orderedSimplexBetaIntegral_def, ← hdom,
    setIntegral_congr_fun (e.measurableSet_preimage.mpr measurableSet_Ioo) (fun x _ ↦ hfun x),
    hmp.setIntegral_preimage_emb e.measurableEmbedding
      (fun u : ℝ ↦ u ^ α 0 * (t - u) ^ β 0) (Set.Ioo 0 t)]
  change ∫ u in Set.Ioo 0 t, u ^ α ⟨0, by omega⟩ * (t - u) ^ β 0 = _
  rw [integral_Ioo_rpow_mul_sub_rpow_eq ht hα₀ (hβ 0)]
  have hgfac : orderedSimplexBetaGammaFactor 1 α β = 1 := by
    simp [orderedSimplexBetaGammaFactor]
  simp only [Fin.sum_univ_one, Fin.prod_univ_one, Nat.cast_one, hgfac, mul_one]
  have hadd2 : α ⟨0, by omega⟩ + β 0 + 2 = α ⟨0, by omega⟩ + β 0 + 1 + 1 := by ring
  rw [hadd2]
  rfl

private lemma orderedSimplexBeta_step_mem_iff {m : ℕ} {t : ℝ} (x : Fin (m + 2) → ℝ) :
    x ∈ orderedSimplexBetaDomain (m + 2) t ↔
      x (Fin.last (m + 1)) ∈ Set.Ioo 0 t ∧
        (fun j : Fin (m + 1) ↦ x j.castSucc) ∈
          orderedSimplexBetaDomain (m + 1) (x (Fin.last (m + 1))) := by
  simp only [mem_orderedSimplexBetaDomain, Set.mem_Ioo]
  constructor
  · rintro ⟨hpos, hmono, hlt⟩
    refine ⟨⟨hpos _, hlt _⟩, fun j ↦ hpos _,
      fun i j hij ↦ hmono _ _ (Fin.castSucc_lt_castSucc_iff.mpr hij),
      fun j ↦ hmono _ _ (Fin.castSucc_lt_last j)⟩
  · rintro ⟨⟨hu0, hut⟩, hypos, hymono, hylt⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i
      induction i using Fin.lastCases with
      | last => exact hu0
      | cast j => exact hypos j
    · intro i j hij
      induction j using Fin.lastCases with
      | last =>
        induction i using Fin.lastCases with
        | last => exact absurd hij (lt_irrefl _)
        | cast i' => exact hylt i'
      | cast j' =>
        induction i using Fin.lastCases with
        | last => exact absurd hij (not_lt.mpr (Fin.le_last _))
        | cast i' => exact hymono i' j' (Fin.castSucc_lt_castSucc_iff.mp hij)
    · intro i
      induction i using Fin.lastCases with
      | last => exact hut
      | cast j => exact (hylt j).trans hut

private lemma orderedSimplexBeta_step_integrand {m : ℕ} {t : ℝ} {α β : Fin (m + 2) → ℝ}
    (x : Fin (m + 2) → ℝ) :
    orderedSimplexBetaIntegrand (m + 2) t α β x =
      orderedSimplexBetaIntegrand (m + 1) (x (Fin.last (m + 1)))
        (fun j ↦ α j.castSucc) (fun j ↦ β j.castSucc) (fun j ↦ x j.castSucc) *
        (x (Fin.last (m + 1)) ^ α (Fin.last (m + 1)) *
          (t - x (Fin.last (m + 1))) ^ β (Fin.last (m + 1))) := by
  rw [orderedSimplexBetaIntegrand_def, Fin.prod_univ_castSucc, orderedSimplexBetaIntegrand_def]
  congr 1
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    congr 2
    rw [orderedSimplexBetaNext_castSucc]
    induction j using Fin.lastCases with
    | last =>
      rw [orderedSimplexBetaNext_last]
      rfl
    | cast k =>
      rw [orderedSimplexBetaNext_castSucc]
      rfl
  · simp [orderedSimplexBetaNext_last]

private lemma sum_Iic_castSucc {m : ℕ} (f : Fin (m + 2) → ℝ) (k : Fin (m + 1)) :
    (∑ i ∈ Finset.Iic (⟨k.1, by omega⟩ : Fin (m + 1)), f i.castSucc) =
      ∑ i ∈ Finset.Iic (⟨k.1, by omega⟩ : Fin (m + 2)), f i := by
  refine Finset.sum_nbij Fin.castSucc ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_Iic, Fin.le_def] at hi ⊢
    exact hi
  · intro i₁ _ i₂ _ h
    exact Fin.castSucc_inj.mp h
  · intro j hj
    rw [Finset.mem_coe, Finset.mem_Iic, Fin.le_def] at hj
    dsimp at hj
    have hk : k.1 < m + 1 := k.2
    refine ⟨⟨j.1, by omega⟩, ?_, ?_⟩
    · rw [Finset.mem_coe, Finset.mem_Iic, Fin.le_def]
      exact hj
    · ext
      rfl
  · intro i _
    rfl

private lemma sum_Iic_last_eq_univ {m : ℕ} (f : Fin (m + 2) → ℝ) :
    (∑ i ∈ Finset.Iic (⟨(Fin.last m).1, by omega⟩ : Fin (m + 2)), f i) =
      ∑ j : Fin (m + 1), f j.castSucc := by
  refine (Finset.sum_nbij Fin.castSucc ?_ ?_ ?_ ?_).symm
  · intro j _
    simp only [Finset.mem_Iic, Fin.le_def, Fin.val_castSucc, Fin.val_last]
    omega
  · intro j₁ _ j₂ _ h
    exact Fin.castSucc_inj.mp h
  · intro i hi
    have hval : i.1 ≤ m := by
      simpa [Finset.mem_Iic, Fin.le_def] using hi
    refine ⟨⟨i.1, by omega⟩, Finset.mem_univ _, ?_⟩
    ext
    rfl
  · intro j _
    rfl

private lemma orderedSimplexBeta_inductive_step {m : ℕ}
    (ih : ∀ {t : ℝ} (ht : 0 < t) {α β : Fin (m + 1) → ℝ}
      (_hα₀ : -1 < α ⟨0, by omega⟩) (_hβ : ∀ i, -1 < β i)
      (_hα : ∀ k : Fin m,
        0 < (∑ i ∈ Finset.Iic (⟨k.1, by omega⟩ : Fin (m + 1)), (α i + β i)) +
          (k.1 + 2 : ℝ) + α ⟨k.1 + 1, by omega⟩),
      0 < (∑ i, α i) + (∑ i, β i) + (m + 1 : ℕ) + 1 ∧
      IntegrableOn (orderedSimplexBetaIntegrand (m + 1) t α β)
        (orderedSimplexBetaDomain (m + 1) t) ∧
      orderedSimplexBetaIntegral (m + 1) t α β =
        (Gamma (α ⟨0, by omega⟩ + 1) * ∏ i : Fin (m + 1), Gamma (β i + 1)) /
          Gamma ((∑ i, α i) + (∑ i, β i) + (m + 1 : ℕ) + 1) *
          orderedSimplexBetaGammaFactor (m + 1) α β *
          t ^ ((∑ i, α i) + (∑ i, β i) + (m + 1 : ℕ)))
    {t : ℝ} (ht : 0 < t) {α β : Fin (m + 2) → ℝ}
    (hα₀ : -1 < α ⟨0, by omega⟩) (hβ : ∀ i, -1 < β i)
    (hα : ∀ k : Fin (m + 1),
      0 < (∑ i ∈ Finset.Iic (⟨k.1, by omega⟩ : Fin (m + 2)), (α i + β i)) +
        (k.1 + 2 : ℝ) + α ⟨k.1 + 1, by omega⟩) :
    0 < (∑ i, α i) + (∑ i, β i) + (m + 2 : ℕ) + 1 ∧
    IntegrableOn (orderedSimplexBetaIntegrand (m + 2) t α β)
      (orderedSimplexBetaDomain (m + 2) t) ∧
    orderedSimplexBetaIntegral (m + 2) t α β =
      (Gamma (α ⟨0, by omega⟩ + 1) * ∏ i : Fin (m + 2), Gamma (β i + 1)) /
        Gamma ((∑ i, α i) + (∑ i, β i) + (m + 2 : ℕ) + 1) *
        orderedSimplexBetaGammaFactor (m + 2) α β *
        t ^ ((∑ i, α i) + (∑ i, β i) + (m + 2 : ℕ)) := by
  classical
  let α' : Fin (m + 1) → ℝ := fun j ↦ α j.castSucc
  let β' : Fin (m + 1) → ℝ := fun j ↦ β j.castSucc
  have hα' : ∀ k : Fin m,
      0 < (∑ i ∈ Finset.Iic (⟨k.1, by omega⟩ : Fin (m + 1)), (α' i + β' i)) +
        (k.1 + 2 : ℝ) + α' ⟨k.1 + 1, by omega⟩ := by
    intro k
    have hk := hα k.castSucc
    have hsum : (∑ i ∈ Finset.Iic (⟨k.1, by omega⟩ : Fin (m + 1)), (α' i + β' i)) =
        ∑ i ∈ Finset.Iic (⟨k.castSucc.1, by omega⟩ : Fin (m + 2)), (α i + β i) :=
      sum_Iic_castSucc (fun i ↦ α i + β i) k.castSucc
    dsimp only [α', β'] at hsum ⊢
    rw [hsum]
    exact hk
  set S : ℝ := (∑ j : Fin (m + 1), α' j) + (∑ j : Fin (m + 1), β' j)
  set P : ℝ := S + (m + 1 : ℕ)
  set C : ℝ := (Gamma (α' ⟨0, by omega⟩ + 1) * ∏ j : Fin (m + 1), Gamma (β' j + 1)) /
    Gamma (P + 1) * orderedSimplexBetaGammaFactor (m + 1) α' β'
  have hP1_pos : 0 < P + 1 := (ih ht hα₀ (fun j ↦ hβ j.castSucc) hα').1
  have hIH : ∀ u ∈ Set.Ioo 0 t,
      IntegrableOn (orderedSimplexBetaIntegrand (m + 1) u α' β')
        (orderedSimplexBetaDomain (m + 1) u) ∧
      orderedSimplexBetaIntegral (m + 1) u α' β' = C * u ^ P :=
    fun u hu ↦ (ih hu.1 hα₀ (fun j ↦ hβ j.castSucc) hα').2
  have hsum_last :
      (∑ i ∈ Finset.Iic (⟨(Fin.last m).1, by omega⟩ : Fin (m + 2)), (α i + β i)) = S := by
    rw [sum_Iic_last_eq_univ (fun i ↦ α i + β i), Finset.sum_add_distrib]
  have hlast_idx : (⟨(Fin.last m).1 + 1, by omega⟩ : Fin (m + 2)) = Fin.last (m + 1) := by
    ext
    simp
  have hlast_pos : 0 < P + α (Fin.last (m + 1)) + 1 := by
    have hlast := hα (Fin.last m)
    rw [hlast_idx] at hlast
    dsimp only [P]
    rw [← hsum_last]
    have hcast : ((m + 1 : ℕ) : ℝ) + 1 = ((Fin.last m).1 + 2 : ℝ) := by
      simp only [Fin.val_last, Nat.cast_add, Nat.cast_one]
      ring
    linarith
  have hsum_α : (∑ i : Fin (m + 2), α i) = (∑ j : Fin (m + 1), α' j) + α (Fin.last (m + 1)) :=
    Fin.sum_univ_castSucc α
  have hsum_β : (∑ i : Fin (m + 2), β i) = (∑ j : Fin (m + 1), β' j) + β (Fin.last (m + 1)) :=
    Fin.sum_univ_castSucc β
  have hexp_eq : (∑ i : Fin (m + 2), α i) + (∑ i : Fin (m + 2), β i) + (m + 2 : ℕ) =
      P + α (Fin.last (m + 1)) + β (Fin.last (m + 1)) + 1 := by
    rw [hsum_α, hsum_β]
    dsimp only [P, S]
    push_cast
    ring
  have hden_eq : (∑ i : Fin (m + 2), α i) + (∑ i : Fin (m + 2), β i) + (m + 2 : ℕ) + 1 =
      P + α (Fin.last (m + 1)) + β (Fin.last (m + 1)) + 2 := by
    rw [hexp_eq]
    ring
  have hden_pos : 0 < (∑ i : Fin (m + 2), α i) + (∑ i : Fin (m + 2), β i) + (m + 2 : ℕ) + 1 := by
    rw [hden_eq]
    have hb_last := hβ (Fin.last (m + 1))
    linarith
  refine ⟨hden_pos, ?_⟩
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) ↦ ℝ) (Fin.last (m + 1))
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (m + 2) ↦ ℝ) (Fin.last (m + 1))
  let F : ℝ × (Fin (m + 1) → ℝ) → ℝ := fun p ↦
    if p.1 ∈ Set.Ioo 0 t ∧ p.2 ∈ orderedSimplexBetaDomain (m + 1) p.1 then
      orderedSimplexBetaIntegrand (m + 1) p.1 α' β' p.2 *
        (p.1 ^ α (Fin.last (m + 1)) * (t - p.1) ^ β (Fin.last (m + 1)))
    else 0
  have he1 : ∀ x : Fin (m + 2) → ℝ, (e x).1 = x (Fin.last (m + 1)) := fun x ↦ by
    simp [e, MeasurableEquiv.piFinSuccAbove_apply]
  have he2 : ∀ x : Fin (m + 2) → ℝ, (e x).2 = fun j : Fin (m + 1) ↦ x j.castSucc := fun x ↦ by
    ext j
    simp [e, MeasurableEquiv.piFinSuccAbove_apply]
    rfl
  have hFe : ∀ x : Fin (m + 2) → ℝ,
      F (e x) = (orderedSimplexBetaDomain (m + 2) t).indicator
        (orderedSimplexBetaIntegrand (m + 2) t α β) x := by
    intro x
    by_cases hx : x ∈ orderedSimplexBetaDomain (m + 2) t
    · have hp : (e x).1 ∈ Set.Ioo 0 t ∧ (e x).2 ∈ orderedSimplexBetaDomain (m + 1) (e x).1 := by
        rw [he1, he2]
        exact (orderedSimplexBeta_step_mem_iff x).mp hx
      rw [Set.indicator_of_mem hx]
      dsimp only [F]
      split_ifs
      rw [he1, he2, orderedSimplexBeta_step_integrand x]
    · have hp : ¬ ((e x).1 ∈ Set.Ioo 0 t ∧
          (e x).2 ∈ orderedSimplexBetaDomain (m + 1) (e x).1) := by
        rw [he1, he2, ← orderedSimplexBeta_step_mem_iff x]
        exact hx
      rw [Set.indicator_of_notMem hx]
      dsimp only [F]
      split_ifs
      rfl
  have hF_nonneg : ∀ p, 0 ≤ F p := by
    intro ⟨u, y⟩
    dsimp only [F]
    split_ifs with hp
    · refine mul_nonneg (orderedSimplexBetaIntegrand_nonneg hp.2) (mul_nonneg ?_ ?_)
      · exact rpow_nonneg hp.1.1.le _
      · exact rpow_nonneg (sub_nonneg.mpr hp.1.2.le) _
    · exact le_rfl
  have hF_meas : Measurable F := by
    have hset : MeasurableSet
        {p : ℝ × (Fin (m + 1) → ℝ) |
          p.1 ∈ Set.Ioo 0 t ∧ p.2 ∈ orderedSimplexBetaDomain (m + 1) p.1} := by
      have hpre : {p : ℝ × (Fin (m + 1) → ℝ) |
          p.1 ∈ Set.Ioo 0 t ∧ p.2 ∈ orderedSimplexBetaDomain (m + 1) p.1} =
          e.symm ⁻¹' orderedSimplexBetaDomain (m + 2) t := by
        ext p
        rw [Set.mem_preimage, orderedSimplexBeta_step_mem_iff, ← he1 (e.symm p),
          ← he2 (e.symm p), e.apply_symm_apply p]
        rfl
      rw [hpre]
      exact e.symm.measurable (measurableSet_orderedSimplexBetaDomain (m + 2) t)
    refine Measurable.ite hset ?_ measurable_const
    refine Measurable.mul ?_ (Measurable.mul ?_ ?_)
    · unfold orderedSimplexBetaIntegrand
      refine Finset.measurable_prod _ fun j _ ↦ Measurable.mul ?_ ?_
      · exact ((measurable_pi_apply j).comp measurable_snd).pow_const (α' j)
      · have hnext : Measurable fun p : ℝ × (Fin (m + 1) → ℝ) ↦
            orderedSimplexBetaNext (m + 1) p.1 p.2 j := by
          unfold orderedSimplexBetaNext
          split_ifs with h
          · exact (measurable_pi_apply (⟨j.1 + 1, h⟩ : Fin (m + 1))).comp measurable_snd
          · exact measurable_fst
        exact (hnext.sub ((measurable_pi_apply j).comp measurable_snd)).pow_const (β' j)
    · exact measurable_fst.pow_const _
    · exact (measurable_const.sub measurable_fst).pow_const _
  have hslice_mem : ∀ {u : ℝ}, u ∈ Set.Ioo 0 t →
      (fun y : Fin (m + 1) → ℝ ↦ F (u, y)) =
        (orderedSimplexBetaDomain (m + 1) u).indicator
          (fun y ↦ orderedSimplexBetaIntegrand (m + 1) u α' β' y *
            (u ^ α (Fin.last (m + 1)) * (t - u) ^ β (Fin.last (m + 1)))) := by
    intro u hu
    ext y
    by_cases hy : y ∈ orderedSimplexBetaDomain (m + 1) u
    · rw [Set.indicator_of_mem hy]
      dsimp only [F]
      split_ifs with h
      · rfl
      · exact absurd ⟨hu, hy⟩ h
    · rw [Set.indicator_of_notMem hy]
      dsimp only [F]
      split_ifs with h
      · exact absurd h.2 hy
      · rfl
  have hslice_notMem : ∀ {u : ℝ}, u ∉ Set.Ioo 0 t →
      (fun y : Fin (m + 1) → ℝ ↦ F (u, y)) = 0 := by
    intro u hu
    ext y
    dsimp only [F]
    split_ifs with h
    · exact absurd h.1 hu
    · rfl
  have hinner_int : ∀ u : ℝ, Integrable (fun y : Fin (m + 1) → ℝ ↦ F (u, y)) volume := by
    intro u
    by_cases hu : u ∈ Set.Ioo 0 t
    · rw [hslice_mem hu]
      exact (integrable_indicator_iff (measurableSet_orderedSimplexBetaDomain (m + 1) u)).mpr
        ((hIH u hu).1.mul_const _)
    · rw [hslice_notMem hu]
      exact integrable_zero _ _ _
  have hinner_val : ∀ u : ℝ,
      ∫ y : Fin (m + 1) → ℝ, F (u, y) =
        (Set.Ioo 0 t).indicator
          (fun u ↦ C * (u ^ (P + α (Fin.last (m + 1))) *
            (t - u) ^ β (Fin.last (m + 1)))) u := by
    intro u
    by_cases hu : u ∈ Set.Ioo 0 t
    · rw [hslice_mem hu, integral_indicator (measurableSet_orderedSimplexBetaDomain (m + 1) u),
        integral_mul_const, ← orderedSimplexBetaIntegral_def, (hIH u hu).2,
        Set.indicator_of_mem hu, mul_assoc, ← mul_assoc (u ^ P), ← rpow_add hu.1]
    · rw [hslice_notMem hu]
      simp [Set.indicator_of_notMem hu]
  have houter_int : Integrable (fun u : ℝ ↦ ∫ y : Fin (m + 1) → ℝ, ‖F (u, y)‖) volume := by
    have hnorm : (fun u : ℝ ↦ ∫ y : Fin (m + 1) → ℝ, ‖F (u, y)‖) =
        (Set.Ioo 0 t).indicator
          (fun u ↦ C * (u ^ (P + α (Fin.last (m + 1))) *
            (t - u) ^ β (Fin.last (m + 1)))) := by
      ext u
      simp_rw [Real.norm_of_nonneg (hF_nonneg _), hinner_val u]
    rw [hnorm]
    exact (integrable_indicator_iff measurableSet_Ioo).mpr
      ((integrableOn_Ioo_rpow_mul_sub_rpow (p := P + α (Fin.last (m + 1)))
        (q := β (Fin.last (m + 1))) ht (by linarith) (hβ (Fin.last (m + 1)))).const_mul C)
  have hF_int : Integrable F (volume.prod volume) :=
    (integrable_prod_iff hF_meas.aestronglyMeasurable).mpr
      ⟨Filter.Eventually.of_forall hinner_int, houter_int⟩
  have hdom_int : IntegrableOn (orderedSimplexBetaIntegrand (m + 2) t α β)
      (orderedSimplexBetaDomain (m + 2) t) := by
    rw [← integrable_indicator_iff (measurableSet_orderedSimplexBetaDomain (m + 2) t)]
    have hcomp := (hmp.integrable_comp_emb e.measurableEmbedding).mpr hF_int
    exact hcomp.congr (Filter.Eventually.of_forall hFe)
  refine ⟨hdom_int, ?_⟩
  rw [orderedSimplexBetaIntegral_def,
    ← integral_indicator (measurableSet_orderedSimplexBetaDomain (m + 2) t),
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ (hFe x).symm),
    hmp.integral_comp e.measurableEmbedding F, integral_prod F hF_int]
  simp_rw [hinner_val]
  rw [integral_indicator measurableSet_Ioo, integral_const_mul,
    integral_Ioo_rpow_mul_sub_rpow_eq (p := P + α (Fin.last (m + 1)))
      (q := β (Fin.last (m + 1))) ht (by linarith) (hβ (Fin.last (m + 1)))]
  have hprod_β : (∏ i : Fin (m + 2), Gamma (β i + 1)) =
      (∏ j : Fin (m + 1), Gamma (β' j + 1)) * Gamma (β (Fin.last (m + 1)) + 1) :=
    Fin.prod_univ_castSucc (fun i ↦ Gamma (β i + 1))
  have hgfac : orderedSimplexBetaGammaFactor (m + 2) α β =
      orderedSimplexBetaGammaFactor (m + 1) α' β' *
        (Gamma (P + α (Fin.last (m + 1)) + 1) / Gamma (P + 1)) := by
    let g : Fin (m + 1) → ℝ := fun k ↦
      Gamma ((∑ i ∈ Finset.Iic (⟨k.1, by omega⟩ : Fin (m + 2)), (α i + β i)) +
          (k.1 + 2 : ℝ) + α ⟨k.1 + 1, by omega⟩) /
        Gamma ((∑ i ∈ Finset.Iic (⟨k.1, by omega⟩ : Fin (m + 2)), (α i + β i)) +
          (k.1 + 2 : ℝ))
    have hg2 : orderedSimplexBetaGammaFactor (m + 2) α β = ∏ k : Fin (m + 1), g k := rfl
    rw [hg2, Fin.prod_univ_castSucc g, orderedSimplexBetaGammaFactor]
    congr 1
    · refine Finset.prod_congr rfl fun k _ ↦ ?_
      dsimp only [g, α', β']
      rw [← sum_Iic_castSucc (fun i ↦ α i + β i) k.castSucc]
      rfl
    · have hcast : ((Fin.last m).1 + 2 : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 := by
        simp only [Fin.val_last, Nat.cast_add, Nat.cast_one]
        ring
      dsimp only [g]
      rw [hsum_last, hcast, hlast_idx]
      dsimp only [P]
      ring_nf
  have h11 : P + α (Fin.last (m + 1)) + β (Fin.last (m + 1)) + 1 + 1 =
      P + α (Fin.last (m + 1)) + β (Fin.last (m + 1)) + 2 := by ring
  have h0cast : (⟨0, by omega⟩ : Fin (m + 1)).castSucc = (⟨0, by omega⟩ : Fin (m + 2)) := rfl
  rw [hexp_eq, h11, hprod_β, hgfac]
  dsimp only [C, α']
  rw [h0cast]
  have hGP : Gamma (P + 1) ≠ 0 := (Gamma_pos_of_pos hP1_pos).ne'
  field_simp [hGP]

private theorem orderedSimplexBeta_aux (m : ℕ) {t : ℝ} (ht : 0 < t) {α β : Fin (m + 1) → ℝ}
    (hα₀ : -1 < α ⟨0, by omega⟩) (hβ : ∀ i, -1 < β i)
    (hα : ∀ k : Fin m,
      0 < (∑ i ∈ Finset.Iic (⟨k.1, by omega⟩ : Fin (m + 1)), (α i + β i)) +
        (k.1 + 2 : ℝ) + α ⟨k.1 + 1, by omega⟩) :
    0 < (∑ i, α i) + (∑ i, β i) + (m + 1 : ℕ) + 1 ∧
    IntegrableOn (orderedSimplexBetaIntegrand (m + 1) t α β)
      (orderedSimplexBetaDomain (m + 1) t) ∧
    orderedSimplexBetaIntegral (m + 1) t α β =
      (Gamma (α ⟨0, by omega⟩ + 1) * ∏ i : Fin (m + 1), Gamma (β i + 1)) /
        Gamma ((∑ i, α i) + (∑ i, β i) + (m + 1 : ℕ) + 1) *
        orderedSimplexBetaGammaFactor (m + 1) α β *
        t ^ ((∑ i, α i) + (∑ i, β i) + (m + 1 : ℕ)) := by
  induction m generalizing t with
  | zero => exact orderedSimplexBeta_base ht hα₀ hβ
  | succ m ih => exact orderedSimplexBeta_inductive_step ih ht hα₀ hβ hα

/-- **Integrability of the cascading ordered-simplex Beta integrand**: for `1 ≤ n`, `0 < t`,
`-1 < α₀`, `-1 < β i`, and positive intermediate cumulative exponents,
`orderedSimplexBetaIntegrand n t α β` is integrable on `orderedSimplexBetaDomain n t`. -/
theorem integrableOn_orderedSimplexBetaIntegrand {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t)
    {α β : Fin n → ℝ} (hα₀ : -1 < α ⟨0, by omega⟩) (hβ : ∀ i, -1 < β i)
    (hα : ∀ k : Fin (n - 1),
      0 < (∑ i ∈ Finset.Iic (⟨k.1, by omega⟩ : Fin n), (α i + β i)) +
        (k.1 + 2 : ℝ) + α ⟨k.1 + 1, by omega⟩) :
    IntegrableOn (orderedSimplexBetaIntegrand n t α β) (orderedSimplexBetaDomain n t) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact (orderedSimplexBeta_aux m ht hα₀ hβ hα).2.1

/-- **Evaluation of the cascading ordered-simplex Beta integral**: for `1 ≤ n`, `0 < t`,
`-1 < α₀`, `-1 < β i`, and positive intermediate cumulative exponents,
`orderedSimplexBetaIntegral n t α β = (Γ(α₀ + 1) * ∏ i, Γ(β i + 1)) /
Γ(∑ α + ∑ β + n + 1) * orderedSimplexBetaGammaFactor n α β * t ^ (∑ α + ∑ β + n)`. -/
theorem orderedSimplexBetaIntegral_eq {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t)
    {α β : Fin n → ℝ} (hα₀ : -1 < α ⟨0, by omega⟩) (hβ : ∀ i, -1 < β i)
    (hα : ∀ k : Fin (n - 1),
      0 < (∑ i ∈ Finset.Iic (⟨k.1, by omega⟩ : Fin n), (α i + β i)) +
        (k.1 + 2 : ℝ) + α ⟨k.1 + 1, by omega⟩) :
    orderedSimplexBetaIntegral n t α β =
      (Gamma (α ⟨0, by omega⟩ + 1) * ∏ i : Fin n, Gamma (β i + 1)) /
        Gamma ((∑ i, α i) + (∑ i, β i) + n + 1) *
        orderedSimplexBetaGammaFactor n α β *
        t ^ ((∑ i, α i) + (∑ i, β i) + n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact (orderedSimplexBeta_aux m ht hα₀ hβ hα).2.2

/-! ### Stirling Gamma-factorial lower bound and fractional-factorial series -/

private lemma nat_le_two_pow (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · norm_num
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      have h2k : k + 1 ≤ 2 * k := by omega
      calc k + 1 ≤ 2 * k := h2k
        _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (k + 1) := by ring

private lemma factorial_le_pow_self (n : ℕ) : n.factorial ≤ n ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, pow_succ']
    refine Nat.mul_le_mul_left (k + 1) (ih.trans ?_)
    exact Nat.pow_le_pow_left (Nat.le_succ k) k

/-- **Stirling lower bound for `Γ(a * n + 1 + b)`**: for every `a > 0` and `b : ℝ`, there exist
`C > 0` and `N : ℕ` such that `C ^ n * (n!) ^ a ≤ Gamma (a * n + 1 + b)` for all `n ≥ N`. -/
theorem exists_pow_mul_factorial_rpow_le_Gamma {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∃ C > 0, ∃ N : ℕ, ∀ n ≥ N, C ^ n * ((n.factorial : ℝ)) ^ a ≤ Gamma (a * n + 1 + b) := by
  set B : ℝ := max 1 (3 / 2 * a) * 2
  have hB : 1 ≤ B := by
    have : 1 ≤ max 1 (3 / 2 * a) := le_max_left 1 _
    linarith
  set d : ℝ := |b + 1 / 2|
  set C : ℝ := (a / 2) ^ a * B ^ (-d) * exp (-(3 / 2 * a))
  have hC : 0 < C := by
    have : 0 < (a / 2) ^ a := rpow_pos_of_pos (half_pos ha) a
    have : 0 < B ^ (-d) := rpow_pos_of_pos (by linarith) (-d)
    positivity
  refine ⟨C, hC, max 1 ⌈2 * (|1 + b| + 1) / a⌉₊, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left 1 _) hn
  have hn_ceil : ⌈2 * (|1 + b| + 1) / a⌉₊ ≤ n := le_trans (le_max_right 1 _) hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hbound : |1 + b| + 1 ≤ a / 2 * n := by
    have h1 : 2 * (|1 + b| + 1) / a ≤ n := Nat.ceil_le.mp hn_ceil
    have h2 := (div_le_iff₀ ha).mp h1
    linarith
  set t : ℝ := a * n + 1 + b
  have ht_low : a / 2 * n ≤ t := by
    have h1 : -|1 + b| ≤ 1 + b := neg_abs_le (1 + b)
    dsimp only [t]
    linarith
  have ht_one : 1 ≤ t := by
    have : 0 ≤ |1 + b| := abs_nonneg _
    linarith
  have ht_high : t ≤ 3 / 2 * a * n := by
    have h1 : 1 + b ≤ |1 + b| := le_abs_self (1 + b)
    dsimp only [t]
    linarith
  have hst := stirling_le_Gamma_of_one_le ht_one
  have hpi : 1 ≤ sqrt (2 * Real.pi) := by
    rw [one_le_sqrt]
    linarith [pi_gt_three]
  have hsplit : t ^ (t - 1 / 2) = t ^ (a * (n : ℝ)) * t ^ (b + 1 / 2) := by
    rw [← rpow_add (by linarith)]
    congr 1
    dsimp only [t]
    ring
  have hfac_part : ((a / 2) ^ a) ^ n * ((n.factorial : ℝ)) ^ a ≤ t ^ (a * (n : ℝ)) := by
    have h1 : ((n.factorial : ℝ)) ^ a ≤ ((n : ℝ) ^ n) ^ a := by
      refine rpow_le_rpow (Nat.cast_nonneg _) ?_ ha.le
      exact_mod_cast factorial_le_pow_self n
    have h2 : ((n : ℝ) ^ n) ^ a = (n : ℝ) ^ (a * (n : ℝ)) := by
      rw [← rpow_natCast (n : ℝ) n, ← rpow_mul hn_pos.le, mul_comm (n : ℝ) a]
    have h3 : ((a / 2) ^ a) ^ n = (a / 2) ^ (a * (n : ℝ)) := by
      rw [← rpow_natCast ((a / 2) ^ a) n, ← rpow_mul (by positivity)]
    have h4 : (a / 2) ^ (a * (n : ℝ)) * (n : ℝ) ^ (a * (n : ℝ)) ≤ t ^ (a * (n : ℝ)) := by
      rw [← mul_rpow (by positivity) hn_pos.le]
      exact rpow_le_rpow (by positivity) ht_low (by positivity)
    rw [h3]
    exact (mul_le_mul_of_nonneg_left (h1.trans_eq h2) (by positivity)).trans h4
  have hpoly_part : (B ^ (-d)) ^ n ≤ t ^ (b + 1 / 2) := by
    have htBn : t ≤ B ^ n := by
      have hn2 : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast nat_le_two_pow n
      calc t ≤ 3 / 2 * a * n := ht_high
        _ ≤ max 1 (3 / 2 * a) * n := mul_le_mul_of_nonneg_right (le_max_right 1 _) hn_pos.le
        _ ≤ max 1 (3 / 2 * a) * (2 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_left hn2 (by positivity)
        _ ≤ (max 1 (3 / 2 * a)) ^ n * (2 : ℝ) ^ n := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact le_self_pow₀ (le_max_left 1 _) (by omega)
        _ = B ^ n := by rw [← mul_pow]
    have hneg_d : -d ≤ b + 1 / 2 := neg_abs_le _
    have h1 : (B ^ (-d)) ^ n = (B ^ n) ^ (-d) := by
      rw [← rpow_natCast (B ^ (-d)) n, ← rpow_mul (by linarith), ← rpow_natCast B n,
        ← rpow_mul (by linarith), mul_comm (-d) (n : ℝ)]
    have h2 : (B ^ n) ^ (-d) ≤ t ^ (-d) :=
      rpow_le_rpow_of_nonpos (by linarith) htBn (neg_nonpos.mpr (abs_nonneg _))
    have h3 : t ^ (-d) ≤ t ^ (b + 1 / 2) := rpow_le_rpow_of_exponent_le ht_one hneg_d
    rw [h1]
    exact h2.trans h3
  have hexp_part : (exp (-(3 / 2 * a))) ^ n ≤ exp (-t) := by
    rw [← exp_nat_mul]
    refine exp_le_exp.mpr ?_
    nlinarith
  have hCn : C ^ n = ((a / 2) ^ a) ^ n * (B ^ (-d)) ^ n * (exp (-(3 / 2 * a))) ^ n := by
    dsimp only [C]
    rw [mul_pow, mul_pow]
  calc C ^ n * ((n.factorial : ℝ)) ^ a
      = (((a / 2) ^ a) ^ n * ((n.factorial : ℝ)) ^ a) * (B ^ (-d)) ^ n *
          (exp (-(3 / 2 * a))) ^ n := by
        rw [hCn]
        ring
    _ ≤ t ^ (a * (n : ℝ)) * t ^ (b + 1 / 2) * exp (-t) := by
        refine mul_le_mul (mul_le_mul hfac_part hpoly_part (by positivity) (by positivity))
          hexp_part (by positivity) (by positivity)
    _ = 1 * (t ^ (t - 1 / 2) * exp (-t)) := by
        rw [one_mul, hsplit]
    _ ≤ sqrt (2 * Real.pi) * (t ^ (t - 1 / 2) * exp (-t)) :=
        mul_le_mul_of_nonneg_right hpi (by positivity)
    _ = sqrt (2 * Real.pi) * t ^ (t - 1 / 2) * exp (-t) := by ring
    _ ≤ Gamma t := hst

/-- **Stretched-exponential bound for fractional-factorial power series**: for every `a > 0`,
there exist `C > 0` and `c > 0` such that for all `x ≥ 0`, `n ↦ x ^ n / (n!) ^ a` is summable
and `∑' n : ℕ, x ^ n / (n!) ^ a ≤ C * Real.exp (c * x ^ (1 / a))`. -/
theorem exists_tsum_pow_div_factorial_rpow_le_exp {a : ℝ} (ha : 0 < a) :
    ∃ C > 0, ∃ c > 0, ∀ x : ℝ, 0 ≤ x →
      Summable (fun n : ℕ ↦ x ^ n / ((n.factorial : ℝ)) ^ a) ∧
        ∑' n : ℕ, x ^ n / ((n.factorial : ℝ)) ^ a ≤ C * Real.exp (c * x ^ (1 / a)) := by
  refine ⟨2, by norm_num, a * (2 : ℝ) ^ (1 / a), by positivity, fun x hx ↦ ?_⟩
  set y : ℝ := x ^ (1 / a)
  have hy : 0 ≤ y := rpow_nonneg hx (1 / a)
  set z : ℝ := (2 : ℝ) ^ (1 / a) * y
  have hz : 0 ≤ z := by positivity
  have hterm : ∀ n : ℕ,
      x ^ n / ((n.factorial : ℝ)) ^ a ≤ Real.exp (a * (2 : ℝ) ^ (1 / a) * y) * (1 / 2 : ℝ) ^ n := by
    intro n
    have hzn : z ^ n / (n.factorial : ℝ) ≤ Real.exp z := pow_div_factorial_le_exp z hz n
    have hrpow : (z ^ n / (n.factorial : ℝ)) ^ a ≤ (Real.exp z) ^ a :=
      rpow_le_rpow (by positivity) hzn ha.le
    have hya : y ^ a = x := by
      dsimp only [y]
      rw [← rpow_mul hx, one_div_mul_cancel ha.ne', rpow_one]
    have h2a : ((2 : ℝ) ^ (1 / a)) ^ a = 2 := by
      rw [← rpow_mul zero_le_two, one_div_mul_cancel ha.ne', rpow_one]
    have hlhs : (z ^ n / (n.factorial : ℝ)) ^ a =
        (2 : ℝ) ^ n * (x ^ n / ((n.factorial : ℝ)) ^ a) := by
      dsimp only [z]
      rw [div_rpow (by positivity) (Nat.cast_nonneg _), mul_pow,
        mul_rpow (by positivity) (by positivity), ← rpow_natCast ((2 : ℝ) ^ (1 / a)) n,
        ← rpow_mul (by positivity), mul_comm (n : ℝ) a, rpow_mul (by positivity),
        rpow_natCast, h2a, ← rpow_natCast y n, ← rpow_mul hy, mul_comm (n : ℝ) a,
        rpow_mul hy, rpow_natCast, hya, mul_div_assoc]
    have hrhs : (Real.exp z) ^ a = Real.exp (a * (2 : ℝ) ^ (1 / a) * y) := by
      rw [← exp_mul]
      congr 1
      dsimp only [z]
      ring
    rw [hlhs, hrhs] at hrpow
    have hhalf : (1 / 2 : ℝ) ^ n = ((2 : ℝ) ^ n)⁻¹ := by
      rw [one_div, inv_pow]
    rw [hhalf, ← div_eq_mul_inv, le_div_iff₀' (by positivity)]
    exact hrpow
  have hgeom : Summable (fun n : ℕ ↦ Real.exp (a * (2 : ℝ) ^ (1 / a) * y) * (1 / 2 : ℝ) ^ n) :=
    summable_geometric_two.mul_left _
  have hsum : Summable (fun n : ℕ ↦ x ^ n / ((n.factorial : ℝ)) ^ a) :=
    Summable.of_nonneg_of_le (fun n ↦ by positivity) hterm hgeom
  refine ⟨hsum, ?_⟩
  calc ∑' n : ℕ, x ^ n / ((n.factorial : ℝ)) ^ a
      ≤ ∑' n : ℕ, Real.exp (a * (2 : ℝ) ^ (1 / a) * y) * (1 / 2 : ℝ) ^ n :=
        hsum.tsum_le_tsum hterm hgeom
    _ = Real.exp (a * (2 : ℝ) ^ (1 / a) * y) * ∑' n : ℕ, (1 / 2 : ℝ) ^ n :=
        tsum_mul_left
    _ = Real.exp (a * (2 : ℝ) ^ (1 / a) * y) * 2 := by rw [tsum_geometric_two]
    _ = 2 * Real.exp (a * (2 : ℝ) ^ (1 / a) * x ^ (1 / a)) := by ring

/-! ### Concrete evaluations and sharpness witnesses -/

/-- Concrete `n = 1` evaluation of `Real.orderedSimplexBetaIntegral`: for `0 < t`, `-1 < p`, and
`-1 < q`, `orderedSimplexBetaIntegral 1 t (fun _ ↦ p) (fun _ ↦ q) =
(Γ(p + 1) * Γ(q + 1)) / Γ(p + q + 2) * t ^ (p + q + 1)`. -/
theorem orderedSimplexBetaIntegral_one {t p q : ℝ} (ht : 0 < t) (hp : -1 < p) (hq : -1 < q) :
    orderedSimplexBetaIntegral 1 t (fun _ ↦ p) (fun _ ↦ q) =
      (Gamma (p + 1) * Gamma (q + 1)) / Gamma (p + q + 2) * t ^ (p + q + 1) := by
  have h := orderedSimplexBetaIntegral_eq (n := 1) le_rfl ht
    (α := fun _ ↦ p) (β := fun _ ↦ q) hp (fun _ ↦ hq) (fun k ↦ Fin.elim0 k)
  have hgfac : orderedSimplexBetaGammaFactor 1 (fun _ ↦ p) (fun _ ↦ q) = 1 := by
    simp [orderedSimplexBetaGammaFactor]
  rw [h, hgfac]
  simp only [Fin.sum_univ_one, Fin.prod_univ_one, Nat.cast_one, mul_one]
  congr 1
  congr 1
  ring_nf

/-- Concrete `n = 2` simplex volume evaluation at zero exponents: for `0 < t`,
`orderedSimplexBetaIntegral 2 t 0 0 = t ^ 2 / 2`. -/
theorem orderedSimplexBetaIntegral_two_zero {t : ℝ} (ht : 0 < t) :
    orderedSimplexBetaIntegral 2 t 0 0 = t ^ 2 / 2 := by
  have h := orderedSimplexBetaIntegral_eq (n := 2) (by norm_num) ht
    (α := 0) (β := 0) (by norm_num) (fun _ ↦ by norm_num) (fun k ↦ by simp)
  have hgfac : orderedSimplexBetaGammaFactor 2 0 0 = 1 := by
    simp [orderedSimplexBetaGammaFactor]
  have hG3 : Gamma ((3 : ℝ)) = 2 := by
    have : (3 : ℝ) = 2 + 1 := by norm_num
    rw [this, Gamma_add_one two_ne_zero, Gamma_two]
    norm_num
  rw [h, hgfac]
  simp only [Pi.zero_apply, zero_add, Gamma_one, Finset.prod_const_one, mul_one,
    Finset.sum_const_zero, Nat.cast_ofNat]
  norm_num [hG3, rpow_two]
  ring

/-- Sharpness witness for `Real.monotoneOn_Gamma_add_div_Gamma`: at `a = -1`,
`z ↦ Γ(z - 1) / Γ(z)` takes value `1` at `z = 2` and `1 / 2` at `z = 3`, so it is not
monotone nondecreasing on `(0, ∞)`. -/
theorem not_monotoneOn_Gamma_add_div_Gamma_of_neg :
    ¬ MonotoneOn (fun z : ℝ ↦ Gamma (z + (-1)) / Gamma z) (Set.Ioi 0) := by
  intro hmono
  have hle := hmono (show (2 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (show (3 : ℝ) ∈ Set.Ioi 0 by norm_num) (by norm_num : (2 : ℝ) ≤ 3)
  have hG3 : Gamma (3 : ℝ) = 2 := by
    have : (3 : ℝ) = 2 + 1 := by norm_num
    rw [this, Gamma_add_one two_ne_zero, Gamma_two]
    norm_num
  norm_num [Gamma_one, Gamma_two, hG3] at hle

/-- Sharpness witness for `Real.integrableOn_orderedSimplexBetaIntegrand`: for `n = 1` and
`0 < t`, when `α 0 ≤ -1` (in particular at the boundary `α 0 = -1`), the integrand is not
integrable on `orderedSimplexBetaDomain 1 t`. -/
theorem not_integrableOn_orderedSimplexBetaIntegrand_one_of_le_neg_one {t : ℝ} (ht : 0 < t)
    {α β : Fin 1 → ℝ} (hα : α 0 ≤ -1) :
    ¬ IntegrableOn (orderedSimplexBetaIntegrand 1 t α β) (orderedSimplexBetaDomain 1 t) := by
  intro hint
  set e := MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ ℝ)
  have hmp : MeasurePreserving e volume volume :=
    volume_preserving_piUnique (fun _ : Fin 1 ↦ ℝ)
  have hdom : e ⁻¹' Set.Ioo 0 t = orderedSimplexBetaDomain 1 t := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ioo, mem_orderedSimplexBetaDomain, e,
      MeasurableEquiv.piUnique_apply, Fin.forall_fin_one]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun h ↦ absurd h (lt_irrefl 0), h2⟩,
      fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩
  rw [← hdom] at hint
  have hfun : ∀ x : Fin 1 → ℝ,
      orderedSimplexBetaIntegrand 1 t α β x =
        (fun u : ℝ ↦ u ^ α 0 * (t - u) ^ β 0) (e x) := by
    intro x
    simp [orderedSimplexBetaIntegrand_def, orderedSimplexBetaNext_def, e]
  have hint1d : IntegrableOn (fun u : ℝ ↦ u ^ α 0 * (t - u) ^ β 0) (Set.Ioo 0 t) :=
    (hmp.integrableOn_comp_preimage e.measurableEmbedding (s := Set.Ioo 0 t)
      (f := fun u : ℝ ↦ u ^ α 0 * (t - u) ^ β 0)).mp
      (hint.congr_fun (fun x _ ↦ hfun x) (e.measurableSet_preimage.mpr measurableSet_Ioo))
  have hhalf : IntegrableOn (fun u : ℝ ↦ u ^ α 0 * (t - u) ^ β 0) (Set.Ioo 0 (t / 2)) :=
    hint1d.mono_set (Set.Ioo_subset_Ioo_right (by linarith))
  have hcont : ContinuousOn (fun u : ℝ ↦ (t - u) ^ (-(β 0))) (Set.Icc 0 (t / 2)) := by
    refine (continuousOn_const.sub continuousOn_id).rpow_const fun u hu ↦ Or.inl ?_
    dsimp only [Pi.sub_apply, id_eq]
    linarith [hu.2]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have hcancel : IntegrableOn
      (fun u : ℝ ↦ (t - u) ^ (-(β 0)) * (u ^ α 0 * (t - u) ^ β 0)) (Set.Ioo 0 (t / 2)) :=
    hhalf.bdd_mul ((hcont.aestronglyMeasurable measurableSet_Icc).mono_set Set.Ioo_subset_Icc_self)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ hM u (Set.Ioo_subset_Icc_self hu))
  have hpow : IntegrableOn (fun u : ℝ ↦ u ^ α 0) (Set.Ioo 0 (t / 2)) := by
    refine hcancel.congr_fun (fun u hu ↦ ?_) measurableSet_Ioo
    have htu : 0 < t - u := by linarith [hu.2]
    calc (t - u) ^ (-(β 0)) * (u ^ α 0 * (t - u) ^ β 0)
        = u ^ α 0 * ((t - u) ^ (-(β 0)) * (t - u) ^ β 0) := by ring
      _ = u ^ α 0 := by rw [← rpow_add htu, neg_add_cancel, rpow_zero, mul_one]
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff (half_pos ht)] at hpow
  linarith

end Real
