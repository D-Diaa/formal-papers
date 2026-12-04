module

public import PaperLib.Analysis.Approximation.MuntzSzasz
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Complex Müntz–Szász Completeness Theorem in $L^2([0, 1], \mathbb{C})$

This module develops the complex Hilbert-space Müntz–Szász theory on $L^2([0, 1], \mathbb{C})$
for complex power functions $t \mapsto t^s$ with $\mathrm{Re}(s) > -1/2$: Cauchy–Gram
determinant evaluation, finite linear independence, exact $L^2([0, 1], \mathbb{C})$ distance from
$t^z$ to finite spans of complex powers, the sequence-level and arbitrary-set complex Müntz–Szász
completeness characterizations $\sum (2\mathrm{Re}(s) + 1) / |s + 1|^2 = \infty$, and
concrete positive, negative, and non-injective sharpness witnesses.

## Main declarations

* `MeasureTheory.memLp_cpow_two_restrict_Icc`, `MeasureTheory.muntzComplexPowerLp`,
  `MeasureTheory.muntzComplexPowerLp_def`, `MeasureTheory.coeFn_muntzComplexPowerLp`,
  `MeasureTheory.muntzComplexPowerLp_coe_ofReal`, `MeasureTheory.inner_muntzComplexPowerLp`,
  `MeasureTheory.norm_sq_muntzComplexPowerLp`, `MeasureTheory.muntzComplexPowerLp_ne_zero`:
  complex power functions in $L^2([0, 1], \mathbb{C})$, real-exponent comparison, inner products,
  and $L^2$ norms.
* `MeasureTheory.prod_one_add_star_add_eq_ofReal`, `MeasureTheory.prod_one_add_star_add_pos`,
  `MeasureTheory.det_gram_muntzComplexPowerLp`,
  `MeasureTheory.linearIndependent_muntzComplexPowerLp`,
  `MeasureTheory.infDist_muntzComplexPowerLp_span_range`: complex Cauchy–Gram determinant, linear
  independence, and exact $L^2([0, 1], \mathbb{C})$ span distance formula.
* `MeasureTheory.norm_sq_one_add_star_add_sub_norm_sq_sub`,
  `MeasureTheory.norm_sq_add_one_le_norm_sq_one_add_star_add_nat`,
  `MeasureTheory.norm_sq_one_add_star_add_nat_le`,
  `MeasureTheory.topologicalClosure_span_nat_muntzComplexPowerLp`,
  `MeasureTheory.topologicalClosure_span_muntzComplexPowerLp_eq_top_iff`,
  `MeasureTheory.topologicalClosure_span_muntzComplexPowerLp_set_eq_top_iff`,
  `MeasureTheory.topologicalClosure_span_muntzComplexPowerLp_set_eq_top_iff_not_bddAbove`:
  algebraic Szász factor bounds, complex polynomial density, and sequence/set complex Müntz–Szász
  completeness theorems.
* `MeasureTheory.topologicalClosure_span_nat_add_I_muntzComplexPowerLp_eq_top`,
  `MeasureTheory.topologicalClosure_span_sqrt_I_muntzComplexPowerLp_eq_top`,
  `MeasureTheory.topologicalClosure_span_two_pow_add_I_muntzComplexPowerLp_ne_top`,
  `MeasureTheory.topologicalClosure_span_const_zero_muntzComplexPowerLp_ne_top`:
  divergent, bounded-real-part divergent, convergent, and non-injective sharpness witnesses.
-/

section

open Filter Function Metric Set Topology
open scoped InnerProductSpace ComplexOrder ENNReal Polynomial

namespace MeasureTheory

private theorem prod_Ioi_snoc {M : Type*} [CommMonoid M] {n : ℕ}
    (f : Fin (n + 1) → Fin (n + 1) → M) : (∏ i : Fin (n + 1), ∏ j ∈ Finset.Ioi i, f i j) =
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, f i.castSucc j.castSucc) *
        ∏ i : Fin n, f i.castSucc (Fin.last n) := by
  have hIoi (i : Fin n) : Finset.Ioi i.castSucc = insert (Fin.last n)
      (Finset.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩ (Finset.Ioi i)) := by
    ext k; exact Fin.lastCases (by simp [Fin.castSucc_lt_last])
      (fun k₀ ↦ by simp [(Fin.castSucc_lt_last k₀).ne]) k
  rw [Fin.prod_univ_castSucc, show Finset.Ioi (Fin.last n) = ∅ by ext; simp [Fin.le_last],
    Finset.prod_empty, mul_one, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [hIoi i, Finset.prod_insert (by simp), Finset.prod_map, mul_comm]; rfl

private theorem norm_le_of_ae_bound_unitIcc_complex {f : Lp ℂ 2 unitIntervalMeasure} {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ᵐ t ∂unitIntervalMeasure, ‖f t‖ ≤ C) : ‖f‖ ≤ C := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have huniv : measureUnivNNReal unitIntervalMeasure = 1 := by
    ext; change (Measure.restrict volume (Set.Icc (0 : ℝ) 1) Set.univ).toReal = 1
    rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one,
      ENNReal.toReal_one]
  simpa [huniv] using Lp.norm_le_of_ae_bound hC hf

private theorem one_sub_ge_exp_neg_two {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp (-2 * u) ≤ 1 - u := by
  have h1 : 0 < 1 - u := by linarith
  rw [neg_mul, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) h1]
  have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ 2 * u by positivity) 3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hsum
  norm_num [Nat.factorial] at hsum
  refine le_trans ((inv_le_iff_one_le_mul₀ h1).mpr ?_) hsum
  rw [show (1 + 2 * u + (2 * u) ^ 2 / 2) * (1 - u) = 1 + u * (1 - 2 * u ^ 2) by ring]
  nlinarith [mul_nonneg hu0 (show 0 ≤ 1 - 2 * u ^ 2 by nlinarith)]

/-! ### Section 1: Complex Power Functions in $L^2([0, 1], \mathbb{C})$ -/

/-- For $\mathrm{Re}(s) > -1 / 2$, the complex power function $t \mapsto t^s$ (extended by
$0$ for $t \le 0$) belongs to $L^2([0, 1], \mathbb{C})$. -/
public theorem memLp_cpow_two_restrict_Icc {s : ℂ} (hs : -1 / 2 < s.re) :
    MemLp (fun t : ℝ ↦ if 0 < t then (t : ℂ) ^ s else 0) 2 unitIntervalMeasure := by
  have hcont : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ s) ({0} : Set ℝ)ᶜ :=
    isOpen_compl_singleton.continuousOn_iff.mpr fun t ht ↦
      Complex.continuousAt_ofReal_cpow_const t s (Or.inr ht)
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ if 0 < t then (t : ℂ) ^ s else 0)
      unitIntervalMeasure :=
    ((measurable_of_continuousOn_compl_singleton (0 : ℝ) hcont).ite
      measurableSet_Ioi measurable_const).aestronglyMeasurable
  refine (memLp_rpow_two_restrict_Icc hs).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  by_cases hpos : 0 < t
  · simp only [hpos, ↓reduceIte, Complex.norm_cpow_eq_rpow_re_of_pos hpos, le_rfl]
  · simp only [hpos, ↓reduceIte, norm_zero]; exact Real.rpow_nonneg ht.1 _

/-- The complex power function $e_s(t) = t^s$ in $L^2([0, 1], \mathbb{C})$ for
$\mathrm{Re}(s) > -1 / 2$. -/
@[expose] public noncomputable def muntzComplexPowerLp (s : ℂ) (hs : -1 / 2 < s.re) :
    Lp ℂ 2 unitIntervalMeasure :=
  (memLp_cpow_two_restrict_Icc hs).toLp (fun t : ℝ ↦ if 0 < t then (t : ℂ) ^ s else 0)

/-- Definitional equation for `MeasureTheory.muntzComplexPowerLp`. -/
public theorem muntzComplexPowerLp_def (s : ℂ) (hs : -1 / 2 < s.re) :
    muntzComplexPowerLp s hs =
      (memLp_cpow_two_restrict_Icc hs).toLp (fun t : ℝ ↦ if 0 < t then (t : ℂ) ^ s else 0) :=
  rfl

/-- Almost-everywhere evaluation of `muntzComplexPowerLp s hs` on `[0, 1]` as `t ↦ (t : ℂ) ^ s`. -/
public theorem coeFn_muntzComplexPowerLp (s : ℂ) (hs : -1 / 2 < s.re) :
    (muntzComplexPowerLp s hs : ℝ → ℂ) =ᵐ[unitIntervalMeasure] fun t : ℝ ↦ (t : ℂ) ^ s := by
  have h0 : ({0} : Set ℝ)ᶜ ∈ ae unitIntervalMeasure := by
    rw [compl_mem_ae_iff, Measure.restrict_apply (measurableSet_singleton 0)]
    exact measure_mono_null Set.inter_subset_left Real.volume_singleton
  filter_upwards [MemLp.coeFn_toLp (memLp_cpow_two_restrict_Icc hs),
    ae_restrict_mem measurableSet_Icc, h0] with t ht_lp ht ht0
  have hpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
  rw [muntzComplexPowerLp_def, ht_lp]; simp [hpos]

/-- For real exponents $\alpha > -1 / 2$, `muntzComplexPowerLp (α : ℂ)` agrees almost everywhere
with the embedded real power function `muntzPowerLp α` (and hence with `(t : ℂ) ^ (α : ℂ)`). -/
public theorem muntzComplexPowerLp_coe_ofReal {α : ℝ} (hα : -1 / 2 < α) :
    (muntzComplexPowerLp (α : ℂ) (by simpa using hα) : ℝ → ℂ) =ᵐ[unitIntervalMeasure]
      fun t : ℝ ↦ ((muntzPowerLp α hα t : ℝ) : ℂ) := by
  filter_upwards [coeFn_muntzComplexPowerLp (α : ℂ) (by simpa using hα),
    coeFn_muntzPowerLp α hα, ae_restrict_mem measurableSet_Icc] with t htc htr ht
  rw [htc, htr, Complex.ofReal_cpow ht.1]

/-- The $L^2([0, 1], \mathbb{C})$ inner product of $t^s$ and $t^w$ is $(1 + \bar{s} + w)^{-1}$. -/
@[simp, grind =] public theorem inner_muntzComplexPowerLp {s t : ℂ} (hs : -1 / 2 < s.re)
    (ht : -1 / 2 < t.re) :
    ⟪muntzComplexPowerLp s hs, muntzComplexPowerLp t ht⟫_ℂ = (1 + star s + t)⁻¹ := by
  rw [L2.inner_def]
  have h0 : ({0} : Set ℝ)ᶜ ∈ ae unitIntervalMeasure := by
    rw [compl_mem_ae_iff, Measure.restrict_apply (measurableSet_singleton 0)]
    exact measure_mono_null Set.inter_subset_left Real.volume_singleton
  have hae : (fun u : ℝ ↦ ⟪muntzComplexPowerLp s hs u, muntzComplexPowerLp t ht u⟫_ℂ) =ᵐ[
      unitIntervalMeasure] fun u : ℝ ↦ (u : ℂ) ^ (star s + t) := by
    filter_upwards [coeFn_muntzComplexPowerLp s hs, coeFn_muntzComplexPowerLp t ht,
      ae_restrict_mem measurableSet_Icc, h0] with u hus hut hu hu0
    have hpos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
    have harg : (u : ℂ).arg ≠ Real.pi := by
      rw [Complex.arg_ofReal_of_nonneg hu.1]; exact Real.pi_ne_zero.symm
    have hconj : star ((u : ℂ) ^ s) = (u : ℂ) ^ star s := by
      rw [Complex.star_def, Complex.cpow_conj _ _ harg, Complex.conj_ofReal]
    rw [hus, hut, RCLike.inner_apply, mul_comm, show starRingEnd ℂ ((u : ℂ) ^ s) =
      star ((u : ℂ) ^ s) from rfl, hconj,
      ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hpos.ne')]
  have hre : -1 < (star s + t).re := by simp; linarith
  have hne : star s + t + 1 ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp at this; linarith
  rw [integral_congr_ae hae]
  change ∫ u in Set.Icc (0 : ℝ) 1, (u : ℂ) ^ (star s + t) = _
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    integral_cpow (Or.inl hre), Complex.ofReal_one, Complex.ofReal_zero, Complex.one_cpow,
    Complex.zero_cpow hne, sub_zero, one_div]
  congr 1; ring

/-- The squared $L^2([0, 1], \mathbb{C})$ norm of $t^s$ is $(1 + 2\mathrm{Re}(s))^{-1}$. -/
@[simp, grind =] public theorem norm_sq_muntzComplexPowerLp {s : ℂ} (hs : -1 / 2 < s.re) :
    ‖muntzComplexPowerLp s hs‖ ^ 2 = (1 + 2 * s.re)⁻¹ := by
  have hre : RCLike.re ⟪muntzComplexPowerLp s hs, muntzComplexPowerLp s hs⟫_ℂ =
      ‖muntzComplexPowerLp s hs‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  rw [← hre, inner_muntzComplexPowerLp hs hs]
  have hcoe : (1 + star s + s : ℂ) = ((1 + 2 * s.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp; ring
  rw [hcoe, ← Complex.ofReal_inv, RCLike.re_to_complex, Complex.ofReal_re]

/-- Every complex power function $t^s$ ($\mathrm{Re}(s) > -1/2$) is nonzero in
$L^2([0, 1], \mathbb{C})$. -/
public theorem muntzComplexPowerLp_ne_zero {s : ℂ} (hs : -1 / 2 < s.re) :
    muntzComplexPowerLp s hs ≠ 0 := by
  intro h0
  have hsq := norm_sq_muntzComplexPowerLp hs
  rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
  have hpos : (0 : ℝ) < (1 + 2 * s.re)⁻¹ := inv_pos.mpr (by linarith)
  linarith

/-! ### Section 2: Cauchy–Gram Determinant, Linear Independence, and Span Distance -/

/-- The Cauchy Gram denominator $\prod_{i, j} (1 + \bar{s}_i + s_j)$ equals the coerced real
product $(\prod_i (1 + 2\mathrm{Re}(s_i))) \prod_{i < j} |1 + \bar{s}_i + s_j|^2$. -/
public theorem prod_one_add_star_add_eq_ofReal {m : ℕ} (s : Fin m → ℂ) :
    (∏ i : Fin m, ∏ j : Fin m, (1 + star (s i) + s j)) =
      (((∏ i : Fin m, (1 + 2 * (s i).re)) *
        ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, ‖1 + star (s i) + s j‖ ^ 2 : ℝ) : ℂ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    let f : Fin (m + 1) → Fin (m + 1) → ℂ := fun i j ↦ 1 + star (s i) + s j
    have hsplit : (∏ i : Fin (m + 1), ∏ j : Fin (m + 1), f i j) =
        (∏ i : Fin m, ∏ j : Fin m, f i.castSucc j.castSucc) *
          ((∏ i : Fin m, f i.castSucc (Fin.last m)) *
            (∏ i : Fin m, f (Fin.last m) i.castSucc)) * f (Fin.last m) (Fin.last m) := by
      rw [Fin.prod_univ_castSucc]
      have hrow (i : Fin m) : (∏ j : Fin (m + 1), f i.castSucc j) =
          (∏ j : Fin m, f i.castSucc j.castSucc) * f i.castSucc (Fin.last m) :=
        Fin.prod_univ_castSucc _
      simp_rw [hrow, Finset.prod_mul_distrib, Fin.prod_univ_castSucc (f (Fin.last m))]
      ring
    have hdiag (k : Fin (m + 1)) : f k k = ((1 + 2 * (s k).re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [f]; ring
    have hoff : (∏ i : Fin m, f i.castSucc (Fin.last m)) *
        (∏ i : Fin m, f (Fin.last m) i.castSucc) =
        ((∏ i : Fin m, ‖f i.castSucc (Fin.last m)‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Finset.prod_mul_distrib, Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hstar : f (Fin.last m) i.castSucc = star (f i.castSucc (Fin.last m)) := by
        apply Complex.ext <;> · simp [f]; ring
      rw [hstar, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [show (∏ i : Fin (m + 1), ∏ j : Fin (m + 1), (1 + star (s i) + s j)) =
      ∏ i : Fin (m + 1), ∏ j : Fin (m + 1), f i j from rfl, hsplit,
      ih (fun k ↦ s k.castSucc), hoff, hdiag (Fin.last m),
      Fin.prod_univ_castSucc (fun i ↦ 1 + 2 * (s i).re),
      prod_Ioi_snoc (fun i j ↦ ‖1 + star (s i) + s j‖ ^ 2)]
    push_cast; ring

/-- Positivity of the real Cauchy Gram denominator when $\mathrm{Re}(s_k) > -1/2$ for all
$k$. -/
public theorem prod_one_add_star_add_pos {m : ℕ} {s : Fin m → ℂ} (hs : ∀ k, -1 / 2 < (s k).re) :
    0 < (∏ i : Fin m, (1 + 2 * (s i).re)) *
      ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, ‖1 + star (s i) + s j‖ ^ 2 := by
  refine mul_pos (Finset.prod_pos fun i _ ↦ by linarith [hs i])
    (Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j _ ↦ pow_pos (norm_pos_iff.mpr fun h0 ↦ ?_) 2)
  have hre := congrArg Complex.re h0
  simp only [Complex.add_re, Complex.one_re, Complex.star_def, Complex.conj_re,
    Complex.zero_re] at hre
  linarith [hs i, hs j]

/-- Closed-form Cauchy Gram determinant for finite tuples of complex power functions in
$L^2([0, 1], \mathbb{C})$. -/
public theorem det_gram_muntzComplexPowerLp {m : ℕ} (s : Fin m → ℂ)
    (hs : ∀ k, -1 / 2 < (s k).re) :
    (Matrix.gram ℂ (fun k ↦ muntzComplexPowerLp (s k) (hs k))).det =
      (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, ((‖s j - s i‖ ^ 2 : ℝ) : ℂ)) /
        ∏ i : Fin m, ∏ j : Fin m, (1 + star (s i) + s j) := by
  let a : Fin m → ℂ := fun k ↦ (1 / 2 : ℂ) + star (s k)
  let b : Fin m → ℂ := fun k ↦ (1 / 2 : ℂ) + s k
  have hab (i j : Fin m) : a i + b j ≠ 0 := by
    intro h0; have hre := congrArg Complex.re h0
    simp only [a, b, Complex.add_re, Complex.div_ofNat_re, Complex.one_re, Complex.star_def,
      Complex.conj_re, Complex.zero_re] at hre
    linarith [hs i, hs j]
  have hgram : Matrix.gram ℂ (fun k ↦ muntzComplexPowerLp (s k) (hs k)) =
      Matrix.cauchyMatrix a b := by
    ext i j; simp only [Matrix.gram_apply, Matrix.cauchyMatrix_apply,
      inner_muntzComplexPowerLp (hs i) (hs j)]
    congr 1; simp only [a, b]; ring
  rw [hgram, Matrix.det_cauchyMatrix a b hab]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
    have ha : a j - a i = star (s j - s i) := by simp [a]
    have hb : b j - b i = s j - s i := by simp [b]
    rw [ha, hb, Complex.star_def, Complex.conj_mul']; push_cast; rfl
  · refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [a, b]; ring

/-- Any finite tuple of complex power functions $t^{s_k} \in L^2([0, 1], \mathbb{C})$ with
pairwise distinct exponents $\mathrm{Re}(s_k) > -1/2$ is $\mathbb{C}$-linearly
independent. -/
public theorem linearIndependent_muntzComplexPowerLp {m : ℕ} {s : Fin m → ℂ}
    (hinj : Function.Injective s) (hs : ∀ k, -1 / 2 < (s k).re) :
    LinearIndependent ℂ (fun k ↦ muntzComplexPowerLp (s k) (hs k)) := by
  refine Matrix.linearIndependent_of_det_gram_ne_zero ?_
  rw [det_gram_muntzComplexPowerLp s hs, prod_one_add_star_add_eq_ofReal s]
  refine div_ne_zero ?_ (Complex.ofReal_ne_zero.mpr (prod_one_add_star_add_pos hs).ne')
  refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
  exact Complex.ofReal_ne_zero.mpr <|
    pow_ne_zero 2 <| norm_ne_zero_iff.mpr <| sub_ne_zero.mpr (hinj.ne (Finset.mem_Ioi.mp hj).ne')

/-- Exact $L^2([0, 1], \mathbb{C})$ distance from $t^z$ ($\mathrm{Re}(z) > -1 / 2$) to the
$\mathbb{C}$-linear span of $t^{s_0}, \dots, t^{s_{m-1}}$ with pairwise distinct exponents
$\mathrm{Re}(s_k) > -1 / 2$. -/
public theorem infDist_muntzComplexPowerLp_span_range {m : ℕ} {s : Fin m → ℂ}
    (hinj : Function.Injective s) (hs : ∀ k, -1 / 2 < (s k).re)
    {z : ℂ} (hz : -1 / 2 < z.re) :
    Metric.infDist (muntzComplexPowerLp z hz)
        (Submodule.span ℂ (Set.range fun k ↦ muntzComplexPowerLp (s k) (hs k)) :
          Set (Lp ℂ 2 unitIntervalMeasure)) =
      (1 / Real.sqrt (1 + 2 * z.re)) * ∏ k : Fin m, ‖z - s k‖ / ‖1 + star (s k) + z‖ := by
  let s' : Fin (m + 1) → ℂ := Fin.snoc s z
  have hs' : ∀ k : Fin (m + 1), -1 / 2 < (s' k).re :=
    Fin.lastCases (by simpa [s'] using hz) (fun k ↦ by simpa [s'] using hs k)
  have hsnoc : Fin.snoc (fun k ↦ muntzComplexPowerLp (s k) (hs k)) (muntzComplexPowerLp z hz) =
      fun k ↦ muntzComplexPowerLp (s' k) (hs' k) := by
    ext k; exact Fin.lastCases (by simp [s']) (fun _ ↦ by simp [s']) k
  have hre_det (n : ℕ) (u : Fin n → ℂ) (hu : ∀ k, -1 / 2 < (u k).re) :
      RCLike.re (Matrix.gram ℂ (fun k ↦ muntzComplexPowerLp (u k) (hu k))).det =
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ‖u j - u i‖ ^ 2) /
          ((∏ i : Fin n, (1 + 2 * (u i).re)) *
            ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ‖1 + star (u i) + u j‖ ^ 2) := by
    have hnum_eq : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((‖u j - u i‖ ^ 2 : ℝ) : ℂ)) =
        ((∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ‖u j - u i‖ ^ 2 : ℝ) : ℂ) := by
      push_cast; rfl
    rw [det_gram_muntzComplexPowerLp u hu, prod_one_add_star_add_eq_ofReal u, hnum_eq,
      ← Complex.ofReal_div, RCLike.re_to_complex, Complex.ofReal_re]
  have hsq : Metric.infDist (muntzComplexPowerLp z hz)
      (Submodule.span ℂ (Set.range fun k ↦ muntzComplexPowerLp (s k) (hs k)) :
        Set (Lp ℂ 2 unitIntervalMeasure)) ^ 2 =
      ((1 / Real.sqrt (1 + 2 * z.re)) * ∏ k : Fin m, ‖z - s k‖ / ‖1 + star (s k) + z‖) ^ 2 := by
    rw [Matrix.infDist_span_range_sq_eq_re_det_gram_div
        (linearIndependent_muntzComplexPowerLp hinj hs), hsnoc, hre_det (m + 1) s' hs',
      hre_det m s hs, prod_Ioi_snoc (fun i j ↦ ‖s' j - s' i‖ ^ 2),
      Fin.prod_univ_castSucc (fun i ↦ 1 + 2 * (s' i).re),
      prod_Ioi_snoc (fun i j ↦ ‖1 + star (s' i) + s' j‖ ^ 2)]
    have hnum_ne : (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, ‖s j - s i‖ ^ 2) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦
        pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hinj.ne (Finset.mem_Ioi.mp hj).ne')))
    have hden1_ne : (∏ i : Fin m, (1 + 2 * (s i).re)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ by linarith [hs i]
    have hden2_ne : (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, ‖1 + star (s i) + s j‖ ^ 2) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j _ ↦
        pow_ne_zero 2 <| norm_ne_zero_iff.mpr fun h0 ↦ by
          have hre := congrArg Complex.re h0
          simp only [Complex.add_re, Complex.one_re, Complex.star_def, Complex.conj_re,
            Complex.zero_re] at hre
          linarith [hs i, hs j]
    have hz_ne : 1 + 2 * z.re ≠ 0 := by linarith
    have hprod_den_ne : (∏ k : Fin m, ‖1 + star (s k) + z‖ ^ 2) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ ↦ pow_ne_zero 2 <| norm_ne_zero_iff.mpr fun h0 ↦ by
        have hre := congrArg Complex.re h0
        simp only [Complex.add_re, Complex.one_re, Complex.star_def, Complex.conj_re,
          Complex.zero_re] at hre
        linarith [hs k]
    rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (by linarith), ← Finset.prod_pow,
      show (∏ k : Fin m, (‖z - s k‖ / ‖1 + star (s k) + z‖) ^ 2) =
        (∏ k : Fin m, ‖z - s k‖ ^ 2) / ∏ k : Fin m, ‖1 + star (s k) + z‖ ^ 2 by
          rw [← Finset.prod_div_distrib]
          exact Finset.prod_congr rfl fun _ _ ↦ div_pow _ _ 2]
    simp only [s', Fin.snoc_last, Fin.snoc_castSucc]
    have hden_eq : ((∏ i : Fin m, (1 + 2 * (s i).re)) * (1 + 2 * z.re)) *
        ((∏ i : Fin m, ∏ j ∈ Finset.Ioi i, ‖1 + star (s i) + s j‖ ^ 2) *
          ∏ i : Fin m, ‖1 + star (s i) + z‖ ^ 2) =
        ((∏ i : Fin m, (1 + 2 * (s i).re)) *
          ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, ‖1 + star (s i) + s j‖ ^ 2) *
          ((1 + 2 * z.re) * ∏ i : Fin m, ‖1 + star (s i) + z‖ ^ 2) := by ring
    have hcancel {A E D F : ℝ} (hA : A ≠ 0) (hD : D ≠ 0) :
        (A * E / (D * F)) / (A / D) = E / F := by field_simp
    have hdiv (E a b : ℝ) : E / (a * b) = (1 / a) * (E / b) := by ring
    rw [hden_eq, hcancel hnum_ne (mul_ne_zero hden1_ne hden2_ne), hdiv]
  refine (sq_eq_sq₀ Metric.infDist_nonneg (mul_nonneg (by positivity)
    (Finset.prod_nonneg fun _ _ ↦ div_nonneg (norm_nonneg _) (norm_nonneg _)))).mp hsq

/-! ### Section 3: Complex Müntz–Szász Theorem -/

/-- Exact Szász algebraic identity relating Cauchy denominators and differences:
$|1 + \bar{s} + z|^2 - |z - s|^2 = (2\mathrm{Re}(s) + 1)(2\mathrm{Re}(z) + 1)$. -/
public theorem norm_sq_one_add_star_add_sub_norm_sq_sub (s z : ℂ) :
    ‖1 + star s + z‖ ^ 2 - ‖z - s‖ ^ 2 = (2 * s.re + 1) * (2 * z.re + 1) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.star_def, Complex.conj_re, Complex.sub_re,
    Complex.add_im, Complex.one_im, Complex.conj_im, Complex.sub_im]
  ring

/-- Uniform lower comparison bound for the Szász denominator at nonnegative integer test exponents
$r \in \mathbb{N}$ when $\mathrm{Re}(s) > -1/2$:
$|s + 1|^2 \le |1 + \bar{s} + r|^2$. -/
public theorem norm_sq_add_one_le_norm_sq_one_add_star_add_nat {s : ℂ}
    (hs : -1 / 2 < s.re) (r : ℕ) :
    ‖s + 1‖ ^ 2 ≤ ‖1 + star s + (r : ℂ)‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.star_def, Complex.conj_re, Complex.natCast_re,
    Complex.add_im, Complex.one_im, Complex.conj_im, Complex.natCast_im]
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  nlinarith [show 0 < s.re + 1 by linarith]

/-- Uniform upper comparison bound for the Szász denominator at nonnegative integer test exponents
$r \in \mathbb{N}$ when $\mathrm{Re}(s) > -1/2$:
$|1 + \bar{s} + r|^2 \le (2r + 1)^2 |s + 1|^2$. -/
public theorem norm_sq_one_add_star_add_nat_le {s : ℂ} (hs : -1 / 2 < s.re) (r : ℕ) :
    ‖1 + star s + (r : ℂ)‖ ^ 2 ≤ (2 * (r : ℝ) + 1) ^ 2 * ‖s + 1‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.star_def, Complex.conj_re, Complex.natCast_re,
    Complex.add_im, Complex.one_im, Complex.conj_im, Complex.natCast_im, add_zero, zero_add]
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hre : s.re + 1 + r ≤ (2 * (r : ℝ) + 1) * (s.re + 1) := by
    nlinarith [show 0 < 2 * s.re + 1 by linarith]
  have hre_sq : (s.re + 1 + r) ^ 2 ≤ ((2 * (r : ℝ) + 1) * (s.re + 1)) ^ 2 :=
    sq_le_sq' (by nlinarith) hre
  have him_sq : (-s.im) ^ 2 ≤ (2 * (r : ℝ) + 1) ^ 2 * s.im ^ 2 := by
    rw [neg_sq]; nlinarith [sq_nonneg s.im, show (1 : ℝ) ≤ (2 * (r : ℝ) + 1) ^ 2 by nlinarith]
  nlinarith

/-- The complex polynomials $\{t^r : r \in \mathbb{N}\}$ span a dense subspace of
$L^2([0, 1], \mathbb{C})$. -/
public theorem topologicalClosure_span_nat_muntzComplexPowerLp :
    (Submodule.span ℂ (Set.range fun r : ℕ ↦
      muntzComplexPowerLp (r : ℂ) (by
        simp only [Complex.natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) r]))).topologicalClosure
      = ⊤ := by
  let W := Submodule.span ℂ (Set.range fun r : ℕ ↦ muntzComplexPowerLp (r : ℂ)
    (by simp only [Complex.natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) r]))
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have : unitIntervalMeasure.WeaklyRegular := Measure.WeaklyRegular.restrict_of_measure_ne_top
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hdense : DenseRange (BoundedContinuousFunction.toLp 2 unitIntervalMeasure ℂ) :=
    BoundedContinuousFunction.toLp_denseRange ℂ unitIntervalMeasure ℂ (p := 2) (by norm_num)
  rw [eq_top_iff]; intro x _
  have hsub : Set.range (BoundedContinuousFunction.toLp 2 unitIntervalMeasure ℂ) ⊆
      (W.topologicalClosure : Set (Lp ℂ 2 unitIntervalMeasure)) := by
    rintro _ ⟨g, rfl⟩
    rw [Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
    intro ε hε
    let gRe : C(Set.Icc (0 : ℝ) 1, ℝ) :=
      ⟨fun t ↦ (g t).re, Complex.continuous_re.comp (g.continuous.comp continuous_subtype_val)⟩
    let gIm : C(Set.Icc (0 : ℝ) 1, ℝ) :=
      ⟨fun t ↦ (g t).im, Complex.continuous_im.comp (g.continuous.comp continuous_subtype_val)⟩
    obtain ⟨P, hP⟩ := exists_polynomial_near_continuousMap 0 1 gRe (ε / 3) (by positivity)
    obtain ⟨Q, hQ⟩ := exists_polynomial_near_continuousMap 0 1 gIm (ε / 3) (by positivity)
    let evalLp (R : ℝ[X]) : Lp ℂ 2 unitIntervalMeasure :=
      ∑ i ∈ R.support, (R.coeff i : ℂ) • muntzComplexPowerLp (i : ℂ)
        (by simp only [Complex.natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) i])
    have heval_mem (R : ℝ[X]) : evalLp R ∈ W :=
      Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have heval_ae (R : ℝ[X]) :
        (evalLp R : ℝ → ℂ) =ᵐ[unitIntervalMeasure] fun t : ℝ ↦ ((R.eval t : ℝ) : ℂ) := by
      have hterm (i : ℕ) :
          (fun t ↦ ((R.coeff i : ℂ) • muntzComplexPowerLp (i : ℂ) (by
            simp only [Complex.natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) i])) t) =ᵐ[
            unitIntervalMeasure] fun t : ℝ ↦ (R.coeff i : ℂ) * (t : ℂ) ^ i := by
        filter_upwards [Lp.coeFn_smul (R.coeff i : ℂ) (muntzComplexPowerLp (i : ℂ) (by
          simp only [Complex.natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) i])),
          coeFn_muntzComplexPowerLp (i : ℂ) (by
            simp only [Complex.natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) i])] with t h1 h2
        rw [h1, Pi.smul_apply, h2, smul_eq_mul, Complex.cpow_natCast]
      refine (Lp.coeFn_finsetSum R.support _).trans <|
        (eventuallyEq_sum fun i _ ↦ hterm i).trans (Filter.Eventually.of_forall fun t ↦ ?_)
      simp only [Finset.sum_apply, Polynomial.eval_eq_sum, Polynomial.sum_def]
      push_cast; rfl
    refine ⟨evalLp P + Complex.I • evalLp Q, Submodule.add_mem _ (heval_mem P)
      (Submodule.smul_mem _ _ (heval_mem Q)), ?_⟩
    rw [dist_comm, dist_eq_norm]
    have hle : ‖evalLp P + Complex.I • evalLp Q -
        BoundedContinuousFunction.toLp 2 unitIntervalMeasure ℂ g‖ ≤ 2 * (ε / 3) := by
      refine norm_le_of_ae_bound_unitIcc_complex (by positivity) ?_
      filter_upwards [Lp.coeFn_sub (evalLp P + Complex.I • evalLp Q)
          (BoundedContinuousFunction.toLp 2 unitIntervalMeasure ℂ g),
        Lp.coeFn_add (evalLp P) (Complex.I • evalLp Q),
        Lp.coeFn_smul Complex.I (evalLp Q), heval_ae P, heval_ae Q,
        BoundedContinuousFunction.coeFn_toLp 2 unitIntervalMeasure ℂ g,
        ae_restrict_mem measurableSet_Icc] with t hsub hadd hsmul hPae hQae hgae ht
      rw [hsub, Pi.sub_apply, hadd, Pi.add_apply, hsmul, Pi.smul_apply, hPae, hQae, hgae,
        smul_eq_mul]
      have hdecomp : ((P.eval t : ℝ) : ℂ) + Complex.I * ((Q.eval t : ℝ) : ℂ) - g t =
          ((P.eval t - (g t).re : ℝ) : ℂ) + Complex.I * ((Q.eval t - (g t).im : ℝ) : ℂ) := by
        apply Complex.ext <;> simp
      rw [hdecomp]
      have hP_lt : |P.eval t - (g t).re| < ε / 3 := by
        rw [ContinuousMap.norm_lt_iff _ (by positivity)] at hP
        simpa [gRe] using hP ⟨t, ht⟩
      have hQ_lt : |Q.eval t - (g t).im| < ε / 3 := by
        rw [ContinuousMap.norm_lt_iff _ (by positivity)] at hQ
        simpa [gIm] using hQ ⟨t, ht⟩
      calc ‖((P.eval t - (g t).re : ℝ) : ℂ) + Complex.I * ((Q.eval t - (g t).im : ℝ) : ℂ)‖
          ≤ ‖((P.eval t - (g t).re : ℝ) : ℂ)‖ + ‖Complex.I * ((Q.eval t - (g t).im : ℝ) : ℂ)‖ :=
            norm_add_le _ _
        _ = |P.eval t - (g t).re| + |Q.eval t - (g t).im| := by
            simp only [Complex.norm_real, norm_mul, Complex.norm_I, one_mul, Real.norm_eq_abs]
        _ ≤ 2 * (ε / 3) := by linarith
    exact hle.trans_lt (by linarith)
  have hcl : closure (Set.range (BoundedContinuousFunction.toLp 2 unitIntervalMeasure ℂ)) ⊆
      (W.topologicalClosure : Set (Lp ℂ 2 unitIntervalMeasure)) :=
    closure_minimal hsub W.isClosed_topologicalClosure
  rw [hdense.closure_range] at hcl
  exact hcl (Set.mem_univ x)

private theorem exists_nat_notMem_range_of_summable_complex_szasz {s : ℕ → ℂ}
    (hsum : Summable (fun k ↦ (2 * (s k).re + 1) / ‖s k + 1‖ ^ 2)) :
    ∃ r : ℕ, ∀ k : ℕ, (r : ℂ) ≠ s k := by
  by_contra! hall; choose idx hidx using hall
  have hinj : Function.Injective idx := fun a b hab ↦ Nat.cast_injective <|
    (hidx a).trans (congrArg s hab) |>.trans (hidx b).symm
  have hsub : Summable (fun r : ℕ ↦ (2 * (r : ℝ) + 1) / ((r : ℝ) + 1) ^ 2) :=
    (hsum.comp_injective hinj).congr fun r ↦ by
      simp only [Function.comp_apply, ← hidx r, Complex.natCast_re, ← Nat.cast_add_one,
        Complex.norm_natCast]
  refine Real.not_summable_one_div_natCast <| (summable_nat_add_iff 1).mp <|
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun r ↦ ?_) hsub
  rw [Nat.cast_add, Nat.cast_one, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [Nat.cast_nonneg (α := ℝ) r]

private theorem infDist_muntzComplexPowerLp_pos_of_summable {s : ℕ → ℂ}
    (hinj : Function.Injective s) (hs : ∀ k, -1 / 2 < (s k).re)
    (hsum : Summable (fun k ↦ (2 * (s k).re + 1) / ‖s k + 1‖ ^ 2))
    {r : ℕ} (hr_ne : ∀ k, (r : ℂ) ≠ s k) :
    0 < Metric.infDist
        (muntzComplexPowerLp (r : ℂ) (by
          simp only [Complex.natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) r]))
        (Submodule.span ℂ (Set.range fun k ↦ muntzComplexPowerLp (s k) (hs k)) :
          Set (Lp ℂ 2 unitIntervalMeasure)) := by
  have hr_half : -1 / 2 < ((r : ℂ).re) := by
    simp only [Complex.natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) r]
  let a : ℕ → ℝ := fun k ↦
    (2 * (s k).re + 1) * (2 * (r : ℝ) + 1) / ‖1 + star (s k) + (r : ℂ)‖ ^ 2
  have ha_pos (k : ℕ) : 0 < a k := by
    refine div_pos (mul_pos (by linarith [hs k]) (by positivity))
      (pow_pos (norm_pos_iff.mpr fun h0 ↦ ?_) 2)
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.one_re, Complex.star_def, Complex.conj_re,
      Complex.natCast_re, Complex.zero_re] at hre
    linarith [hs k, Nat.cast_nonneg (α := ℝ) r]
  have ha_sum : Summable a := by
    refine Summable.of_nonneg_of_le (fun k ↦ (ha_pos k).le) (fun k ↦ ?_)
      (hsum.mul_left (2 * (r : ℝ) + 1))
    have hden := norm_sq_add_one_le_norm_sq_one_add_star_add_nat (hs k) r
    have hpos_s : 0 < ‖s k + 1‖ ^ 2 := pow_pos (norm_pos_iff.mpr fun h0 ↦ by
      have hre := congrArg Complex.re h0; simp at hre; linarith [hs k]) 2
    dsimp only [a]
    rw [mul_div_assoc', mul_comm (2 * (r : ℝ) + 1) (2 * (s k).re + 1)]
    exact div_le_div_of_nonneg_left (mul_nonneg (by linarith [hs k]) (by positivity)) hpos_s hden
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp <|
    ha_sum.tendsto_atTop_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
  let f : ℕ → ℝ := fun k ↦ ‖(r : ℂ) - s k‖ / ‖1 + star (s k) + (r : ℂ)‖
  have hf_sq (k : ℕ) : f k ^ 2 = 1 - a k := by
    have hden_ne : ‖1 + star (s k) + (r : ℂ)‖ ^ 2 ≠ 0 := (pow_pos (norm_pos_iff.mpr fun h0 ↦ by
      have hre := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.one_re, Complex.star_def, Complex.conj_re,
        Complex.natCast_re, Complex.zero_re] at hre
      linarith [hs k, Nat.cast_nonneg (α := ℝ) r]) 2).ne'
    have hid : ‖(r : ℂ) - s k‖ ^ 2 =
        ‖1 + star (s k) + (r : ℂ)‖ ^ 2 - (2 * (s k).re + 1) * (2 * (r : ℝ) + 1) := by
      have h := norm_sq_one_add_star_add_sub_norm_sq_sub (s k) (r : ℂ)
      simp only [Complex.natCast_re] at h; linarith
    dsimp only [f, a]; rw [div_pow, one_sub_div hden_ne, hid]
  have hf_pos (k : ℕ) : 0 < f k := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hr_ne k)))
    (norm_pos_iff.mpr fun h0 ↦ by
      have hre := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.one_re, Complex.star_def, Complex.conj_re,
        Complex.natCast_re, Complex.zero_re] at hre
      linarith [hs k, Nat.cast_nonneg (α := ℝ) r])
  let c0 : ℝ := ∏ k : Fin K, f k
  have hc0_pos : 0 < c0 := Finset.prod_pos fun k _ ↦ hf_pos k
  let δ : ℝ := (1 / Real.sqrt (1 + 2 * (r : ℝ))) *
    (c0 * Real.exp (-∑' j : ℕ, a (j + K)))
  have hδ_pos : 0 < δ := mul_pos (one_div_pos.mpr (Real.sqrt_pos.mpr (by positivity)))
    (mul_pos hc0_pos (Real.exp_pos _))
  refine lt_of_lt_of_le hδ_pos ((Metric.le_infDist ⟨0, Submodule.zero_mem _⟩).mpr fun y hy ↦ ?_)
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hy
  let m : ℕ := max K (c.support.sup id + 1)
  refine le_trans ?_ (Metric.infDist_le_dist_of_mem (s := (Submodule.span ℂ
      (Set.range fun k : Fin m ↦ muntzComplexPowerLp (s k) (hs k)) :
        Set (Lp ℂ 2 unitIntervalMeasure))) ?_)
  · rw [infDist_muntzComplexPowerLp_span_range (fun i j hij ↦ Fin.ext (hinj hij)) (fun k ↦ hs k)
        hr_half]
    simp only [Complex.natCast_re]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show K ≤ m from le_max_left _ _)
    rw [Fin.prod_univ_eq_prod_range f m, hd, Finset.prod_range_add, ← Fin.prod_univ_eq_prod_range]
    refine mul_le_mul_of_nonneg_left ?_ hc0_pos.le
    have ha_shift : Summable (fun j : ℕ ↦ a (j + K)) := (summable_nat_add_iff K).mpr ha_sum
    have hsum_le : ∑ j ∈ Finset.range d, a (j + K) ≤ ∑' j : ℕ, a (j + K) :=
      ha_shift.sum_le_tsum (Finset.range d) fun j _ ↦ (ha_pos (j + K)).le
    have hexp_sq : (Real.exp (-∑' j : ℕ, a (j + K))) ^ 2 ≤
        (∏ j ∈ Finset.range d, f (K + j)) ^ 2 := by
      rw [← Real.exp_nat_mul, show (2 : ℕ) * (-∑' j : ℕ, a (j + K)) = -2 * ∑' j : ℕ, a (j + K)
          by ring,
        ← Finset.prod_pow, show (∏ j ∈ Finset.range d, f (K + j) ^ 2) =
          ∏ j ∈ Finset.range d, f (j + K) ^ 2 from
            Finset.prod_congr rfl fun j _ ↦ by rw [add_comm]]
      calc Real.exp (-2 * ∑' j : ℕ, a (j + K))
          ≤ Real.exp (-2 * ∑ j ∈ Finset.range d, a (j + K)) := Real.exp_le_exp.mpr (by linarith)
        _ = ∏ j ∈ Finset.range d, Real.exp (-2 * a (j + K)) := by
            rw [Finset.mul_sum, Real.exp_sum]
        _ ≤ ∏ j ∈ Finset.range d, f (j + K) ^ 2 :=
            Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun j _ ↦ by
              rw [hf_sq (j + K)]
              exact one_sub_ge_exp_neg_two (ha_pos (j + K)).le
                (hK (j + K) (Nat.le_add_left K j)).le
    exact (sq_le_sq₀ (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ ↦ (hf_pos _).le)).mp hexp_sq
  · rw [Finsupp.sum]; refine Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _ ?_
    have hk_lt : k < m := by have : k ≤ c.support.sup id := Finset.le_sup (f := id) hk; omega
    exact Submodule.subset_span ⟨⟨k, hk_lt⟩, rfl⟩

/-- **Complex Müntz–Szász Completeness Theorem in $L^2([0, 1], \mathbb{C})$ (sequence form)**:
for any injective sequence $(s_k)_{k \in \mathbb{N}}$ in $\mathbb{C}$ with
$\mathrm{Re}(s_k) > -1/2$, the $\mathbb{C}$-linear span of $\{t^{s_k} : k \in \mathbb{N}\}$ is
dense in $L^2([0, 1], \mathbb{C})$ if and only if
$\sum_{k=0}^\infty \frac{2\mathrm{Re}(s_k) + 1}{|s_k + 1|^2} = \infty$. -/
public theorem topologicalClosure_span_muntzComplexPowerLp_eq_top_iff {s : ℕ → ℂ}
    (hinj : Function.Injective s) (hs : ∀ k, -1 / 2 < (s k).re) :
    (Submodule.span ℂ (Set.range fun k ↦ muntzComplexPowerLp (s k) (hs k))).topologicalClosure =
      ⊤ ↔ ¬ Summable (fun k ↦ (2 * (s k).re + 1) / ‖s k + 1‖ ^ 2) := by
  let W : Submodule ℂ (Lp ℂ 2 unitIntervalMeasure) :=
    Submodule.span ℂ (Set.range fun k ↦ muntzComplexPowerLp (s k) (hs k))
  refine ⟨fun htop hsum ↦ ?_, fun hdiv ↦ ?_⟩
  · obtain ⟨r, hr_ne⟩ := exists_nat_notMem_range_of_summable_complex_szasz hsum
    have hdist_pos := infDist_muntzComplexPowerLp_pos_of_summable hinj hs hsum hr_ne
    have hmem : muntzComplexPowerLp (r : ℂ) (by
        simp only [Complex.natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) r]) ∈
        W.topologicalClosure := by rw [htop]; trivial
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe,
      Metric.mem_closure_iff_infDist_zero ⟨0, Submodule.zero_mem W⟩] at hmem
    linarith
  · rw [← top_le_iff, ← topologicalClosure_span_nat_muntzComplexPowerLp]
    refine Submodule.topologicalClosure_minimal _ ?_ W.isClosed_topologicalClosure
    rw [Submodule.span_le]; rintro _ ⟨r, rfl⟩
    have hr_half : -1 / 2 < ((r : ℂ).re) := by
      simp only [Complex.natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) r]
    rw [Submodule.topologicalClosure_coe,
      Metric.mem_closure_iff_infDist_zero ⟨0, Submodule.zero_mem W⟩]
    let f : ℕ → ℝ := fun k ↦ ‖(r : ℂ) - s k‖ / ‖1 + star (s k) + (r : ℂ)‖
    let w : ℕ → ℝ := fun k ↦ (2 * (s k).re + 1) / ‖s k + 1‖ ^ 2
    have hw_nonneg (k : ℕ) : 0 ≤ w k := div_nonneg (by linarith [hs k]) (sq_nonneg _)
    have hprod_sq (m : ℕ) : (∏ k ∈ Finset.range m, f k) ^ 2 ≤
        Real.exp (-(2 * (r : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range m, w k) := by
      rw [← Finset.prod_pow, Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _) fun k _ ↦ ?_
      have hden_pos : 0 < ‖1 + star (s k) + (r : ℂ)‖ ^ 2 :=
        pow_pos (norm_pos_iff.mpr fun h0 ↦ by
          have hre := congrArg Complex.re h0
          simp only [Complex.add_re, Complex.one_re, Complex.star_def, Complex.conj_re,
            Complex.natCast_re, Complex.zero_re] at hre
          linarith [hs k, Nat.cast_nonneg (α := ℝ) r]) 2
      have hsub : ‖(r : ℂ) - s k‖ ^ 2 =
          ‖1 + star (s k) + (r : ℂ)‖ ^ 2 - (2 * (s k).re + 1) * (2 * (r : ℝ) + 1) := by
        have h := norm_sq_one_add_star_add_sub_norm_sq_sub (s k) (r : ℂ)
        simp only [Complex.natCast_re] at h; linarith
      have hfk_sq : f k ^ 2 = 1 - (2 * (s k).re + 1) * (2 * (r : ℝ) + 1) /
          ‖1 + star (s k) + (r : ℂ)‖ ^ 2 := by
        dsimp only [f]; rw [div_pow, one_sub_div hden_pos.ne', hsub]
      have hden_ub := norm_sq_one_add_star_add_nat_le (hs k) r
      have h2r_pos : 0 < 2 * (r : ℝ) + 1 := by positivity
      have hwk_le : (2 * (r : ℝ) + 1)⁻¹ * w k ≤
          (2 * (s k).re + 1) * (2 * (r : ℝ) + 1) / ‖1 + star (s k) + (r : ℂ)‖ ^ 2 := by
        dsimp only [w]
        rw [show (2 * (r : ℝ) + 1)⁻¹ * ((2 * (s k).re + 1) / ‖s k + 1‖ ^ 2) =
          (2 * (s k).re + 1) * (2 * (r : ℝ) + 1) / ((2 * (r : ℝ) + 1) ^ 2 * ‖s k + 1‖ ^ 2) by
            field_simp]
        exact div_le_div_of_nonneg_left (mul_nonneg (by linarith [hs k]) h2r_pos.le)
          hden_pos hden_ub
      rw [hfk_sq, neg_mul]
      exact (by linarith [Real.add_one_le_exp (-((2 * (s k).re + 1) * (2 * (r : ℝ) + 1) /
        ‖1 + star (s k) + (r : ℂ)‖ ^ 2))] :
          1 - (2 * (s k).re + 1) * (2 * (r : ℝ) + 1) / ‖1 + star (s k) + (r : ℂ)‖ ^ 2 ≤
            Real.exp (-((2 * (s k).re + 1) * (2 * (r : ℝ) + 1) /
              ‖1 + star (s k) + (r : ℂ)‖ ^ 2))).trans (Real.exp_le_exp.mpr (by linarith))
    have htend_sum : Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.range m, w k) atTop atTop :=
      (not_summable_iff_tendsto_nat_atTop_of_nonneg hw_nonneg).mp hdiv
    have htend_exp : Tendsto (fun m : ℕ ↦
        Real.exp (-(2 * (r : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range m, w k)) atTop (𝓝 0) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp <|
        Filter.Tendsto.const_mul_atTop (show (0 : ℝ) < (2 * (r : ℝ) + 1)⁻¹ by positivity)
          htend_sum).congr fun m ↦ by simp [neg_mul]
    have htend_sq : Tendsto (fun m : ℕ ↦ (∏ k ∈ Finset.range m, f k) ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ sq_nonneg _) hprod_sq htend_exp
    have htend_prod : Tendsto (fun m : ℕ ↦ ∏ k ∈ Finset.range m, f k) atTop (𝓝 0) := by
      have hsqrt := (Real.continuous_sqrt.continuousAt.tendsto.comp htend_sq)
      rw [Real.sqrt_zero] at hsqrt
      refine hsqrt.congr fun m ↦ ?_
      exact Real.sqrt_sq (Finset.prod_nonneg fun k _ ↦ div_nonneg (norm_nonneg _) (norm_nonneg _))
    have hdist_le (m : ℕ) : Metric.infDist (muntzComplexPowerLp (r : ℂ) hr_half)
        (W : Set (Lp ℂ 2 unitIntervalMeasure)) ≤
        (1 / Real.sqrt (1 + 2 * (r : ℝ))) * ∏ k ∈ Finset.range m, f k := by
      have hsub : (Submodule.span ℂ (Set.range fun k : Fin m ↦
          muntzComplexPowerLp (s k) (hs k)) : Set (Lp ℂ 2 unitIntervalMeasure)) ⊆
            (W : Set (Lp ℂ 2 unitIntervalMeasure)) :=
        Submodule.span_mono (Set.range_subset_iff.mpr fun k ↦ ⟨k, rfl⟩)
      refine (Metric.infDist_le_infDist_of_subset hsub ⟨0, Submodule.zero_mem _⟩).trans_eq ?_
      rw [infDist_muntzComplexPowerLp_span_range (fun i j hij ↦ Fin.ext (hinj hij))
        (fun k ↦ hs k) hr_half, Fin.prod_univ_eq_prod_range f m]; simp
    have htend := htend_prod.const_mul (1 / Real.sqrt (1 + 2 * (r : ℝ)))
    rw [mul_zero] at htend
    exact le_antisymm (ge_of_tendsto htend (Filter.Eventually.of_forall hdist_le))
      Metric.infDist_nonneg

/-- **Complex Müntz–Szász Completeness Theorem in $L^2([0, 1], \mathbb{C})$ (set form)**:
for any subset $S \subseteq \{s \in \mathbb{C} : \mathrm{Re}(s) > -1/2\}$, the
$\mathbb{C}$-linear span of $\{t^s : s \in S\}$ is dense in $L^2([0, 1], \mathbb{C})$ if and only
if $\sum_{s \in S} \frac{2\mathrm{Re}(s) + 1}{|s + 1|^2}$ diverges. -/
public theorem topologicalClosure_span_muntzComplexPowerLp_set_eq_top_iff {S : Set ℂ}
    (hS : ∀ s ∈ S, -1 / 2 < s.re) :
    (Submodule.span ℂ {muntzComplexPowerLp s (hS s hs) | (s : ℂ) (hs : s ∈ S)}).topologicalClosure
      = ⊤ ↔ ¬ Summable (fun s : S ↦ (2 * (s.1).re + 1) / ‖s.1 + 1‖ ^ 2) := by
  let G : Set (Lp ℂ 2 unitIntervalMeasure) :=
    {muntzComplexPowerLp s (hS s hs) | (s : ℂ) (hs : s ∈ S)}
  let w : S → ℝ := fun s ↦ (2 * (s.1).re + 1) / ‖s.1 + 1‖ ^ 2
  have hw_pos (s : S) : 0 < w s := div_pos (by linarith [hS s.1 s.2])
    (pow_pos (norm_pos_iff.mpr fun h0 ↦ by
      have hre := congrArg Complex.re h0; simp at hre; linarith [hS s.1 s.2]) 2)
  by_cases hcnt : S.Countable
  · by_cases hfin : S.Finite
    · have : Fintype S := hfin.fintype
      refine ⟨fun htop hsum ↦ ?_, fun hdiv ↦ absurd (hasSum_fintype w).summable hdiv⟩
      obtain ⟨r, hr_not⟩ : ∃ r : ℕ, (r : ℂ) ∉ S := by
        have hinf : ¬ Set.range (fun r : ℕ ↦ (r : ℂ)) ⊆ S := fun hsub ↦
          (Set.infinite_range_of_injective Nat.cast_injective) (hfin.subset hsub)
        obtain ⟨_, ⟨r, rfl⟩, hr⟩ := Set.not_subset.mp hinf
        exact ⟨r, hr⟩
      let n : ℕ := Fintype.card S
      let e : S ≃ Fin n := Fintype.equivFin S
      let s₀ : Fin n → ℂ := fun k ↦ (e.symm k : ℂ)
      have hs₀_inj : Function.Injective s₀ := fun i j hij ↦ e.symm.injective (Subtype.ext hij)
      have hs₀ : ∀ k, -1 / 2 < (s₀ k).re := fun k ↦ hS _ (e.symm k).2
      have hr_half : -1 / 2 < ((r : ℂ).re) := by
        simp only [Complex.natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) r]
      have hG_eq : G = Set.range (fun k : Fin n ↦ muntzComplexPowerLp (s₀ k) (hs₀ k)) := by
        ext x; constructor
        · rintro ⟨a, ha, rfl⟩; refine ⟨e ⟨a, ha⟩, ?_⟩; simp [s₀]
        · rintro ⟨k, rfl⟩; exact ⟨s₀ k, (e.symm k).2, rfl⟩
      have hdist_pos : 0 < Metric.infDist (muntzComplexPowerLp (r : ℂ) hr_half)
          (Submodule.span ℂ G : Set (Lp ℂ 2 unitIntervalMeasure)) := by
        rw [hG_eq, infDist_muntzComplexPowerLp_span_range hs₀_inj hs₀ hr_half]
        refine mul_pos (one_div_pos.mpr (Real.sqrt_pos.mpr (by
          simp only [Complex.natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) r])))
          (Finset.prod_pos fun k _ ↦ div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr fun heq ↦
            hr_not (heq ▸ (e.symm k).2))) (norm_pos_iff.mpr fun h0 ↦ by
              have hre := congrArg Complex.re h0; simp at hre
              linarith [hs₀ k, Nat.cast_nonneg (α := ℝ) r]))
      have hmem : muntzComplexPowerLp (r : ℂ) hr_half ∈ (Submodule.span ℂ G).topologicalClosure :=
        by rw [htop]; trivial
      rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe,
        Metric.mem_closure_iff_infDist_zero ⟨0, Submodule.zero_mem _⟩] at hmem
      linarith
    · have : Infinite S := (show S.Infinite from hfin).to_subtype
      have : Encodable S := Countable.toEncodable hcnt
      let e : ℕ ≃ S := (Denumerable.ofEncodableOfInfinite S).eqv S |>.symm
      let s : ℕ → ℂ := fun k ↦ (e k : ℂ)
      have hinj : Function.Injective s := fun i j hij ↦ e.injective (Subtype.ext hij)
      have hs : ∀ k, -1 / 2 < (s k).re := fun k ↦ hS _ (e k).2
      have hG_eq : G = Set.range (fun k ↦ muntzComplexPowerLp (s k) (hs k)) := by
        ext x; constructor
        · rintro ⟨a, ha, rfl⟩; exact ⟨e.symm ⟨a, ha⟩, by simp [s]⟩
        · rintro ⟨k, rfl⟩; exact ⟨s k, (e k).2, rfl⟩
      change (Submodule.span ℂ G).topologicalClosure = ⊤ ↔ _
      rw [hG_eq, topologicalClosure_span_muntzComplexPowerLp_eq_top_iff hinj hs,
        ← Equiv.summable_iff e]
      rfl
  · have hdiv : ¬ Summable w := fun hsum ↦ by
      have := hsum.countable_support
      rw [show Function.support w = Set.univ by ext x; simp [(hw_pos x).ne'],
        Set.countable_univ_iff] at this
      exact hcnt (Set.countable_coe_iff.mp this)
    refine ⟨fun _ ↦ hdiv, fun _ ↦ ?_⟩
    have hunion : S = ⋃ n : ℕ, {s ∈ S | (1 : ℝ) / (n + 1) ≤ (2 * s.re + 1) / ‖s + 1‖ ^ 2} := by
      ext s; constructor
      · intro hs; obtain ⟨n, hn⟩ := exists_nat_one_div_lt (hw_pos ⟨s, hs⟩)
        exact Set.mem_iUnion.mpr ⟨n, hs, hn.le⟩
      · intro hs; exact (Set.mem_iUnion.mp hs).choose_spec.1
    obtain ⟨n, hn_unc⟩ :
        ∃ n : ℕ, ¬ ({s ∈ S | (1 : ℝ) / (n + 1) ≤ (2 * s.re + 1) / ‖s + 1‖ ^ 2}).Countable := by
      by_contra! hall; exact hcnt (hunion ▸ Set.countable_iUnion hall)
    let T := {s ∈ S | (1 : ℝ) / (n + 1) ≤ (2 * s.re + 1) / ‖s + 1‖ ^ 2}
    have : Infinite T := (show T.Infinite from fun hfin ↦ hn_unc hfin.countable).to_subtype
    let f : ℕ ↪ T := Infinite.natEmbedding T
    let s : ℕ → ℂ := fun k ↦ (f k : ℂ)
    have hs : ∀ k, -1 / 2 < (s k).re := fun k ↦ hS _ (f k).2.1
    have hdiv_s : ¬ Summable (fun k ↦ (2 * (s k).re + 1) / ‖s k + 1‖ ^ 2) := fun hs_sum ↦ by
      have hge : (1 : ℝ) / (n + 1) ≤ 0 :=
        ge_of_tendsto' hs_sum.tendsto_atTop_zero fun k ↦ (f k).2.2
      linarith [show (0 : ℝ) < 1 / (n + 1) by positivity]
    rw [← top_le_iff, ← (topologicalClosure_span_muntzComplexPowerLp_eq_top_iff
      (fun i j hij ↦ f.injective (Subtype.ext hij)) hs).mpr hdiv_s]
    refine Submodule.topologicalClosure_mono (Submodule.span_mono ?_)
    rintro _ ⟨k, rfl⟩; exact ⟨s k, (f k).2.1, rfl⟩

/-- Equivalent finite-subset-sum supremum characterization of complex Müntz–Szász completeness
in $L^2([0, 1], \mathbb{C})$. -/
public theorem topologicalClosure_span_muntzComplexPowerLp_set_eq_top_iff_not_bddAbove
    {S : Set ℂ} (hS : ∀ s ∈ S, -1 / 2 < s.re) :
    (Submodule.span ℂ {muntzComplexPowerLp s (hS s hs) | (s : ℂ) (hs : s ∈ S)}).topologicalClosure
      = ⊤ ↔
      ¬ BddAbove (Set.range fun F : Finset S ↦ ∑ s ∈ F, (2 * (s.1).re + 1) / ‖s.1 + 1‖ ^ 2) := by
  rw [topologicalClosure_span_muntzComplexPowerLp_set_eq_top_iff hS]
  refine not_congr ⟨fun hs ↦ ⟨∑' s : S, (2 * (s.1).re + 1) / ‖s.1 + 1‖ ^ 2, ?_⟩,
    fun ⟨C, hC⟩ ↦ ?_⟩
  · rintro _ ⟨F, rfl⟩
    exact hs.sum_le_tsum F fun s _ ↦ div_nonneg (by linarith [hS s.1 s.2]) (sq_nonneg _)
  · exact summable_of_sum_le (fun s ↦ div_nonneg (by linarith [hS s.1 s.2]) (sq_nonneg _))
      fun F ↦ hC ⟨F, rfl⟩

/-! ### Section 4: Concrete Complex Positive, Negative, and Non-Injective Witnesses -/

/-- Positive complex Müntz–Szász witness: the non-real sequence $s_k = k + i$ spans a dense
subspace of $L^2([0, 1], \mathbb{C})$. -/
public theorem topologicalClosure_span_nat_add_I_muntzComplexPowerLp_eq_top :
    (Submodule.span ℂ (Set.range fun k : ℕ ↦
      muntzComplexPowerLp ((k : ℂ) + Complex.I)
        (by simp; linarith [Nat.cast_nonneg (α := ℝ) k]))).topologicalClosure = ⊤ := by
  let s : ℕ → ℂ := fun k ↦ (k : ℂ) + Complex.I
  have hinj : Function.Injective s := fun i j hij ↦ by
    have := congrArg Complex.re hij; simpa [s] using this
  have hs : ∀ k, -1 / 2 < (s k).re := fun k ↦ by
    simp [s]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hdiv : ¬ Summable (fun k ↦ (2 * (s k).re + 1) / ‖s k + 1‖ ^ 2) := fun hsum ↦
    Real.not_summable_one_div_natCast <| (summable_nat_add_iff 1).mp <| by
      simpa using Summable.of_nonneg_of_le (g := fun k : ℕ ↦ 1 / ((k : ℝ) + 1))
        (fun _ ↦ by positivity) (fun k ↦ by
          have hnorm : ‖s k + 1‖ ^ 2 = ((k : ℝ) + 1) ^ 2 + 1 := by
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
            simp [s]; ring
          have hre : (s k).re = k := by simp [s]
          rw [hre, hnorm, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [Nat.cast_nonneg (α := ℝ) k]) (hsum.mul_left 2)
  exact (topologicalClosure_span_muntzComplexPowerLp_eq_top_iff hinj hs).mpr hdiv

/-- Purely imaginary divergent witness: $s_k = i\sqrt{k + 1}$ has constant real part $0$ yet
$\sum_k \frac{2\mathrm{Re}(s_k) + 1}{|s_k + 1|^2} = \sum_k \frac{1}{k + 2} = \infty$, so
$\{t^{i\sqrt{k + 1}} : k \in \mathbb{N}\}$ spans a dense subspace of $L^2([0, 1], \mathbb{C})$. -/
public theorem topologicalClosure_span_sqrt_I_muntzComplexPowerLp_eq_top :
    (Submodule.span ℂ (Set.range fun k : ℕ ↦
      muntzComplexPowerLp ((Real.sqrt ((k : ℝ) + 1) : ℂ) * Complex.I)
        (by simp; norm_num))).topologicalClosure = ⊤ := by
  let s : ℕ → ℂ := fun k ↦ (Real.sqrt ((k : ℝ) + 1) : ℂ) * Complex.I
  have hinj : Function.Injective s := fun i j hij ↦ by
    have him := congrArg Complex.im hij
    simp only [s, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
      Complex.I_re, mul_zero, add_zero] at him
    have hsq := congrArg (fun x : ℝ ↦ x ^ 2) him
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
    exact Nat.cast_injective (add_right_cancel hsq)
  have hs : ∀ k, -1 / 2 < (s k).re := fun k ↦ by simp [s]; norm_num
  have hdiv : ¬ Summable (fun k ↦ (2 * (s k).re + 1) / ‖s k + 1‖ ^ 2) := fun hsum ↦ by
    have hshift : Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) := by
      refine hsum.congr fun k ↦ ?_
      have hre : (s k).re = 0 := by simp [s]
      have hnorm : ‖s k + 1‖ ^ 2 = (k : ℝ) + 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [s, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, sub_self, Complex.one_re, zero_add,
          Complex.add_im, Complex.mul_im, mul_one, add_zero, Complex.one_im]
        rw [← sq, Real.sq_sqrt (by positivity)]; ring
      rw [hre, hnorm]; norm_num
    have hnat : Summable (fun n : ℕ ↦ (1 : ℝ) / n) := (summable_nat_add_iff 2).mp <| by
      simpa [Nat.cast_add, Nat.cast_ofNat] using hshift
    exact Real.not_summable_one_div_natCast hnat
  exact (topologicalClosure_span_muntzComplexPowerLp_eq_top_iff hinj hs).mpr hdiv

/-- Negative complex Müntz–Szász witness: for $s_k = 2^k + i$, the Szász series converges and the
closed $\mathbb{C}$-linear span of $\{t^{2^k + i} : k \in \mathbb{N}\}$ is a proper subspace of
$L^2([0, 1], \mathbb{C})$. -/
public theorem topologicalClosure_span_two_pow_add_I_muntzComplexPowerLp_ne_top :
    (Submodule.span ℂ (Set.range fun k : ℕ ↦
      muntzComplexPowerLp (((2 : ℝ) ^ k : ℂ) + Complex.I)
        (by
          have h2 : ((2 : ℝ) ^ k : ℂ) = (((2 : ℝ) ^ k : ℝ) : ℂ) := by norm_cast
          rw [h2, Complex.add_re, Complex.ofReal_re, Complex.I_re, add_zero]
          linarith [pow_pos (show (0 : ℝ) < 2 by norm_num) k]))).topologicalClosure ≠ ⊤ := by
  have h2coe (k : ℕ) : ((2 : ℝ) ^ k : ℂ) = (((2 : ℝ) ^ k : ℝ) : ℂ) := by norm_cast
  let s : ℕ → ℂ := fun k ↦ ((2 : ℝ) ^ k : ℂ) + Complex.I
  have hinj : Function.Injective s := fun i j hij ↦ by
    dsimp only [s] at hij
    rw [h2coe i, h2coe j] at hij
    have hre := congrArg Complex.re hij
    simp only [Complex.add_re, Complex.ofReal_re, Complex.I_re, add_zero] at hre
    exact (pow_right_strictMono₀ one_lt_two).injective hre
  have hs : ∀ k, -1 / 2 < (s k).re := fun k ↦ by
    dsimp only [s]; rw [h2coe k]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.I_re, add_zero]
    linarith [pow_pos (show (0 : ℝ) < 2 by norm_num) k]
  have hsum : Summable (fun k ↦ (2 * (s k).re + 1) / ‖s k + 1‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun k ↦ div_nonneg (by linarith [hs k]) (sq_nonneg _))
      (fun k ↦ ?_) (summable_geometric_two.mul_left 2)
    have hre : (s k).re = (2 : ℝ) ^ k := by
      dsimp only [s]; rw [h2coe k, Complex.add_re, Complex.ofReal_re, Complex.I_re, add_zero]
    have hnorm : ‖s k + 1‖ ^ 2 = ((2 : ℝ) ^ k + 1) ^ 2 + 1 := by
      dsimp only [s]; rw [h2coe k, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        Complex.add_re, Complex.add_re, Complex.ofReal_re, Complex.I_re, Complex.one_re,
        Complex.add_im, Complex.add_im, Complex.ofReal_im, Complex.I_im, Complex.one_im]
      ring
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos (by norm_num) k
    rw [hre, hnorm, show (2 : ℝ) * (1 / 2 : ℝ) ^ k = 2 / (2 : ℝ) ^ k by rw [one_div, inv_pow]; ring]
    rw [div_le_div_iff₀ (by positivity) h2pos]
    nlinarith [sq_nonneg ((2 : ℝ) ^ k)]
  exact fun htop ↦ ((topologicalClosure_span_muntzComplexPowerLp_eq_top_iff hinj hs).mp htop) hsum

/-- Non-injective sharpness witness: for the constant sequence $s_k = 0$, the Szász series
$\sum_{k=0}^\infty \frac{2\mathrm{Re}(s_k) + 1}{|s_k + 1|^2}$ diverges, yet the closed
$\mathbb{C}$-linear span of $\{t^{s_k} : k \in \mathbb{N}\}$ is one-dimensional and hence fails
to equal $L^2([0, 1], \mathbb{C})$. -/
public theorem topologicalClosure_span_const_zero_muntzComplexPowerLp_ne_top :
    ¬ Summable (fun _ : ℕ ↦ (2 * (0 : ℂ).re + 1) / ‖(0 : ℂ) + 1‖ ^ 2) ∧
      (Submodule.span ℂ (Set.range fun _ : ℕ ↦
        muntzComplexPowerLp (0 : ℂ) (by norm_num))).topologicalClosure ≠ ⊤ := by
  have hdiv : ¬ Summable (fun _ : ℕ ↦ (2 * (0 : ℂ).re + 1) / ‖(0 : ℂ) + 1‖ ^ 2) := fun hsum ↦ by
    have ht := hsum.tendsto_atTop_zero
    norm_num at ht
  refine ⟨hdiv, fun htop ↦ ?_⟩
  have h1 : -1 / 2 < ((1 : ℂ).re) := by norm_num
  let W1 : Submodule ℂ (Lp ℂ 2 unitIntervalMeasure) :=
    Submodule.span ℂ (Set.range fun _ : Fin 1 ↦ muntzComplexPowerLp (0 : ℂ) (by norm_num))
  have hrange : (Set.range fun _ : ℕ ↦ muntzComplexPowerLp (0 : ℂ) (by norm_num)) =
      Set.range fun _ : Fin 1 ↦ muntzComplexPowerLp (0 : ℂ) (by norm_num) := by
    ext x; simp
  have hdist_pos : 0 < Metric.infDist (muntzComplexPowerLp (1 : ℂ) h1)
      (W1 : Set (Lp ℂ 2 unitIntervalMeasure)) := by
    rw [infDist_muntzComplexPowerLp_span_range (fun i j _ ↦ Fin.ext (by omega))
      (fun _ ↦ by norm_num) h1]
    simp only [Complex.one_re, Fin.prod_univ_one, sub_zero, norm_one, Complex.star_def,
      map_zero, add_zero, show (1 : ℂ) + 1 = (2 : ℂ) by norm_num, Complex.norm_ofNat]
    positivity
  have hmem : muntzComplexPowerLp (1 : ℂ) h1 ∈ W1.topologicalClosure := by
    have : W1.topologicalClosure = ⊤ := by dsimp [W1]; rw [← hrange]; exact htop
    rw [this]; trivial
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe,
    Metric.mem_closure_iff_infDist_zero ⟨0, Submodule.zero_mem W1⟩] at hmem
  linarith

end MeasureTheory

end
