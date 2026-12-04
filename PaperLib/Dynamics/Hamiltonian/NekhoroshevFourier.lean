/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Hamiltonian.NekhoroshevDomain
public import PaperLib.Dynamics.Hamiltonian.NekhoroshevGeometry
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Analysis.Analytic.Complexification.Neighborhood
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.UniformLimit
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Complex Fourier Series on Angle Strips and Homological Equations

This module develops the multivariate Fourier analysis on complex angle strips
`Dynamics.complexDom G r s` required for Nekhoroshev's normal-form iteration:

1. **Exponential lattice sums**: `Dynamics.summable_exp_neg_intL1Norm` and
   `Dynamics.tsum_exp_neg_intL1Norm_le` prove
   $\sum_{k \in \mathbb{Z}^\iota} e^{-a\|k\|_1} \le (1 + 2/a)^{|\iota|}$ for all $a > 0$,
   together with an explicit high-frequency tail estimate.
2. **Fourier modes and coefficients**: `Dynamics.fourierModeN` and `Dynamics.fourierCoeff` on
   the unit cube `Dynamics.unitCubeN`, with holomorphicity in the action variable via
   `TauCeti.analyticAt_integral_smul`, conjugation symmetry, exponential strip decay
   `Dynamics.norm_fourierCoeff_le` via coordinate-by-coordinate contour shifting
   (`TauCeti.integral_eq_integral_add_mul_I_of_differentiableOn_strip`), and Fourier inversion
   `Dynamics.hasSum_fourierSeries` on the entire complex strip `Dynamics.complexDom G r s`.
3. **Homological decomposition**: `Dynamics.exists_homological_decomposition` splits a
   $2\pi$-periodic, conjugation-symmetric holomorphic perturbation $g$ into resonant,
   nonresonant, and high-frequency tail parts
   $g = g_{\mathrm{res}} + g_{\mathrm{nr}} + g_{\mathrm{tail}}$ and solves the homological
   equation $\{H_0, \chi\} = -g_{\mathrm{nr}}$ with explicit supremum estimates on shrunk angle
   strips and $M^\perp$-invariance of $g_{\mathrm{res}}$.
-/

@[expose] public section

open Complex Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace Real

namespace Dynamics

/-! ### Part 1: Exponential lattice sums -/

section LatticeSums

private lemma sum_Icc_pow_natAbs (r : ℝ) (N : ℕ) :
    ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), r ^ n.natAbs =
      1 + 2 * ∑ m ∈ Finset.range N, r ^ (m + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsplit : Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
        insert (-((N + 1 : ℕ) : ℤ))
          (insert ((N + 1 : ℕ) : ℤ) (Finset.Icc (-(N : ℤ)) (N : ℤ))) := by
      ext z
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot1 : ((N + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      simp only [Finset.mem_Icc]; omega
    have hnot2 : (-((N + 1 : ℕ) : ℤ)) ∉
        insert ((N + 1 : ℕ) : ℤ) (Finset.Icc (-(N : ℤ)) (N : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnot2, Finset.sum_insert hnot1, ih, Finset.sum_range_succ]
    simp only [Int.natAbs_neg, Int.natAbs_natCast]
    ring

private lemma sum_Icc_exp_neg_abs_le {a : ℝ} (ha : 0 < a) (N : ℕ) :
    ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Real.exp (-a * |(n : ℝ)|) ≤ 1 + 2 / a := by
  set r : ℝ := Real.exp (-a)
  have hr_pos : 0 < r := Real.exp_pos (-a)
  have hr_lt : r < 1 := by
    rw [show (1 : ℝ) = Real.exp 0 from Real.exp_zero.symm]
    exact Real.exp_lt_exp.mpr (by linarith)
  have h1mr : 0 < 1 - r := sub_pos.mpr hr_lt
  have hterm : ∀ n : ℤ, Real.exp (-a * |(n : ℝ)|) = r ^ n.natAbs := fun n ↦ by
    have habs : |(n : ℝ)| = (n.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [habs, mul_comm, Real.exp_nat_mul]
  simp_rw [hterm]
  rw [sum_Icc_pow_natAbs]
  have hgeom : ∑ m ∈ Finset.range N, r ^ (m + 1) ≤ r / (1 - r) := by
    have hmul : (1 - r) * ∑ m ∈ Finset.range N, r ^ (m + 1) = r * (1 - r ^ N) := by
      have hg : (∑ m ∈ Finset.range N, r ^ m) * (1 - r) = 1 - r ^ N := by
        have := geom_sum_mul_neg r N
        linarith
      calc
        (1 - r) * ∑ m ∈ Finset.range N, r ^ (m + 1)
            = r * ((∑ m ∈ Finset.range N, r ^ m) * (1 - r)) := by
          simp_rw [pow_succ']
          rw [← Finset.mul_sum]
          ring
        _ = r * (1 - r ^ N) := by rw [hg]
    have hle : r * (1 - r ^ N) ≤ r := by
      have hpow : 0 ≤ r ^ N := pow_nonneg hr_pos.le N
      nlinarith
    rw [le_div_iff₀ h1mr]
    linarith
  have hrat : r / (1 - r) ≤ 1 / a := by
    have hexp : 1 + a ≤ Real.exp a := by linarith [Real.add_one_le_exp a]
    have hr_inv : r * Real.exp a = 1 := by
      simp only [r, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [div_le_div_iff₀ h1mr ha]
    have hmul : (1 - r) * Real.exp a = Real.exp a - 1 := by linarith
    have hpos_e : 0 < Real.exp a := Real.exp_pos a
    nlinarith
  calc
    1 + 2 * ∑ m ∈ Finset.range N, r ^ (m + 1) ≤ 1 + 2 * (1 / a) := by linarith
    _ = 1 + 2 / a := by ring

private lemma sum_finset_exp_neg_intL1Norm_le {ι : Type*} [Fintype ι] {a : ℝ} (ha : 0 < a)
    (s : Finset (ι → ℤ)) :
    ∑ k ∈ s, Real.exp (-a * intL1NormN k) ≤ (1 + 2 / a) ^ Fintype.card ι := by
  classical
  let N : ℕ := s.sup fun k ↦ Finset.univ.sup fun i ↦ (k i).natAbs
  let box : Finset (ι → ℤ) := Fintype.piFinset fun _ : ι ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hsub : s ⊆ box := by
    intro k hk
    rw [Fintype.mem_piFinset]
    intro i
    have hle_i : (k i).natAbs ≤ Finset.univ.sup fun j ↦ (k j).natAbs :=
      Finset.le_sup (f := fun j ↦ (k j).natAbs) (Finset.mem_univ i)
    have hle_N : (k i).natAbs ≤ N :=
      hle_i.trans (Finset.le_sup (f := fun m ↦ Finset.univ.sup fun j ↦ (m j).natAbs) hk)
    rw [Finset.mem_Icc]
    have habs : |k i| ≤ (N : ℤ) := by
      rw [Int.abs_eq_natAbs]; exact_mod_cast hle_N
    exact abs_le.mp habs
  calc
    ∑ k ∈ s, Real.exp (-a * intL1NormN k)
        ≤ ∑ k ∈ box, Real.exp (-a * intL1NormN k) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ (Real.exp_pos _).le
    _ = ∑ k ∈ box, ∏ i : ι, Real.exp (-a * |(k i : ℝ)|) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [intL1NormN_def, Finset.mul_sum, Real.exp_sum]
    _ = ∏ _i : ι, ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Real.exp (-a * |(n : ℝ)|) :=
      Finset.sum_prod_piFinset (Finset.Icc (-(N : ℤ)) (N : ℤ))
        (fun _ n ↦ Real.exp (-a * |(n : ℝ)|))
    _ = (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Real.exp (-a * |(n : ℝ)|)) ^ Fintype.card ι := by
      simp
    _ ≤ (1 + 2 / a) ^ Fintype.card ι :=
      pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)
        (sum_Icc_exp_neg_abs_le ha N) _

/-- Summability of $\sum_{k \in \mathbb{Z}^\iota} e^{-a \|k\|_1}$ for $a > 0$. -/
lemma summable_exp_neg_intL1Norm {ι : Type*} [Fintype ι] {a : ℝ} (ha : 0 < a) :
    Summable (fun k : ι → ℤ ↦ Real.exp (-a * intL1NormN k)) :=
  summable_of_sum_le (fun _ ↦ (Real.exp_pos _).le) (sum_finset_exp_neg_intL1Norm_le ha)

/-- Explicit upper bound $\sum_{k \in \mathbb{Z}^\iota} e^{-a\|k\|_1} \le (1 + 2/a)^{|\iota|}$. -/
theorem tsum_exp_neg_intL1Norm_le {ι : Type*} [Fintype ι] {a : ℝ} (ha : 0 < a) :
    ∑' k : ι → ℤ, Real.exp (-a * intL1NormN k) ≤ (1 + 2 / a) ^ Fintype.card ι :=
  Real.tsum_le_of_sum_le (fun _ ↦ (Real.exp_pos _).le) (sum_finset_exp_neg_intL1Norm_le ha)

/-- High-frequency tail sum bound for $\sum_{\|k\|_1 > K} e^{-(a+b)\|k\|_1}$. -/
theorem tsum_exp_neg_intL1Norm_tail_le {ι : Type*} [Fintype ι] {a b K : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) :
    ∑' k : ι → ℤ, (if K < intL1NormN k then Real.exp (-(a + b) * intL1NormN k) else 0) ≤
      Real.exp (-b * K) * (1 + 2 / a) ^ Fintype.card ι := by
  have hmaj : ∀ k : ι → ℤ,
      (if K < intL1NormN k then Real.exp (-(a + b) * intL1NormN k) else 0) ≤
        Real.exp (-b * K) * Real.exp (-a * intL1NormN k) := by
    intro k
    split_ifs with hk
    · rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith)
    · positivity
  have hsum_maj : Summable (fun k : ι → ℤ ↦ Real.exp (-b * K) * Real.exp (-a * intL1NormN k)) :=
    (summable_exp_neg_intL1Norm ha).mul_left _
  have hsum_lhs : Summable (fun k : ι → ℤ ↦
      if K < intL1NormN k then Real.exp (-(a + b) * intL1NormN k) else 0) :=
    Summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity) hmaj hsum_maj
  calc
    ∑' k : ι → ℤ, (if K < intL1NormN k then Real.exp (-(a + b) * intL1NormN k) else 0)
        ≤ ∑' k : ι → ℤ, Real.exp (-b * K) * Real.exp (-a * intL1NormN k) :=
      hsum_lhs.tsum_le_tsum hmaj hsum_maj
    _ = Real.exp (-b * K) * ∑' k : ι → ℤ, Real.exp (-a * intL1NormN k) := tsum_mul_left
    _ ≤ Real.exp (-b * K) * (1 + 2 / a) ^ Fintype.card ι :=
      mul_le_mul_of_nonneg_left (tsum_exp_neg_intL1Norm_le ha) (Real.exp_pos _).le

end LatticeSums

/-! ### Part 2: Complex Fourier modes and partial derivatives -/

section FourierModes

variable {ι : Type*}

/-- Complex exponential Fourier mode $e^{i \langle k, \theta \rangle}$ on $\mathbb{C}^\iota$. -/
noncomputable def fourierModeN [Fintype ι] (k : ι → ℤ) (θ : ι → ℂ) : ℂ :=
  Complex.exp (Complex.I * ∑ i : ι, (k i : ℂ) * θ i)

/-- The unit cube $(0, 1]^\iota \subset \mathbb{R}^\iota$. -/
def unitCubeN (ι : Type*) : Set (ι → ℝ) :=
  Set.univ.pi fun _ : ι ↦ Set.Ioc (0 : ℝ) 1

@[simp] lemma fourierModeN_zero [Fintype ι] (θ : ι → ℂ) : fourierModeN 0 θ = 1 := by
  simp [fourierModeN]

@[simp] lemma fourierMode_add_twoPiLatticeC [Fintype ι] (k m : ι → ℤ) (θ : ι → ℂ) :
    fourierModeN k (θ + twoPiLatticeC m) = fourierModeN k θ := by
  simp only [fourierModeN]
  have hsum : Complex.I * ∑ i : ι, (k i : ℂ) * (θ + twoPiLatticeC m) i =
      Complex.I * ∑ i : ι, (k i : ℂ) * θ i +
        ((∑ i : ι, k i * m i : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    simp only [Pi.add_apply, twoPiLatticeC_apply, mul_add, Finset.sum_add_distrib, Int.cast_sum,
      Int.cast_mul, Finset.sum_mul, Finset.mul_sum]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsum, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma fourierMode_star [Fintype ι] (k : ι → ℤ) (θ : ι → ℂ) :
    fourierModeN k (star θ) = star (fourierModeN (-k) θ) := by
  simp only [fourierModeN, RCLike.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
    map_sum, Pi.neg_apply, Int.cast_neg, Pi.star_apply, map_neg, map_intCast]
  congr 1
  simp only [neg_mul, mul_neg, Finset.sum_neg_distrib, neg_neg]

lemma norm_fourierMode_eq [Fintype ι] (k : ι → ℤ) (θ : ι → ℂ) :
    ‖fourierModeN k θ‖ = Real.exp (-∑ i : ι, (k i : ℝ) * (θ i).im) := by
  rw [fourierModeN, Complex.norm_exp]
  congr 1
  simp only [Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, one_mul, zero_sub,
    Complex.im_sum, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero]

lemma norm_fourierMode_le_of_im_le [Fintype ι] {s : ℝ} (k : ι → ℤ) {θ : ι → ℂ}
    (hθ : ∀ i, |(θ i).im| ≤ s) :
    ‖fourierModeN k θ‖ ≤ Real.exp (s * intL1NormN k) := by
  rw [norm_fourierMode_eq]
  apply Real.exp_le_exp.mpr
  rw [intL1NormN_def, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h1 : -((k i : ℝ) * (θ i).im) ≤ |(k i : ℝ) * (θ i).im| := neg_le_abs _
  rw [abs_mul] at h1
  calc
    -((k i : ℝ) * (θ i).im) ≤ |(k i : ℝ)| * |(θ i).im| := h1
    _ ≤ |(k i : ℝ)| * s := mul_le_mul_of_nonneg_left (hθ i) (abs_nonneg _)
    _ = s * |(k i : ℝ)| := mul_comm _ _

lemma norm_fourierMode_le_of_mem_angleStrip [Fintype ι] {s : ℝ} (k : ι → ℤ) {θ : ι → ℂ}
    (hθ : θ ∈ angleStrip s) :
    ‖fourierModeN k θ‖ ≤ Real.exp (s * intL1NormN k) :=
  norm_fourierMode_le_of_im_le k fun i ↦ (hθ i).le

lemma norm_fourierMode_of_real [Fintype ι] (k : ι → ℤ) (u : ι → ℝ) :
    ‖fourierModeN k (fun i ↦ (u i : ℂ))‖ = 1 := by
  rw [norm_fourierMode_eq]
  simp

private lemma fourierMode_eq_mFourier [Fintype ι] (k : ι → ℤ) (u : ι → ℝ) :
    fourierModeN k (fun i ↦ ((2 * Real.pi * u i : ℝ) : ℂ)) =
      UnitAddTorus.mFourier k (fun i ↦ (u i : UnitAddCircle)) := by
  rw [fourierModeN, UnitAddTorus.mFourier, ContinuousMap.coe_mk, Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [fourier_coe_apply]
  congr 1
  push_cast
  ring

lemma differentiable_fourierMode [Fintype ι] (k : ι → ℤ) :
    Differentiable ℂ (fourierModeN k) := by
  refine Complex.differentiable_exp.comp ?_
  refine (differentiable_const Complex.I).mul ?_
  exact Differentiable.fun_sum fun i _ ↦
    (differentiable_const (k i : ℂ)).mul
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) i).differentiable

lemma partialTheta_fourierMode_mul [Fintype ι] {c : (ι → ℂ) → ℂ} {z : (ι → ℂ) × (ι → ℂ)}
    (hc : DifferentiableAt ℂ c z.2) (k : ι → ℤ) (j : ι) :
    partialTheta (fun w : (ι → ℂ) × (ι → ℂ) ↦ c w.2 * fourierModeN k w.1) j z =
      Complex.I * (k j : ℂ) * c z.2 * fourierModeN k z.1 := by
  let L : (ι → ℂ) →L[ℂ] ℂ :=
    ∑ i : ι, (Complex.I * (k i : ℂ)) • ContinuousLinearMap.proj (R := ℂ) i
  have hlin : HasFDerivAt (fun θ : ι → ℂ ↦ Complex.I * ∑ i : ι, (k i : ℂ) * θ i) L z.1 := by
    have heq : (fun θ : ι → ℂ ↦ Complex.I * ∑ i : ι, (k i : ℂ) * θ i) = ⇑L := by
      funext θ
      simp only [L, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [heq]
    exact L.hasFDerivAt
  have hexp : HasFDerivAt (fourierModeN k) (fourierModeN k z.1 • L) z.1 :=
    (Complex.hasDerivAt_exp _).comp_hasFDerivAt z.1 hlin
  have hprod : HasFDerivAt (fun w : (ι → ℂ) × (ι → ℂ) ↦ c w.2 * fourierModeN k w.1)
      (c z.2 • ((fourierModeN k z.1 • L).comp (ContinuousLinearMap.fst ℂ _ _)) +
        fourierModeN k z.1 • ((fderiv ℂ c z.2).comp (ContinuousLinearMap.snd ℂ _ _))) z := by
    have h1 : HasFDerivAt (fun w : (ι → ℂ) × (ι → ℂ) ↦ c w.2)
        ((fderiv ℂ c z.2).comp (ContinuousLinearMap.snd ℂ _ _)) z :=
      hc.hasFDerivAt.comp z hasFDerivAt_snd
    have h2 : HasFDerivAt (fun w : (ι → ℂ) × (ι → ℂ) ↦ fourierModeN k w.1)
        ((fourierModeN k z.1 • L).comp (ContinuousLinearMap.fst ℂ _ _)) z :=
      hexp.comp z hasFDerivAt_fst
    exact h1.mul h2
  rw [partialTheta_def, hprod.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', map_zero, smul_eq_mul]
  have hLj : L (stdBasisC j) = Complex.I * (k j : ℂ) := by
    simp only [L, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [stdBasisC_ne hij]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  rw [hLj]
  ring

/-- Action-frequency inner product $\sum_j k_j \partial_{I_j} h_{\mathbb{C}}(I)$. -/
noncomputable def freqDot [Fintype ι] (h_C : (ι → ℂ) → ℂ) (k : ι → ℤ) (I : ι → ℂ) : ℂ :=
  ∑ j : ι, (k j : ℂ) * fderiv ℂ h_C I (stdBasisC j)

lemma partialTheta_actionOnly [Finite ι] {h_C : (ι → ℂ) → ℂ} {z : (ι → ℂ) × (ι → ℂ)}
    (hh : DifferentiableAt ℂ h_C z.2) (j : ι) :
    partialTheta (fun w : (ι → ℂ) × (ι → ℂ) ↦ h_C w.2) j z = 0 := by
  cases nonempty_fintype ι
  have hfd : HasFDerivAt (fun w : (ι → ℂ) × (ι → ℂ) ↦ h_C w.2)
      ((fderiv ℂ h_C z.2).comp (ContinuousLinearMap.snd ℂ _ _)) z :=
    hh.hasFDerivAt.comp z hasFDerivAt_snd
  simp [partialTheta_def, hfd.fderiv]

lemma partialI_actionOnly [Finite ι] {h_C : (ι → ℂ) → ℂ} {z : (ι → ℂ) × (ι → ℂ)}
    (hh : DifferentiableAt ℂ h_C z.2) (j : ι) :
    partialI (fun w : (ι → ℂ) × (ι → ℂ) ↦ h_C w.2) j z = fderiv ℂ h_C z.2 (stdBasisC j) := by
  cases nonempty_fintype ι
  have hfd : HasFDerivAt (fun w : (ι → ℂ) × (ι → ℂ) ↦ h_C w.2)
      ((fderiv ℂ h_C z.2).comp (ContinuousLinearMap.snd ℂ _ _)) z :=
    hh.hasFDerivAt.comp z hasFDerivAt_snd
  simp [partialI_def, hfd.fderiv]

lemma complexPoisson_actionOnly_fourierMode [Fintype ι] {h_C c : (ι → ℂ) → ℂ}
    {z : (ι → ℂ) × (ι → ℂ)} (hh : DifferentiableAt ℂ h_C z.2) (hc : DifferentiableAt ℂ c z.2)
    (k : ι → ℤ) :
    complexPoisson (fun w ↦ h_C w.2) (fun w ↦ c w.2 * fourierModeN k w.1) z =
      -(Complex.I * freqDot h_C k z.2) * c z.2 * fourierModeN k z.1 := by
  simp only [complexPoisson_def, partialTheta_actionOnly hh, zero_mul, zero_sub,
    partialI_actionOnly hh, partialTheta_fourierMode_mul hc, freqDot, Finset.sum_neg_distrib,
    Finset.mul_sum, Finset.sum_mul, neg_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

lemma differentiableOn_freqDot [Fintype ι] {V : Set (ι → ℂ)} {h_C : (ι → ℂ) → ℂ}
    (hV : IsOpen V) (hh : DifferentiableOn ℂ h_C V) (k : ι → ℤ) :
    DifferentiableOn ℂ (freqDot h_C k) V := by
  have hfd : DifferentiableOn ℂ (fderiv ℂ h_C) V :=
    ((hh.contDiffOn_of_finiteDimensional (n := 2) hV).fderiv_of_isOpen hV
      (by norm_num)).differentiableOn one_ne_zero
  refine DifferentiableOn.fun_sum fun j _ ↦ (differentiableOn_const _).mul ?_
  exact (ContinuousLinearMap.apply ℂ ℂ (stdBasisC j)).differentiable.comp_differentiableOn hfd

lemma freqDot_star [Fintype ι] {V : Set (ι → ℂ)} {h_C : (ι → ℂ) → ℂ}
    (hV : IsOpen V) (hVstar : ∀ I, star I ∈ V ↔ I ∈ V)
    (hh : DifferentiableOn ℂ h_C V) (hhstar : ∀ I ∈ V, h_C (star I) = star (h_C I))
    (k : ι → ℤ) {I : ι → ℂ} (hI : I ∈ V) :
    freqDot h_C k (star I) = star (freqDot h_C k I) := by
  let H₀ : (ι → ℂ) × (ι → ℂ) → ℂ := fun w ↦ h_C w.2
  have hW : IsOpen ((Set.univ : Set (ι → ℂ)) ×ˢ V) := isOpen_univ.prod hV
  have hWstar : ∀ z : (ι → ℂ) × (ι → ℂ),
      star z ∈ (Set.univ : Set (ι → ℂ)) ×ˢ V ↔ z ∈ (Set.univ : Set (ι → ℂ)) ×ˢ V := fun z ↦ by
    simp [hVstar]
  have hH₀ : DifferentiableOn ℂ H₀ (Set.univ ×ˢ V) := hh.comp differentiableOn_snd (fun _ hz ↦ hz.2)
  have hH₀star : IsRealSymmC H₀ (Set.univ ×ˢ V) := fun z hz ↦ hhstar z.2 hz.2
  simp only [freqDot, star_sum, star_mul, Complex.star_def, map_intCast]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm ((starRingEnd ℂ) _)]
  congr 1
  have hI' : star I ∈ V := (hVstar I).mpr hI
  have h1 : fderiv ℂ h_C (star I) (stdBasisC j) = partialI H₀ j (star (0, I)) := by
    have hst : star ((0 : ι → ℂ), I) = (0, star I) := Prod.ext (star_zero _) rfl
    rw [hst, partialI_actionOnly (hh.differentiableAt (hV.mem_nhds hI'))]
  have h2 : fderiv ℂ h_C I (stdBasisC j) = partialI H₀ j (0, I) := by
    rw [partialI_actionOnly (hh.differentiableAt (hV.mem_nhds hI))]
  rw [h1, h2]
  exact isRealSymmC_fderiv_apply hW hWstar hH₀ hH₀star (v := (0, stdBasisC j))
    (Prod.ext (star_zero _) (star_stdBasisC j)) (0, I) ⟨Set.mem_univ _, hI⟩

lemma freqDot_neg [Fintype ι] (h_C : (ι → ℂ) → ℂ) (k : ι → ℤ) (I : ι → ℂ) :
    freqDot h_C (-k) I = -freqDot h_C k I := by
  simp [freqDot]

end FourierModes

/-! ### Part 3: Fourier coefficients, contour shift, and strip inversion -/

section FourierAnalysis

variable {ι : Type*}

/-- The $k$-th Fourier coefficient of $g(\theta, I)$ as an integral over $(0, 1]^\iota$. -/
noncomputable def fourierCoeff [Fintype ι] (g : (ι → ℂ) × (ι → ℂ) → ℂ) (k : ι → ℤ)
    (I : ι → ℂ) : ℂ :=
  ∫ u in unitCubeN ι,
    fourierModeN (-k) (fun i ↦ ((2 * Real.pi * u i : ℝ) : ℂ)) *
      g (fun i ↦ ((2 * Real.pi * u i : ℝ) : ℂ), I)

lemma volume_unitCubeN [Fintype ι] :
    (volume : Measure (ι → ℝ)) (unitCubeN ι) = 1 := by
  rw [unitCubeN, volume_pi_pi]
  simp

/-- Holomorphicity of each Fourier coefficient in the action variable `I`. -/
theorem differentiableOn_fourierCoeff [Fintype ι]
    {G : Set (EuclideanSpace ℝ ι)} {r s : ℝ} (hs : 0 < s)
    {g : (ι → ℂ) × (ι → ℂ) → ℂ} (hg : DifferentiableOn ℂ g (complexDom G r s))
    (k : ι → ℤ) :
    DifferentiableOn ℂ (fourierCoeff g k) (actionThick G r) := by
  let clamp : (ι → ℝ) → (ι → ℂ) := fun u i ↦ ((2 * Real.pi * max 0 (min 1 (u i)) : ℝ) : ℂ)
  let K : Set (ι → ℂ) :=
    (fun u : ι → ℝ ↦ fun i : ι ↦ ((2 * Real.pi * u i : ℝ) : ℂ)) ''
      Set.univ.pi (fun _ : ι ↦ Set.Icc (0 : ℝ) 1)
  have hK_comp : IsCompact K := by
    refine (isCompact_univ_pi fun _ ↦ isCompact_Icc).image ?_
    exact continuous_pi fun i ↦ Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_apply i))
  have hclamp_cont : Continuous clamp :=
    continuous_pi fun i ↦ Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_const.max (continuous_const.min (continuous_apply i))))
  have hclamp_K : ∀ u, clamp u ∈ K := fun u ↦ by
    refine ⟨fun i ↦ max 0 (min 1 (u i)), fun i _ ↦ ⟨le_max_left _ _, ?_⟩, rfl⟩
    exact max_le zero_le_one (min_le_left _ _)
  have hK_strip : ∀ θ ∈ K, θ ∈ angleStrip s := by
    rintro _ ⟨u, _, rfl⟩ i
    simpa using hs
  let f : (ι → ℂ) × (ι → ℂ) → ℂ := fun p ↦ g (p.2, p.1)
  have hf_diff : DifferentiableOn ℂ f (actionThick G r ×ˢ angleStrip s) :=
    hg.comp (differentiableOn_snd.prodMk differentiableOn_fst) fun p hp ↦ ⟨hp.2, hp.1⟩
  let μ : Measure (ι → ℝ) := volume.restrict (unitCubeN ι)
  have hμ_fin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    simp [μ, volume_unitCubeN]
  let w : (ι → ℝ) → ℂ := fun u ↦ fourierModeN (-k) (clamp u)
  have hw_cont : Continuous w :=
    (differentiable_fourierMode (-k)).continuous.comp hclamp_cont
  have hw_bd : ∀ u, ‖w u‖ ≤ 1 := fun u ↦ by
    simpa [w, clamp] using (norm_fourierMode_of_real (-k)
      (fun i ↦ 2 * Real.pi * max 0 (min 1 (u i)))).le
  have hw_int : Integrable w μ :=
    Integrable.of_bound hw_cont.aestronglyMeasurable 1 (Filter.Eventually.of_forall hw_bd)
  have hEq : fourierCoeff g k = fun I ↦ ∫ u, w u • f (I, clamp u) ∂μ := by
    funext I
    dsimp only [fourierCoeff, μ]
    refine MeasureTheory.setIntegral_congr_fun
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) fun u hu ↦ ?_
    have hcl : clamp u = fun i ↦ ((2 * Real.pi * u i : ℝ) : ℂ) := by
      funext i
      have hi : 0 < u i ∧ u i ≤ 1 := hu i (Set.mem_univ i)
      simp [clamp, min_eq_right hi.2, max_eq_right hi.1.le]
    simp [w, f, hcl]
  rw [hEq]
  intro I₀ hI₀
  have hf_an : ∀ θ ∈ K, AnalyticAt ℂ f (I₀, θ) := fun θ hθ ↦
    hf_diff.analyticAt_of_finiteDimensional
      (((isOpen_actionThick G r).prod (isOpen_angleStrip s)).mem_nhds ⟨hI₀, hK_strip θ hθ⟩)
  exact (TauCeti.analyticAt_integral_smul (μ := μ) hK_comp hclamp_cont hclamp_K hf_an
    hw_int).differentiableAt.differentiableWithinAt

/-- Conjugation symmetry of Fourier coefficients for conjugation-symmetric `g`. -/
lemma fourierCoeff_star [Fintype ι] {G : Set (EuclideanSpace ℝ ι)} {r s : ℝ} (hs : 0 < s)
    {g : (ι → ℂ) × (ι → ℂ) → ℂ} (hgstar : IsRealSymmC g (complexDom G r s))
    (k : ι → ℤ) {I : ι → ℂ} (hI : I ∈ actionThick G r) :
    fourierCoeff g k (star I) = star (fourierCoeff g (-k) I) := by
  dsimp only [fourierCoeff]
  simp only [RCLike.star_def, ← integral_conj]
  refine MeasureTheory.setIntegral_congr_fun
    (MeasurableSet.univ_pi fun _ : ι ↦ (measurableSet_Ioc : MeasurableSet (Set.Ioc (0 : ℝ) 1)))
    fun u _ ↦ ?_
  let θ : ι → ℂ := fun i ↦ ((2 * Real.pi * u i : ℝ) : ℂ)
  have hθ_star : star θ = θ := by funext i; simp [θ]
  have hθ_strip : θ ∈ angleStrip s := fun i ↦ by simpa [θ] using hs
  have hg_eq : g (θ, star I) = star (g (θ, I)) := by
    have hst : star (θ, I) = (θ, star I) := Prod.ext hθ_star rfl
    have := hgstar (θ, I) ⟨hθ_strip, hI⟩
    rwa [hst] at this
  have hmode : fourierModeN (-k) θ = star (fourierModeN (- -k) θ) := by
    have := fourierMode_star (-k) θ
    rwa [hθ_star] at this
  change fourierModeN (-k) θ * g (θ, star I) = (starRingEnd ℂ) (fourierModeN (- -k) θ * g (θ, I))
  rw [hg_eq, hmode]
  simp [RCLike.star_def]

/-- Multi-dimensional contour shift on `Fin n` by induction on `n`, using
`TauCeti.integral_eq_integral_add_mul_I_of_differentiableOn_strip` on one coordinate at a time. -/
private lemma integral_unitCube_fin_shift :
    ∀ (n : ℕ) (H : (Fin n → ℂ) → ℂ) {s : ℝ}, 0 < s →
      DifferentiableOn ℂ H (angleStrip s) →
      (∀ θ ∈ angleStrip s, ∀ m : Fin n → ℤ, H (θ + twoPiLatticeC m) = H θ) →
      ∀ (y : Fin n → ℝ), (∀ i, |y i| < s) →
      ∫ u in unitCubeN (Fin n), H (fun i ↦ ((2 * Real.pi * u i : ℝ) : ℂ)) =
        ∫ u in unitCubeN (Fin n),
          H (fun i ↦ ((2 * Real.pi * u i : ℝ) : ℂ) + (y i : ℂ) * Complex.I)
  | 0, H, _, _, _, _, y, _ => by
    congr 1; funext u; congr 1; funext i; exact i.elim0
  | n + 1, H, s, hs, hH, hHper, y, hy => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (0 : Fin (n + 1))
    have hmp : MeasurePreserving e volume volume :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
    have hpre : e ⁻¹' (Set.Ioc (0 : ℝ) 1 ×ˢ unitCubeN (Fin n)) = unitCubeN (Fin (n + 1)) := by
      ext u
      simp only [Set.mem_preimage, Set.mem_prod, unitCubeN, Set.mem_pi, Set.mem_univ,
        forall_const, e, MeasurableEquiv.piFinSuccAbove_apply]
      constructor
      · rintro ⟨h0, htail⟩ i
        refine Fin.cases h0 (fun j ↦ htail j) i
      · intro hu
        exact ⟨hu 0, fun j ↦ hu j.succ⟩
    have hsplit : ∀ F : (Fin (n + 1) → ℝ) → ℂ,
        ∫ u in unitCubeN (Fin (n + 1)), F u =
          ∫ p in Set.Ioc (0 : ℝ) 1 ×ˢ unitCubeN (Fin n), F (e.symm p) := fun F ↦ by
      rw [← hpre]
      have hcongr : (fun u ↦ F u) = (fun u ↦ F (e.symm (e u))) := by
        funext u; simp
      rw [hcongr]
      exact hmp.setIntegral_preimage_emb e.measurableEmbedding (fun p ↦ F (e.symm p))
        (Set.Ioc (0 : ℝ) 1 ×ˢ unitCubeN (Fin n))
    let f₀ : (Fin (n + 1) → ℝ) → ℂ := fun u ↦ H (fun i ↦ ((2 * Real.pi * u i : ℝ) : ℂ))
    let f₁ : (Fin (n + 1) → ℝ) → ℂ :=
      fun u ↦ H (fun i ↦ ((2 * Real.pi * u i : ℝ) : ℂ) + (y i : ℂ) * Complex.I)
    let f_mid : ℝ × (Fin n → ℝ) → ℂ := fun ⟨t, v⟩ ↦
      H (Fin.cons ((2 * Real.pi * t : ℝ) : ℂ)
        (fun j ↦ ((2 * Real.pi * v j : ℝ) : ℂ) + (y j.succ : ℂ) * Complex.I))
    let f_end : ℝ × (Fin n → ℝ) → ℂ := fun ⟨t, v⟩ ↦
      H (Fin.cons (((2 * Real.pi * t : ℝ) : ℂ) + (y 0 : ℂ) * Complex.I)
        (fun j ↦ ((2 * Real.pi * v j : ℝ) : ℂ) + (y j.succ : ℂ) * Complex.I))
    have hsymm_eval : ∀ (t : ℝ) (v : Fin n → ℝ),
        e.symm (t, v) = Fin.cons t v := fun t v ↦ by
      funext i
      refine Fin.cases ?_ (fun j ↦ ?_) i <;>
        simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have h0_eq : ∀ p : ℝ × (Fin n → ℝ),
        f₀ (e.symm p) = H (Fin.cons ((2 * Real.pi * p.1 : ℝ) : ℂ)
          (fun j ↦ ((2 * Real.pi * p.2 j : ℝ) : ℂ))) := fun ⟨t, v⟩ ↦ by
      simp only [f₀, hsymm_eval]
      congr 1; funext i; refine Fin.cases rfl (fun _ ↦ rfl) i
    have h1_eq : ∀ p : ℝ × (Fin n → ℝ), f₁ (e.symm p) = f_end p := fun ⟨t, v⟩ ↦ by
      simp only [f₁, f_end, hsymm_eval]
      congr 1; funext i; refine Fin.cases rfl (fun _ ↦ rfl) i
    have hbox_comp :
        IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ.pi (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1)) :=
      isCompact_Icc.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
    have hint_of_cont : ∀ (φ : ℝ × (Fin n → ℝ) → ℂ), Continuous φ →
        IntegrableOn φ (Set.Ioc (0 : ℝ) 1 ×ˢ unitCubeN (Fin n)) volume := fun φ hφ ↦
      (hφ.continuousOn.integrableOn_compact hbox_comp).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self (Set.pi_mono fun _ _ ↦ Set.Ioc_subset_Icc_self))
    have hcons_cont : ∀ (a : ℝ) (b : Fin n → ℝ),
        Continuous (fun p : ℝ × (Fin n → ℝ) ↦
          (Fin.cons (((2 * Real.pi * p.1 : ℝ) : ℂ) + (a : ℂ) * Complex.I)
            (fun j ↦ ((2 * Real.pi * p.2 j : ℝ) : ℂ) + (b j : ℂ) * Complex.I) :
            Fin (n + 1) → ℂ)) := fun a b ↦ by
      refine continuous_pi fun i ↦ ?_
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · exact (Complex.continuous_ofReal.comp
          (continuous_const.mul continuous_fst)).add continuous_const
      · exact (Complex.continuous_ofReal.comp
          (continuous_const.mul ((continuous_apply j).comp continuous_snd))).add continuous_const
    have h0_int : IntegrableOn (fun p ↦ f₀ (e.symm p))
        (Set.Ioc (0 : ℝ) 1 ×ˢ unitCubeN (Fin n)) volume := by
      refine hint_of_cont _ ?_
      have hsub : ∀ p : ℝ × (Fin n → ℝ),
          Fin.cons ((2 * Real.pi * p.1 : ℝ) : ℂ)
            (fun j ↦ ((2 * Real.pi * p.2 j : ℝ) : ℂ)) ∈ angleStrip s := fun p i ↦
        Fin.cases (by simpa using hs) (fun j ↦ by simpa using hs) i
      have hcont : Continuous (fun p : ℝ × (Fin n → ℝ) ↦
          H (Fin.cons ((2 * Real.pi * p.1 : ℝ) : ℂ)
            (fun j ↦ ((2 * Real.pi * p.2 j : ℝ) : ℂ)))) :=
        hH.continuousOn.comp_continuous (by simpa using hcons_cont 0 0) hsub
      exact hcont.congr fun p ↦ (h0_eq p).symm
    have hmid_int : IntegrableOn f_mid (Set.Ioc (0 : ℝ) 1 ×ˢ unitCubeN (Fin n)) volume := by
      refine hint_of_cont _ ?_
      have hsub : ∀ p : ℝ × (Fin n → ℝ),
          Fin.cons ((2 * Real.pi * p.1 : ℝ) : ℂ)
            (fun j ↦ ((2 * Real.pi * p.2 j : ℝ) : ℂ) + (y j.succ : ℂ) * Complex.I) ∈
            angleStrip s := fun p i ↦
        Fin.cases (by simpa using hs) (fun j ↦ by simpa using hy j.succ) i
      exact hH.continuousOn.comp_continuous (by simpa using hcons_cont 0 (fun j ↦ y j.succ)) hsub
    have hend_int : IntegrableOn f_end (Set.Ioc (0 : ℝ) 1 ×ˢ unitCubeN (Fin n)) volume := by
      refine hint_of_cont _ ?_
      have hsub : ∀ p : ℝ × (Fin n → ℝ),
          Fin.cons (((2 * Real.pi * p.1 : ℝ) : ℂ) + (y 0 : ℂ) * Complex.I)
            (fun j ↦ ((2 * Real.pi * p.2 j : ℝ) : ℂ) + (y j.succ : ℂ) * Complex.I) ∈
            angleStrip s := fun p i ↦
        Fin.cases (by simpa using hy 0) (fun j ↦ by simpa using hy j.succ) i
      exact hH.continuousOn.comp_continuous (hcons_cont (y 0) (fun j ↦ y j.succ)) hsub
    rw [hsplit f₀, hsplit f₁]
    have hstep1 : ∫ p in Set.Ioc (0 : ℝ) 1 ×ˢ unitCubeN (Fin n), f₀ (e.symm p) =
        ∫ p in Set.Ioc (0 : ℝ) 1 ×ˢ unitCubeN (Fin n), f_mid p := by
      rw [Measure.volume_eq_prod] at h0_int hmid_int ⊢
      rw [MeasureTheory.setIntegral_prod _ h0_int, MeasureTheory.setIntegral_prod _ hmid_int]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
      let Ht : (Fin n → ℂ) → ℂ := fun w ↦ H (Fin.cons ((2 * Real.pi * t : ℝ) : ℂ) w)
      have hcons_diff : Differentiable ℂ (fun w : Fin n → ℂ ↦
          (Fin.cons ((2 * Real.pi * t : ℝ) : ℂ) w : Fin (n + 1) → ℂ)) :=
        differentiable_pi.mpr fun i ↦ by
          refine Fin.cases ?_ (fun j ↦ ?_) i
          · exact differentiable_const _
          · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) j).differentiable
      have hHt : DifferentiableOn ℂ Ht (angleStrip s) :=
        hH.comp hcons_diff.differentiableOn fun w hw i ↦
          Fin.cases (by simpa using hs) (fun j ↦ hw j) i
      have hHt_per : ∀ w ∈ angleStrip s, ∀ m : Fin n → ℤ, Ht (w + twoPiLatticeC m) = Ht w := by
        intro w hw m
        have heq : Fin.cons ((2 * Real.pi * t : ℝ) : ℂ) (w + twoPiLatticeC m) =
            Fin.cons ((2 * Real.pi * t : ℝ) : ℂ) w + twoPiLatticeC (Fin.cons 0 m) := by
          funext i
          refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
        change H (Fin.cons ((2 * Real.pi * t : ℝ) : ℂ) (w + twoPiLatticeC m)) =
          H (Fin.cons ((2 * Real.pi * t : ℝ) : ℂ) w)
        rw [heq]
        exact hHper _ (fun i ↦ Fin.cases (by simpa using hs) (fun j ↦ hw j) i) (Fin.cons 0 m)
      have hih := integral_unitCube_fin_shift n Ht hs hHt hHt_per (fun j ↦ y j.succ)
        (fun j ↦ hy j.succ)
      simpa only [h0_eq, Ht, f_mid] using hih
    have hstep2 : ∫ p in Set.Ioc (0 : ℝ) 1 ×ˢ unitCubeN (Fin n), f_mid p =
        ∫ p in Set.Ioc (0 : ℝ) 1 ×ˢ unitCubeN (Fin n), f_end p := by
      rw [Measure.volume_eq_prod] at hmid_int hend_int ⊢
      have hmid_int' : Integrable f_mid
          ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod (volume.restrict (unitCubeN (Fin n)))) := by
        simpa [MeasureTheory.IntegrableOn, ← MeasureTheory.Measure.prod_restrict] using hmid_int
      have hend_int' : Integrable f_end
          ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod (volume.restrict (unitCubeN (Fin n)))) := by
        simpa [MeasureTheory.IntegrableOn, ← MeasureTheory.Measure.prod_restrict] using hend_int
      simp only [← MeasureTheory.Measure.prod_restrict]
      rw [MeasureTheory.integral_prod_symm _ hmid_int',
        MeasureTheory.integral_prod_symm _ hend_int']
      refine MeasureTheory.setIntegral_congr_fun
        (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) fun v _ ↦ ?_
      let wv : Fin n → ℂ := fun j ↦ ((2 * Real.pi * v j : ℝ) : ℂ) + (y j.succ : ℂ) * Complex.I
      let h1 : ℂ → ℂ := fun ζ ↦ H (Fin.cons ζ wv)
      have hcons1_diff : Differentiable ℂ (fun ζ : ℂ ↦ (Fin.cons ζ wv : Fin (n + 1) → ℂ)) :=
        differentiable_pi.mpr fun i ↦ by
          refine Fin.cases ?_ (fun j ↦ ?_) i
          · exact differentiable_id
          · exact differentiable_const _
      have hh1_diff : DifferentiableOn ℂ h1 {ζ : ℂ | |ζ.im| ≤ |y 0|} :=
        hH.comp hcons1_diff.differentiableOn fun ζ hζ i ↦
          Fin.cases (lt_of_le_of_lt hζ (hy 0)) (fun j ↦ by simpa [wv] using hy j.succ) i
      have hh1_per : ∀ ζ : ℂ, |ζ.im| ≤ |y 0| → h1 (ζ + (2 * Real.pi : ℝ)) = h1 ζ := by
        intro ζ hζ
        have heq : Fin.cons (ζ + ((2 * Real.pi : ℝ) : ℂ)) wv =
            Fin.cons ζ wv + twoPiLatticeC (Fin.cons 1 0) := by
          funext i
          refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
        change H (Fin.cons (ζ + ((2 * Real.pi : ℝ) : ℂ)) wv) = H (Fin.cons ζ wv)
        rw [heq]
        exact hHper _ (fun i ↦
          Fin.cases (lt_of_le_of_lt hζ (hy 0)) (fun j ↦ by simpa [wv] using hy j.succ) i)
          (Fin.cons 1 0)
      have hshift1 := TauCeti.integral_eq_integral_add_mul_I_of_differentiableOn_strip
        (T := 2 * Real.pi) hh1_per hh1_diff
      have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have hL : ∫ t in Set.Ioc (0 : ℝ) 1, f_mid (t, v) =
          (2 * Real.pi)⁻¹ • ∫ x in (0 : ℝ)..(2 * Real.pi), h1 (x : ℂ) := by
        rw [← intervalIntegral.integral_of_le zero_le_one]
        have := intervalIntegral.integral_comp_mul_left (f := fun x : ℝ ↦ h1 (x : ℂ))
          (a := 0) (b := 1) h2pi_ne
        simpa [f_mid, h1, wv] using this
      have hR : ∫ t in Set.Ioc (0 : ℝ) 1, f_end (t, v) =
          (2 * Real.pi)⁻¹ •
            ∫ x in (0 : ℝ)..(2 * Real.pi), h1 ((x : ℂ) + (y 0 : ℂ) * Complex.I) := by
        rw [← intervalIntegral.integral_of_le zero_le_one]
        have := intervalIntegral.integral_comp_mul_left
          (f := fun x : ℝ ↦ h1 ((x : ℂ) + (y 0 : ℂ) * Complex.I))
          (a := 0) (b := 1) h2pi_ne
        simpa [f_end, h1, wv] using this
      rw [hL, hR, hshift1]
    calc
      ∫ p in Set.Ioc (0 : ℝ) 1 ×ˢ unitCubeN (Fin n), f₀ (e.symm p)
          = ∫ p in Set.Ioc (0 : ℝ) 1 ×ˢ unitCubeN (Fin n), f_end p := hstep1.trans hstep2
      _ = ∫ p in Set.Ioc (0 : ℝ) 1 ×ˢ unitCubeN (Fin n), f₁ (e.symm p) := by
        refine MeasureTheory.setIntegral_congr_fun
          (measurableSet_Ioc.prod (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc)) fun p _ ↦
          (h1_eq p).symm

/-- **Exponential strip decay of Fourier coefficients**: if `g` is holomorphic, $2\pi$-periodic,
and bounded by $M$ on `complexDom G r s`, then
$\|\widehat g_k(I)\| \le M e^{-s\|k\|_1}$ for all $I \in \mathrm{actionThick}\, G\, r$. -/
theorem norm_fourierCoeff_le [Fintype ι]
    {G : Set (EuclideanSpace ℝ ι)} {r s M : ℝ} (hs : 0 < s)
    {g : (ι → ℂ) × (ι → ℂ) → ℂ}
    (hg : DifferentiableOn ℂ g (complexDom G r s))
    (hgper : IsTwoPiPeriodicC g (complexDom G r s))
    (hM : ∀ z ∈ complexDom G r s, ‖g z‖ ≤ M)
    (k : ι → ℤ) {I : ι → ℂ} (hI : I ∈ actionThick G r) :
    ‖fourierCoeff g k I‖ ≤ M * Real.exp (-s * intL1NormN k) := by
  have hlt : ∀ s' : ℝ, 0 < s' → s' < s →
      ‖fourierCoeff g k I‖ ≤ M * Real.exp (-s' * intL1NormN k) := by
    intro s' hs' hs'_lt
    let e := Fintype.equivFin ι
    let mp := volume_measurePreserving_piCongrLeft (fun _ : ι ↦ ℝ) e.symm
    let eqv := MeasurableEquiv.piCongrLeft (fun _ : ι ↦ ℝ) e.symm
    let H : (Fin (Fintype.card ι) → ℂ) → ℂ := fun θ ↦
      fourierModeN (-k) (fun i ↦ θ (e i)) * g (fun i ↦ θ (e i), I)
    let y : Fin (Fintype.card ι) → ℝ := fun j ↦
      if 0 ≤ k (e.symm j) then -s' else s'
    have hy : ∀ j, |y j| < s := fun j ↦ by
      dsimp only [y]
      split_ifs <;> simp [abs_of_pos hs', hs'_lt]
    have hH_diff : DifferentiableOn ℂ H (angleStrip s) := by
      have hlin : Differentiable ℂ (fun θ : Fin (Fintype.card ι) → ℂ ↦ fun i : ι ↦ θ (e i)) :=
        differentiable_pi.mpr fun i ↦
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (Fintype.card ι) ↦ ℂ)
            (e i)).differentiable
      have h1 : DifferentiableOn ℂ (fun θ ↦ fourierModeN (-k) (fun i ↦ θ (e i))) (angleStrip s) :=
        ((differentiable_fourierMode (-k)).comp hlin).differentiableOn
      have h2 : DifferentiableOn ℂ (fun θ ↦ g (fun i ↦ θ (e i), I)) (angleStrip s) :=
        hg.comp (hlin.differentiableOn.prodMk (differentiableOn_const I))
          fun θ hθ ↦ ⟨fun i ↦ hθ (e i), hI⟩
      exact h1.mul h2
    have hH_per : ∀ θ ∈ angleStrip s, ∀ m : Fin (Fintype.card ι) → ℤ,
        H (θ + twoPiLatticeC m) = H θ := by
      intro θ hθ m
      have heq : (fun i : ι ↦ (θ + twoPiLatticeC m) (e i)) =
          (fun i : ι ↦ θ (e i)) + twoPiLatticeC (fun i ↦ m (e i)) := by
        funext i; simp
      change fourierModeN (-k) (fun i ↦ (θ + twoPiLatticeC m) (e i)) *
          g (fun i ↦ (θ + twoPiLatticeC m) (e i), I) =
        fourierModeN (-k) (fun i ↦ θ (e i)) * g (fun i ↦ θ (e i), I)
      rw [heq, fourierMode_add_twoPiLatticeC,
        hgper (fun i ↦ θ (e i), I) ⟨fun i ↦ hθ (e i), hI⟩ (fun i ↦ m (e i))]
    have heqv_eval : ∀ (u : Fin (Fintype.card ι) → ℝ) (i : ι),
        (MeasurableEquiv.piCongrLeft (fun _ : ι ↦ ℝ) e.symm) u i = u (e i) := fun u i ↦ by
      have h1 : (MeasurableEquiv.piCongrLeft (fun _ : ι ↦ ℝ) e.symm) u (e.symm (e i)) =
          u (e i) := Equiv.piCongrLeft_apply_apply (fun _ : ι ↦ ℝ) e.symm u (e i)
      simpa using h1
    have hpre : eqv ⁻¹' unitCubeN ι = unitCubeN (Fin (Fintype.card ι)) := by
      ext u
      simp only [Set.mem_preimage, unitCubeN, Set.mem_pi, Set.mem_univ, forall_const, eqv,
        heqv_eval]
      constructor
      · intro h j; simpa using h (e.symm j)
      · intro h i; exact h (e i)
    have hcoeff_eq : fourierCoeff g k I =
        ∫ u in unitCubeN (Fin (Fintype.card ι)), H (fun j ↦ ((2 * Real.pi * u j : ℝ) : ℂ)) := by
      rw [fourierCoeff, ← mp.setIntegral_preimage_emb eqv.measurableEmbedding, hpre]
      refine MeasureTheory.setIntegral_congr_fun
        (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) fun u _ ↦ ?_
      simp [H, heqv_eval]
    rw [hcoeff_eq, integral_unitCube_fin_shift (Fintype.card ι) H hs hH_diff hH_per y hy]
    have hbd : ∀ u ∈ unitCubeN (Fin (Fintype.card ι)),
        ‖H (fun j ↦ ((2 * Real.pi * u j : ℝ) : ℂ) + (y j : ℂ) * Complex.I)‖ ≤
          M * Real.exp (-s' * intL1NormN k) := by
      intro u _
      let θ : ι → ℂ := fun i ↦ ((2 * Real.pi * u (e i) : ℝ) : ℂ) + (y (e i) : ℂ) * Complex.I
      have hθ_strip : θ ∈ angleStrip s := fun i ↦ by simpa [θ] using hy (e i)
      have hnorm_mode : ‖fourierModeN (-k) θ‖ = Real.exp (-s' * intL1NormN k) := by
        rw [norm_fourierMode_eq]
        congr 1
        simp only [Pi.neg_apply, Int.cast_neg, neg_mul, neg_neg, intL1NormN_def, Finset.mul_sum,
          ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have him : (θ i).im = y (e i) := by simp [θ]
        rw [him]
        dsimp only [y]
        rw [e.symm_apply_apply]
        split_ifs with hki
        · have hki' : (0 : ℝ) ≤ (k i : ℝ) := by exact_mod_cast hki
          rw [abs_of_nonneg hki']; ring
        · have hki' : (k i : ℝ) < 0 := by exact_mod_cast not_le.mp hki
          rw [abs_of_neg hki']; ring
      have hg_bd : ‖g (θ, I)‖ ≤ M := hM (θ, I) ⟨hθ_strip, hI⟩
      change ‖fourierModeN (-k) θ * g (θ, I)‖ ≤ M * Real.exp (-s' * intL1NormN k)
      rw [norm_mul, hnorm_mode, mul_comm]
      exact mul_le_mul_of_nonneg_right hg_bd (Real.exp_pos _).le
    calc
      ‖∫ u in unitCubeN (Fin (Fintype.card ι)),
          H (fun j ↦ ((2 * Real.pi * u j : ℝ) : ℂ) + (y j : ℂ) * Complex.I)‖
          ≤ M * Real.exp (-s' * intL1NormN k) *
              volume.real (unitCubeN (Fin (Fintype.card ι))) :=
        MeasureTheory.norm_setIntegral_le_of_norm_le_const
          (by rw [volume_unitCubeN]; exact ENNReal.one_lt_top) hbd
      _ = M * Real.exp (-s' * intL1NormN k) := by simp [Measure.real, volume_unitCubeN]
  have htend : Filter.Tendsto (fun s' : ℝ ↦ M * Real.exp (-s' * intL1NormN k))
      (𝓝[<] s) (𝓝 (M * Real.exp (-s * intL1NormN k))) :=
    ((continuous_const.mul ((continuous_neg.mul continuous_const).rexp)).tendsto s).mono_left
      nhdsWithin_le_nhds
  have hev : ∀ᶠ s' in 𝓝[<] s, ‖fourierCoeff g k I‖ ≤ M * Real.exp (-s' * intL1NormN k) := by
    filter_upwards [Ioo_mem_nhdsLT hs] with s' hs'
    exact hlt s' hs'.1 hs'.2
  exact ge_of_tendsto htend hev

/-- **Fourier inversion on the complex strip**: for $g$ holomorphic, $2\pi$-periodic, and bounded
on `complexDom G r s`, the Fourier series converges to $g(\theta, I)$ everywhere on
`complexDom G r s`. -/
theorem hasSum_fourierSeries [Fintype ι]
    {G : Set (EuclideanSpace ℝ ι)} {r s M : ℝ} (hs : 0 < s)
    {g : (ι → ℂ) × (ι → ℂ) → ℂ}
    (hg : DifferentiableOn ℂ g (complexDom G r s))
    (hgper : IsTwoPiPeriodicC g (complexDom G r s))
    (hM : ∀ z ∈ complexDom G r s, ‖g z‖ ≤ M)
    {z : (ι → ℂ) × (ι → ℂ)} (hz : z ∈ complexDom G r s) :
    HasSum (fun k : ι → ℤ ↦ fourierCoeff g k z.2 * fourierModeN k z.1) (g z) := by
  have hM0 : 0 ≤ M := (norm_nonneg (g z)).trans (hM z hz)
  have hI : z.2 ∈ actionThick G r := hz.2
  have hreal : ∀ x : ι → ℝ,
      HasSum (fun k : ι → ℤ ↦ fourierCoeff g k z.2 * fourierModeN k (fun i ↦ (x i : ℂ)))
        (g (fun i ↦ (x i : ℂ), z.2)) := by
    intro x
    let G_lift : (ι → ℝ) → ℂ := fun u ↦ g (fun i ↦ ((2 * Real.pi * u i : ℝ) : ℂ), z.2)
    have hG_cont : Continuous G_lift := by
      have hmap : Continuous (fun u : ι → ℝ ↦ ((fun i : ι ↦ ((2 * Real.pi * u i : ℝ) : ℂ)), z.2)) :=
        (continuous_pi fun i ↦ Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_apply i))).prodMk continuous_const
      exact hg.continuousOn.comp_continuous hmap fun u ↦ ⟨fun i ↦ by simpa using hs, hI⟩
    have hG_per : ∀ m : ι → ℤ, Function.Periodic G_lift (fun i ↦ (m i : ℝ)) := by
      intro m u
      have heq : (fun i : ι ↦ ((2 * Real.pi * (u + fun j ↦ (m j : ℝ)) i : ℝ) : ℂ)) =
          (fun i : ι ↦ ((2 * Real.pi * u i : ℝ) : ℂ)) + twoPiLatticeC m := by
        funext i
        simp only [Pi.add_apply, twoPiLatticeC_apply]
        push_cast
        ring
      change g (fun i ↦ ((2 * Real.pi * (u + fun j ↦ (m j : ℝ)) i : ℝ) : ℂ), z.2) =
        g (fun i ↦ ((2 * Real.pi * u i : ℝ) : ℂ), z.2)
      rw [heq]
      exact hgper (fun i ↦ ((2 * Real.pi * u i : ℝ) : ℂ), z.2)
        ⟨fun i ↦ by simpa using hs, hI⟩ m
    obtain ⟨gT, hgT_cont, hgT_eq⟩ :=
      TauCeti.UnitAddTorus.exists_continuous_comp_coe_eq hG_cont hG_per
    let gTC : C(UnitAddTorus ι, ℂ) := ⟨gT, hgT_cont⟩
    have hcoeff_eq : ∀ k : ι → ℤ, UnitAddTorus.mFourierCoeff gTC k = fourierCoeff g k z.2 := by
      intro k
      rw [UnitAddTorus.mFourierCoeff_eq_integral gTC k 0]
      have hset : {u : ι → ℝ | ∀ i, u i ∈ Set.Ioc ((0 : ι → ℝ) i) ((0 : ι → ℝ) i + 1)} =
          unitCubeN ι := by
        ext u; simp [unitCubeN]
      rw [hset, fourierCoeff]
      refine MeasureTheory.setIntegral_congr_fun
        (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) fun u _ ↦ ?_
      rw [smul_eq_mul, ← fourierMode_eq_mFourier (-k) u]
      exact congrArg (fourierModeN (-k) _ * ·) (hgT_eq u)
    have hsum_coeff : Summable (UnitAddTorus.mFourierCoeff gTC) := by
      refine Summable.of_norm_bounded ((summable_exp_neg_intL1Norm hs).mul_left M) fun k ↦ ?_
      rw [hcoeff_eq k]
      exact norm_fourierCoeff_le hs hg hgper hM k hI
    have hhas := UnitAddTorus.hasSum_mFourier_series_apply_of_summable hsum_coeff
      (fun i ↦ ((x i / (2 * Real.pi) : ℝ) : UnitAddCircle))
    have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hx_eq : (fun i : ι ↦ ((2 * Real.pi * (x i / (2 * Real.pi)) : ℝ) : ℂ)) =
        fun i ↦ (x i : ℂ) := by
      funext i; rw [mul_div_cancel₀ _ h2pi_ne]
    have hval_eq : gTC (fun i ↦ ((x i / (2 * Real.pi) : ℝ) : UnitAddCircle)) =
        g (fun i ↦ (x i : ℂ), z.2) := by
      change gT (fun i ↦ ((x i / (2 * Real.pi) : ℝ) : UnitAddCircle)) = _
      rw [hgT_eq]
      simp only [G_lift, hx_eq]
    rw [hval_eq] at hhas
    refine hhas.congr_fun fun k ↦ ?_
    rw [smul_eq_mul, hcoeff_eq k, ← fourierMode_eq_mFourier k, hx_eq]
  -- Pick `0 < s' < s` with `z.1 ∈ angleStrip s'`
  by_cases hne : Nonempty ι
  · obtain ⟨i₀⟩ := hne
    let m0 : ℝ := Finset.univ.sup' ⟨i₀, Finset.mem_univ i₀⟩ fun i ↦ |(z.1 i).im|
    have hm0_lt : m0 < s := (Finset.sup'_lt_iff _).mpr fun i _ ↦ hz.1 i
    have hm0_nonneg : 0 ≤ m0 :=
      (abs_nonneg _).trans (Finset.le_sup' (fun i ↦ |(z.1 i).im|) (Finset.mem_univ i₀))
    let s' : ℝ := (m0 + s) / 2
    have hs'_def : s' = (m0 + s) / 2 := rfl
    have hs'_pos : 0 < s' := by linarith
    have hs'_lt : s' < s := by linarith
    have hz1_s' : z.1 ∈ angleStrip s' := fun i ↦ by
      have hi : |(z.1 i).im| ≤ m0 := Finset.le_sup' (fun j ↦ |(z.1 j).im|) (Finset.mem_univ i)
      linarith
    have hgap : 0 < s - s' := sub_pos.mpr hs'_lt
    let u : (ι → ℤ) → ℝ := fun k ↦ M * Real.exp (-(s - s') * intL1NormN k)
    have hu : Summable u := (summable_exp_neg_intL1Norm hgap).mul_left M
    have hbound : ∀ k : ι → ℤ, ∀ θ ∈ angleStrip s',
        ‖fourierCoeff g k z.2 * fourierModeN k θ‖ ≤ u k := by
      intro k θ hθ
      rw [norm_mul]
      calc
        ‖fourierCoeff g k z.2‖ * ‖fourierModeN k θ‖
            ≤ (M * Real.exp (-s * intL1NormN k)) * Real.exp (s' * intL1NormN k) :=
          mul_le_mul (norm_fourierCoeff_le hs hg hgper hM k hI)
            (norm_fourierMode_le_of_mem_angleStrip k hθ) (norm_nonneg _)
            (mul_nonneg hM0 (Real.exp_pos _).le)
        _ = M * Real.exp (-(s - s') * intL1NormN k) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2; ring
    have htunif : TendstoUniformlyOn
        (fun (S : Finset (ι → ℤ)) (θ : ι → ℂ) ↦
          ∑ k ∈ S, fourierCoeff g k z.2 * fourierModeN k θ)
        (fun θ : ι → ℂ ↦ ∑' k : ι → ℤ, fourierCoeff g k z.2 * fourierModeN k θ)
        Filter.atTop (angleStrip s') :=
      tendstoUniformlyOn_tsum hu hbound
    let F_sum : (ι → ℂ) → ℂ := fun θ ↦ ∑' k : ι → ℤ, fourierCoeff g k z.2 * fourierModeN k θ
    let F_g : (ι → ℂ) → ℂ := fun θ ↦ g (θ, z.2)
    have hF_sum_diff : DifferentiableOn ℂ F_sum (angleStrip s') :=
      htunif.differentiableOn
        (Filter.Eventually.of_forall fun S ↦
          DifferentiableOn.fun_sum fun k _ ↦
            (differentiableOn_const _).mul (differentiable_fourierMode k).differentiableOn)
        (isOpen_angleStrip s')
    have hF_g_diff : DifferentiableOn ℂ F_g (angleStrip s') :=
      hg.comp (differentiableOn_id.prodMk (differentiableOn_const z.2))
        fun θ hθ ↦ ⟨angleStrip_mono hs'_lt.le hθ, hI⟩
    have hF_sum_an : AnalyticOnNhd ℂ F_sum (angleStrip s') := fun θ hθ ↦
      hF_sum_diff.analyticAt_of_finiteDimensional ((isOpen_angleStrip s').mem_nhds hθ)
    have hF_g_an : AnalyticOnNhd ℂ F_g (angleStrip s') := fun θ hθ ↦
      hF_g_diff.analyticAt_of_finiteDimensional ((isOpen_angleStrip s').mem_nhds hθ)
    have h0_mem : (fun i : ι ↦ (((0 : ι → ℝ) i : ℝ) : ℂ)) ∈ angleStrip s' :=
      fun i ↦ by simpa using hs'_pos
    have hev0 : F_sum =ᶠ[𝓝 (fun i : ι ↦ (((0 : ι → ℝ) i : ℝ) : ℂ))] F_g := by
      refine (hF_sum_an _ h0_mem).eventuallyEq_of_eventually_real
        (hF_g_an _ h0_mem) (Filter.Eventually.of_forall fun x ↦ ?_)
      exact (hreal x).tsum_eq
    have heq_on : Set.EqOn F_sum F_g (angleStrip s') :=
      hF_sum_an.eqOn_of_preconnected_of_eventuallyEq hF_g_an
        (convex_angleStrip s').isPreconnected h0_mem hev0
    have hsumm : Summable (fun k : ι → ℤ ↦ fourierCoeff g k z.2 * fourierModeN k z.1) :=
      Summable.of_norm_bounded hu fun k ↦ hbound k z.1 hz1_s'
    change HasSum (fun k : ι → ℤ ↦ fourierCoeff g k z.2 * fourierModeN k z.1) (F_g z.1)
    rw [← heq_on hz1_s']
    exact hsumm.hasSum
  · have hz1_eq : z.1 = fun i ↦ (((0 : ι → ℝ) i : ℝ) : ℂ) := funext fun i ↦ (hne ⟨i⟩).elim
    have hz_eq : z = (fun i ↦ (((0 : ι → ℝ) i : ℝ) : ℂ), z.2) := Prod.ext hz1_eq rfl
    rw [hz1_eq, hz_eq]
    exact hreal 0

end FourierAnalysis

/-! ### Part 4: Homological decomposition and resonant invariance -/

section HomologicalEquation

variable {ι : Type*}

/-- Finite set of integer wavevectors $k \in \mathbb{Z}^\iota$ with $\|k\|_1 \le K$. -/
noncomputable def modeFinset [Fintype ι] (K : ℝ) : Finset (ι → ℤ) :=
  let N : ℕ := Nat.floor (max K 0)
  @Finset.filter (ι → ℤ) (fun k ↦ intL1NormN k ≤ K) (Classical.decPred _)
    (@Fintype.piFinset ι (Classical.decEq ι) _ (fun _ ↦ ℤ)
      fun _ : ι ↦ Finset.Icc (-(N : ℤ)) (N : ℤ))

lemma mem_modeFinset_iff [Fintype ι] {K : ℝ} {k : ι → ℤ} :
    k ∈ modeFinset K ↔ intL1NormN k ≤ K := by
  dsimp only [modeFinset]
  rw [Finset.mem_filter, @Fintype.mem_piFinset ι (Classical.decEq ι)]
  refine ⟨fun h ↦ h.2, fun hk ↦ ⟨fun i ↦ ?_, hk⟩⟩
  rw [Finset.mem_Icc]
  have hle_i : |(k i : ℝ)| ≤ intL1NormN k :=
    Finset.single_le_sum (f := fun j ↦ |(k j : ℝ)|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
  have hle_max : |(k i : ℝ)| ≤ max K 0 := (hle_i.trans hk).trans (le_max_left _ _)
  have hnat : (k i).natAbs ≤ Nat.floor (max K 0) := by
    rw [Nat.le_floor_iff (le_max_right _ _)]
    have hcast : ((k i).natAbs : ℝ) = |(k i : ℝ)| := by
      rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
    linarith
  have habs : |k i| ≤ (Nat.floor (max K 0) : ℤ) := by
    rw [Int.abs_eq_natAbs]; exact_mod_cast hnat
  exact abs_le.mp habs

/-- A function $Z(\theta, I)$ is $M^\perp$-invariant on $S$ if
$\langle \partial_\theta Z, v \rangle = 0$ for all $v \in M^\perp$. -/
def IsResonantInvar [Fintype ι] (M_sub : Submodule ℝ (EuclideanSpace ℝ ι))
    (Z : (ι → ℂ) × (ι → ℂ) → ℂ) (S : Set ((ι → ℂ) × (ι → ℂ))) : Prop :=
  ∀ z ∈ S, ∀ v ∈ M_subᗮ, ∑ j : ι, (v.ofLp j : ℂ) * partialTheta Z j z = 0

lemma isResonantInvar_zero [Fintype ι] (M_sub : Submodule ℝ (EuclideanSpace ℝ ι))
    (S : Set ((ι → ℂ) × (ι → ℂ))) :
    IsResonantInvar M_sub 0 S := by
  intro z _ v _
  simp [partialTheta_def]

lemma isResonantInvar_add [Fintype ι] {M_sub : Submodule ℝ (EuclideanSpace ℝ ι)}
    {Z₁ Z₂ : (ι → ℂ) × (ι → ℂ) → ℂ} {W : Set ((ι → ℂ) × (ι → ℂ))} (hW : IsOpen W)
    (hZ₁ : DifferentiableOn ℂ Z₁ W) (hZ₂ : DifferentiableOn ℂ Z₂ W)
    (h₁ : IsResonantInvar M_sub Z₁ W) (h₂ : IsResonantInvar M_sub Z₂ W) :
    IsResonantInvar M_sub (fun z ↦ Z₁ z + Z₂ z) W := by
  intro z hz v hv
  have hd₁ : DifferentiableAt ℂ Z₁ z := hZ₁.differentiableAt (hW.mem_nhds hz)
  have hd₂ : DifferentiableAt ℂ Z₂ z := hZ₂.differentiableAt (hW.mem_nhds hz)
  have hsum : ∀ j, partialTheta (fun w ↦ Z₁ w + Z₂ w) j z =
      partialTheta Z₁ j z + partialTheta Z₂ j z := fun j ↦ by
    simp only [partialTheta_def]
    rw [fderiv_fun_add hd₁ hd₂, add_apply]
  simp_rw [hsum, mul_add, Finset.sum_add_distrib]
  rw [h₁ z hz v hv, h₂ z hz v hv, add_zero]

lemma IsResonantInvar.mono [Fintype ι] {M_sub : Submodule ℝ (EuclideanSpace ℝ ι)}
    {Z : (ι → ℂ) × (ι → ℂ) → ℂ} {S₁ S₂ : Set ((ι → ℂ) × (ι → ℂ))}
    (h : IsResonantInvar M_sub Z S₂) (hsub : S₁ ⊆ S₂) :
    IsResonantInvar M_sub Z S₁ :=
  fun z hz v hv ↦ h z (hsub hz) v hv

/-- **Homological decomposition and solver**: splits a holomorphic, $2\pi$-periodic,
conjugation-symmetric perturbation $g$ into resonant, nonresonant, and high-frequency tail parts
$g = g_{\mathrm{res}} + g_{\mathrm{nr}} + g_{\mathrm{tail}}$ and solves the homological equation
$\{H_0, \chi\} = -g_{\mathrm{nr}}$ with explicit supremum bounds on every shrunk strip
`complexDom G r (s - δs)`. -/
theorem exists_homological_decomposition [Fintype ι]
    {G : Set (EuclideanSpace ℝ ι)} {r s M K α_nr : ℝ}
    (hs : 0 < s) (hM0 : 0 ≤ M) (hα : 0 < α_nr)
    {h_C : (ι → ℂ) → ℂ}
    (hhC : DifferentiableOn ℂ h_C (actionThick G r))
    (hhCstar : ∀ I ∈ actionThick G r, h_C (star I) = star (h_C I))
    {g : (ι → ℂ) × (ι → ℂ) → ℂ}
    (hg : DifferentiableOn ℂ g (complexDom G r s))
    (hgper : IsTwoPiPeriodicC g (complexDom G r s))
    (hgstar : IsRealSymmC g (complexDom G r s))
    (hM : ∀ z ∈ complexDom G r s, ‖g z‖ ≤ M)
    (M_sub : Submodule ℝ (EuclideanSpace ℝ ι))
    (hnonres : ∀ I ∈ actionThick G r, ∀ k : ι → ℤ,
      0 < intL1NormN k → intL1NormN k ≤ K → intVec k ∉ M_sub →
      α_nr ≤ ‖freqDot h_C k I‖) :
    ∃ g_res g_nr g_tail χ : (ι → ℂ) × (ι → ℂ) → ℂ,
      (∀ z, g z = g_res z + g_nr z + g_tail z) ∧
      DifferentiableOn ℂ g_res (complexDom G r s) ∧
      DifferentiableOn ℂ g_nr (complexDom G r s) ∧
      DifferentiableOn ℂ g_tail (complexDom G r s) ∧
      DifferentiableOn ℂ χ (complexDom G r s) ∧
      IsTwoPiPeriodicC g_res (complexDom G r s) ∧
      IsTwoPiPeriodicC g_nr (complexDom G r s) ∧
      IsTwoPiPeriodicC g_tail (complexDom G r s) ∧
      IsTwoPiPeriodicC χ (complexDom G r s) ∧
      IsRealSymmC g_res (complexDom G r s) ∧
      IsRealSymmC g_nr (complexDom G r s) ∧
      IsRealSymmC g_tail (complexDom G r s) ∧
      IsRealSymmC χ (complexDom G r s) ∧
      (∀ z ∈ complexDom G r s, complexPoisson (fun w ↦ h_C w.2) χ z = -g_nr z) ∧
      IsResonantInvar M_sub g_res (complexDom G r s) ∧
      (∀ δs : ℝ, 0 < δs → δs < s → ∀ z ∈ complexDom G r (s - δs),
        ‖g_res z‖ ≤ M * (1 + 2 / δs) ^ Fintype.card ι ∧
        ‖g_nr z‖ ≤ M * (1 + 2 / δs) ^ Fintype.card ι ∧
        ‖χ z‖ ≤ (M / α_nr) * (1 + 2 / δs) ^ Fintype.card ι ∧
        ‖g_tail z‖ ≤ M * Real.exp (-(δs / 2) * K) * (1 + 4 / δs) ^ Fintype.card ι) := by
  classical
  let S_cut : Finset (ι → ℤ) := modeFinset K
  let S_res : Finset (ι → ℤ) := S_cut.filter fun k ↦ intVec k ∈ M_sub
  let S_nr : Finset (ι → ℤ) := S_cut.filter fun k ↦ intVec k ∉ M_sub
  have hS_nr_pos : ∀ k ∈ S_nr, 0 < intL1NormN k ∧ intL1NormN k ≤ K ∧ intVec k ∉ M_sub := by
    intro k hk
    simp only [S_nr, Finset.mem_filter, S_cut, mem_modeFinset_iff] at hk
    refine ⟨?_, hk.1, hk.2⟩
    by_contra hle
    push Not at hle
    have hzero : intL1NormN k = 0 := le_antisymm hle (intL1Norm_nonneg k)
    have hk0 : k = 0 := by
      funext i
      have hi : |(k i : ℝ)| ≤ 0 := hzero ▸
        Finset.single_le_sum (f := fun j ↦ |(k j : ℝ)|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
      have hi0 : (k i : ℝ) = 0 := abs_nonpos_iff.mp hi
      exact_mod_cast hi0
    rw [hk0, intVec_zero] at hk
    exact hk.2 M_sub.zero_mem
  have hS_res_neg : ∀ k, -k ∈ S_res ↔ k ∈ S_res := fun k ↦ by
    simp only [S_res, Finset.mem_filter, S_cut, mem_modeFinset_iff, intL1NormN_neg]
    have hneg : intVec (-k) = -intVec k := by ext i; simp
    rw [hneg, M_sub.neg_mem_iff]
  have hS_nr_neg : ∀ k, -k ∈ S_nr ↔ k ∈ S_nr := fun k ↦ by
    simp only [S_nr, Finset.mem_filter, S_cut, mem_modeFinset_iff, intL1NormN_neg]
    have hneg : intVec (-k) = -intVec k := by ext i; simp
    rw [hneg, M_sub.neg_mem_iff]
  let g_res : (ι → ℂ) × (ι → ℂ) → ℂ := fun z ↦
    ∑ k ∈ S_res, fourierCoeff g k z.2 * fourierModeN k z.1
  let g_nr : (ι → ℂ) × (ι → ℂ) → ℂ := fun z ↦
    ∑ k ∈ S_nr, fourierCoeff g k z.2 * fourierModeN k z.1
  let g_tail : (ι → ℂ) × (ι → ℂ) → ℂ := fun z ↦ g z - g_res z - g_nr z
  let chiCoeff : (ι → ℤ) → (ι → ℂ) → ℂ := fun k I ↦
    fourierCoeff g k I / (Complex.I * freqDot h_C k I)
  let χ : (ι → ℂ) × (ι → ℂ) → ℂ := fun z ↦
    ∑ k ∈ S_nr, chiCoeff k z.2 * fourierModeN k z.1
  have hres_diff : DifferentiableOn ℂ g_res (complexDom G r s) :=
    DifferentiableOn.fun_sum fun k _ ↦
      ((differentiableOn_fourierCoeff hs hg k).comp differentiableOn_snd
        (fun (z : (ι → ℂ) × (ι → ℂ)) (hz : z ∈ complexDom G r s) ↦ hz.2)).mul
        ((differentiable_fourierMode k).comp differentiable_fst).differentiableOn
  have hnr_diff : DifferentiableOn ℂ g_nr (complexDom G r s) :=
    DifferentiableOn.fun_sum fun k _ ↦
      ((differentiableOn_fourierCoeff hs hg k).comp differentiableOn_snd
        (fun (z : (ι → ℂ) × (ι → ℂ)) (hz : z ∈ complexDom G r s) ↦ hz.2)).mul
        ((differentiable_fourierMode k).comp differentiable_fst).differentiableOn
  have htail_diff : DifferentiableOn ℂ g_tail (complexDom G r s) :=
    (hg.sub hres_diff).sub hnr_diff
  have hchiCoeff_diff : ∀ k ∈ S_nr, DifferentiableOn ℂ (chiCoeff k) (actionThick G r) := by
    intro k hk
    obtain ⟨hk_pos, hk_le, hk_not⟩ := hS_nr_pos k hk
    have hden_diff : DifferentiableOn ℂ (fun I ↦ Complex.I * freqDot h_C k I) (actionThick G r) :=
      (differentiableOn_const Complex.I).mul
        (differentiableOn_freqDot (isOpen_actionThick G r) hhC k)
    have hinv_diff :
        DifferentiableOn ℂ (fun I ↦ (Complex.I * freqDot h_C k I)⁻¹) (actionThick G r) := by
      intro I hI
      have hnorm : α_nr ≤ ‖freqDot h_C k I‖ := hnonres I hI k hk_pos hk_le hk_not
      have hne : freqDot h_C k I ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnorm; linarith
      exact ((differentiableAt_inv (mul_ne_zero Complex.I_ne_zero hne)).comp I
        (hden_diff.differentiableAt
          ((isOpen_actionThick G r).mem_nhds hI))).differentiableWithinAt
    have hEq : chiCoeff k = fun I ↦ fourierCoeff g k I * (Complex.I * freqDot h_C k I)⁻¹ := by
      funext I; simp [chiCoeff, div_eq_mul_inv]
    rw [hEq]
    exact (differentiableOn_fourierCoeff hs hg k).mul hinv_diff
  have hchi_diff : DifferentiableOn ℂ χ (complexDom G r s) :=
    DifferentiableOn.fun_sum fun k hk ↦
      ((hchiCoeff_diff k hk).comp differentiableOn_snd
        (fun (z : (ι → ℂ) × (ι → ℂ)) (hz : z ∈ complexDom G r s) ↦ hz.2)).mul
        ((differentiable_fourierMode k).comp differentiable_fst).differentiableOn
  have hres_per : IsTwoPiPeriodicC g_res (complexDom G r s) := fun z _ m ↦ by
    simp only [g_res]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [fourierMode_add_twoPiLatticeC]
  have hnr_per : IsTwoPiPeriodicC g_nr (complexDom G r s) := fun z _ m ↦ by
    simp only [g_nr]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [fourierMode_add_twoPiLatticeC]
  have htail_per : IsTwoPiPeriodicC g_tail (complexDom G r s) := fun z hz m ↦ by
    simp only [g_tail, hgper z hz m, hres_per z hz m, hnr_per z hz m]
  have hchi_per : IsTwoPiPeriodicC χ (complexDom G r s) := fun z _ m ↦ by
    simp only [χ]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [fourierMode_add_twoPiLatticeC]
  have hres_star : IsRealSymmC g_res (complexDom G r s) := by
    intro z hz
    simp only [g_res, Prod.fst_star, Prod.snd_star, star_sum]
    refine Finset.sum_equiv (Equiv.neg (ι → ℤ)) (fun k ↦ (hS_res_neg k).symm) fun k _ ↦ ?_
    simp only [Equiv.neg_apply, fourierCoeff_star hs hgstar k hz.2, fourierMode_star, star_mul]
    rw [mul_comm]
  have hnr_star : IsRealSymmC g_nr (complexDom G r s) := by
    intro z hz
    simp only [g_nr, Prod.fst_star, Prod.snd_star, star_sum]
    refine Finset.sum_equiv (Equiv.neg (ι → ℤ)) (fun k ↦ (hS_nr_neg k).symm) fun k _ ↦ ?_
    simp only [Equiv.neg_apply, fourierCoeff_star hs hgstar k hz.2, fourierMode_star, star_mul]
    rw [mul_comm]
  have htail_star : IsRealSymmC g_tail (complexDom G r s) := fun z hz ↦ by
    simp only [g_tail, star_sub, hgstar z hz, hres_star z hz, hnr_star z hz]
  have hchi_star : IsRealSymmC χ (complexDom G r s) := by
    intro z hz
    simp only [χ, Prod.fst_star, Prod.snd_star, star_sum]
    refine Finset.sum_equiv (Equiv.neg (ι → ℤ)) (fun k ↦ (hS_nr_neg k).symm) fun k _ ↦ ?_
    simp only [Equiv.neg_apply, chiCoeff, fourierCoeff_star hs hgstar k hz.2, fourierMode_star,
      freqDot_star (isOpen_actionThick G r) (fun _ ↦ star_mem_actionThick_iff) hhC hhCstar k hz.2,
      freqDot_neg, star_mul, star_div₀]
    rw [mul_comm]
    congr 1
    simp only [RCLike.star_def, Complex.conj_I, map_neg, neg_mul, mul_neg, neg_neg]
    rw [mul_comm]
  refine ⟨g_res, g_nr, g_tail, χ, fun z ↦ by simp [g_tail],
    hres_diff, hnr_diff, htail_diff, hchi_diff,
    hres_per, hnr_per, htail_per, hchi_per,
    hres_star, hnr_star, htail_star, hchi_star, ?_, ?_, ?_⟩
  · -- Homological equation `{H₀, χ} = -g_nr`
    intro z hz
    have hh_at : DifferentiableAt ℂ h_C z.2 :=
      hhC.differentiableAt ((isOpen_actionThick G r).mem_nhds hz.2)
    have hterm_diff : ∀ k ∈ S_nr,
        DifferentiableAt ℂ (fun w : (ι → ℂ) × (ι → ℂ) ↦ chiCoeff k w.2 * fourierModeN k w.1) z :=
      fun k hk ↦
        (((hchiCoeff_diff k hk).differentiableAt
          ((isOpen_actionThick G r).mem_nhds hz.2)).comp z differentiableAt_snd).mul
          ((differentiable_fourierMode k z.1).comp z differentiableAt_fst)
    have hpt_sum : ∀ j : ι, partialTheta χ j z =
        ∑ k ∈ S_nr, partialTheta (fun w ↦ chiCoeff k w.2 * fourierModeN k w.1) j z := by
      intro j
      simp only [partialTheta_def, χ]
      rw [fderiv_fun_sum hterm_diff, sum_apply]
    simp only [complexPoisson_def, partialTheta_actionOnly hh_at, zero_mul, zero_sub,
      partialI_actionOnly hh_at]
    simp_rw [hpt_sum, Finset.mul_sum, Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    simp only [g_nr, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨hk_pos, hk_le, hk_not⟩ := hS_nr_pos k hk
    have hc_at : DifferentiableAt ℂ (chiCoeff k) z.2 :=
      (hchiCoeff_diff k hk).differentiableAt ((isOpen_actionThick G r).mem_nhds hz.2)
    have hnorm : α_nr ≤ ‖freqDot h_C k z.2‖ := hnonres z.2 hz.2 k hk_pos hk_le hk_not
    have hfreq_ne : freqDot h_C k z.2 ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnorm; linarith
    have hsum_j : (∑ j : ι,
        -(fderiv ℂ h_C z.2 (stdBasisC j) *
          partialTheta (fun w ↦ chiCoeff k w.2 * fourierModeN k w.1) j z)) =
        complexPoisson (fun w ↦ h_C w.2) (fun w ↦ chiCoeff k w.2 * fourierModeN k w.1) z := by
      simp only [complexPoisson_def, partialTheta_actionOnly hh_at, zero_mul, zero_sub,
        partialI_actionOnly hh_at]
    rw [hsum_j, complexPoisson_actionOnly_fourierMode hh_at hc_at k]
    simp only [chiCoeff, neg_mul]
    congr 1
    field_simp [Complex.I_ne_zero, hfreq_ne]
  · -- `M_subᗮ`-invariance of `g_res`
    intro z hz v hv
    have hterm_diff : ∀ k ∈ S_res,
        DifferentiableAt ℂ (fun w : (ι → ℂ) × (ι → ℂ) ↦
          fourierCoeff g k w.2 * fourierModeN k w.1) z := fun k _ ↦
      (((differentiableOn_fourierCoeff hs hg k).differentiableAt
        ((isOpen_actionThick G r).mem_nhds hz.2)).comp z differentiableAt_snd).mul
        ((differentiable_fourierMode k z.1).comp z differentiableAt_fst)
    have hpt_sum : ∀ j : ι, partialTheta g_res j z =
        ∑ k ∈ S_res, partialTheta (fun w ↦ fourierCoeff g k w.2 * fourierModeN k w.1) j z := by
      intro j
      simp only [partialTheta_def, g_res]
      rw [fderiv_fun_sum hterm_diff, sum_apply]
    simp_rw [hpt_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hc_at : DifferentiableAt ℂ (fourierCoeff g k) z.2 :=
      (differentiableOn_fourierCoeff hs hg k).differentiableAt
        ((isOpen_actionThick G r).mem_nhds hz.2)
    have hk_mem : intVec k ∈ M_sub := (Finset.mem_filter.mp hk).2
    have hdot_R : ∑ j : ι, v.ofLp j * (k j : ℝ) = 0 := by
      have h0 : ⟪intVec k, v⟫_ℝ = 0 := Submodule.inner_right_of_mem_orthogonal hk_mem hv
      simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, intVec_apply] using h0
    have hdot_C : ∑ j : ι, (v.ofLp j : ℂ) * (k j : ℂ) = 0 := by
      have : (∑ j : ι, (v.ofLp j : ℂ) * (k j : ℂ)) =
          ((∑ j : ι, v.ofLp j * (k j : ℝ) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [this, hdot_R, Complex.ofReal_zero]
    calc
      ∑ j : ι, (v.ofLp j : ℂ) *
          partialTheta (fun w ↦ fourierCoeff g k w.2 * fourierModeN k w.1) j z
          = ∑ j : ι, (v.ofLp j : ℂ) *
              (Complex.I * (k j : ℂ) * fourierCoeff g k z.2 * fourierModeN k z.1) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [partialTheta_fourierMode_mul hc_at k j]
      _ = (Complex.I * fourierCoeff g k z.2 * fourierModeN k z.1) *
            ∑ j : ι, (v.ofLp j : ℂ) * (k j : ℂ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = 0 := by rw [hdot_C, mul_zero]
  · -- Explicit supremum bounds on `complexDom G r (s - δs)`
    intro δs hδs hδs_lt z hz
    have hsub_dom : complexDom G r (s - δs) ⊆ complexDom G r s :=
      complexDom_mono subset_rfl le_rfl (by linarith)
    have hz_dom : z ∈ complexDom G r s := hsub_dom hz
    have hterm_bd : ∀ k : ι → ℤ,
        ‖fourierCoeff g k z.2 * fourierModeN k z.1‖ ≤ M * Real.exp (-δs * intL1NormN k) := by
      intro k
      rw [norm_mul]
      calc
        ‖fourierCoeff g k z.2‖ * ‖fourierModeN k z.1‖
            ≤ (M * Real.exp (-s * intL1NormN k)) * Real.exp ((s - δs) * intL1NormN k) :=
          mul_le_mul (norm_fourierCoeff_le hs hg hgper hM k hz.2)
            (norm_fourierMode_le_of_mem_angleStrip k hz.1) (norm_nonneg _)
            (mul_nonneg hM0 (Real.exp_pos _).le)
        _ = M * Real.exp (-δs * intL1NormN k) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2; ring
    have hsum_bd : ∀ S : Finset (ι → ℤ),
        ∑ k ∈ S, M * Real.exp (-δs * intL1NormN k) ≤ M * (1 + 2 / δs) ^ Fintype.card ι := by
      intro S
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_finset_exp_neg_intL1Norm_le hδs S) hM0
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (norm_sum_le S_res _).trans
        ((Finset.sum_le_sum fun k _ ↦ hterm_bd k).trans (hsum_bd S_res))
    · exact (norm_sum_le S_nr _).trans
        ((Finset.sum_le_sum fun k _ ↦ hterm_bd k).trans (hsum_bd S_nr))
    · calc
        ‖χ z‖ ≤ ∑ k ∈ S_nr, ‖chiCoeff k z.2 * fourierModeN k z.1‖ := norm_sum_le S_nr _
        _ ≤ ∑ k ∈ S_nr, (M / α_nr) * Real.exp (-δs * intL1NormN k) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          obtain ⟨hk_pos, hk_le, hk_not⟩ := hS_nr_pos k hk
          have hfr : α_nr ≤ ‖freqDot h_C k z.2‖ := hnonres z.2 hz.2 k hk_pos hk_le hk_not
          have hden : α_nr ≤ ‖Complex.I * freqDot h_C k z.2‖ := by
            simpa [norm_mul, Complex.norm_I] using hfr
          have hrew : ‖chiCoeff k z.2 * fourierModeN k z.1‖ =
              ‖fourierCoeff g k z.2 * fourierModeN k z.1‖ / ‖Complex.I * freqDot h_C k z.2‖ := by
            simp only [chiCoeff, div_mul_eq_mul_div, norm_div]
          rw [hrew]
          calc
            ‖fourierCoeff g k z.2 * fourierModeN k z.1‖ / ‖Complex.I * freqDot h_C k z.2‖
                ≤ (M * Real.exp (-δs * intL1NormN k)) / α_nr :=
              div_le_div₀ (mul_nonneg hM0 (Real.exp_pos _).le) (hterm_bd k) hα hden
            _ = (M / α_nr) * Real.exp (-δs * intL1NormN k) := by ring
        _ = (M / α_nr) * ∑ k ∈ S_nr, Real.exp (-δs * intL1NormN k) := by rw [Finset.mul_sum]
        _ ≤ (M / α_nr) * (1 + 2 / δs) ^ Fintype.card ι :=
          mul_le_mul_of_nonneg_left (sum_finset_exp_neg_intL1Norm_le hδs S_nr)
            (div_nonneg hM0 hα.le)
    · -- Tail bound via `hasSum_fourierSeries`
      have hhas := hasSum_fourierSeries hs hg hgper hM hz_dom
      have hcut_eq : g_res z + g_nr z =
          ∑ k ∈ S_cut, fourierCoeff g k z.2 * fourierModeN k z.1 := by
        simp only [g_res, g_nr, S_res, S_nr]
        exact Finset.sum_filter_add_sum_filter_not S_cut (fun k ↦ intVec k ∈ M_sub) _
      have htail_has : HasSum
          (fun k : ι → ℤ ↦ if K < intL1NormN k
            then fourierCoeff g k z.2 * fourierModeN k z.1 else 0)
          (g_tail z) := by
        have hfin : HasSum (fun k : ι → ℤ ↦ if k ∈ S_cut
            then fourierCoeff g k z.2 * fourierModeN k z.1 else 0) (g_res z + g_nr z) := by
          have h1 : HasSum (fun k : ι → ℤ ↦ if k ∈ S_cut
              then fourierCoeff g k z.2 * fourierModeN k z.1 else 0)
              (∑ k ∈ S_cut, if k ∈ S_cut
                then fourierCoeff g k z.2 * fourierModeN k z.1 else 0) :=
            hasSum_sum_of_ne_finset_zero (fun k hk ↦ by simp [hk])
          have hsum_eq : ∑ k ∈ S_cut, (if k ∈ S_cut
              then fourierCoeff g k z.2 * fourierModeN k z.1 else 0) = g_res z + g_nr z := by
            rw [hcut_eq]
            exact Finset.sum_congr rfl fun k hk ↦ by simp [hk]
          rwa [hsum_eq] at h1
        have hsub_has := hhas.sub hfin
        have heq_fn : (fun k : ι → ℤ ↦ fourierCoeff g k z.2 * fourierModeN k z.1 -
            if k ∈ S_cut then fourierCoeff g k z.2 * fourierModeN k z.1 else 0) =
            (fun k : ι → ℤ ↦ if K < intL1NormN k
              then fourierCoeff g k z.2 * fourierModeN k z.1 else 0) := by
          funext k
          by_cases hk : intL1NormN k ≤ K
          · have hkS : k ∈ S_cut := mem_modeFinset_iff.mpr hk
            have hnot : ¬ (K < intL1NormN k) := not_lt.mpr hk
            simp [hkS, hnot]
          · have hkS : k ∉ S_cut := fun h ↦ hk (mem_modeFinset_iff.mp h)
            have hlt : K < intL1NormN k := lt_of_not_ge hk
            simp [hkS, hlt]
        rw [heq_fn] at hsub_has
        simpa [g_tail, sub_sub] using hsub_has
      have hmaj : ∀ k : ι → ℤ,
          ‖if K < intL1NormN k then fourierCoeff g k z.2 * fourierModeN k z.1 else 0‖ ≤
            M * (if K < intL1NormN k
              then Real.exp (-((δs / 2) + (δs / 2)) * intL1NormN k) else 0) := by
        intro k
        split_ifs with hk
        · have hδeq : (δs / 2) + (δs / 2) = δs := by ring
          rw [hδeq]
          exact hterm_bd k
        · simp
      have hsum_tail_R : Summable (fun k : ι → ℤ ↦
          if K < intL1NormN k then Real.exp (-((δs / 2) + (δs / 2)) * intL1NormN k) else 0) :=
        Summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity)
          (fun k ↦ by
            split_ifs
            · have : (δs / 2) + (δs / 2) = δs := by ring
              rw [this]
            · exact (Real.exp_pos _).le)
          (summable_exp_neg_intL1Norm hδs)
      have hsum_norm : Summable (fun k : ι → ℤ ↦
          ‖if K < intL1NormN k then fourierCoeff g k z.2 * fourierModeN k z.1 else 0‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hmaj (hsum_tail_R.mul_left M)
      have hnorm_le : ‖g_tail z‖ ≤
          ∑' k : ι → ℤ, M * (if K < intL1NormN k
            then Real.exp (-((δs / 2) + (δs / 2)) * intL1NormN k) else 0) := by
        rw [← htail_has.tsum_eq]
        exact (norm_tsum_le_tsum_norm hsum_norm).trans
          (hsum_norm.tsum_le_tsum hmaj (hsum_tail_R.mul_left M))
      calc
        ‖g_tail z‖
            ≤ M * ∑' k : ι → ℤ, (if K < intL1NormN k
                then Real.exp (-((δs / 2) + (δs / 2)) * intL1NormN k) else 0) := by
              simpa only [tsum_mul_left] using hnorm_le
        _ ≤ M * (Real.exp (-(δs / 2) * K) * (1 + 2 / (δs / 2)) ^ Fintype.card ι) :=
          mul_le_mul_of_nonneg_left
            (tsum_exp_neg_intL1Norm_tail_le (half_pos hδs) (half_pos hδs).le) hM0
        _ = M * Real.exp (-(δs / 2) * K) * (1 + 4 / δs) ^ Fintype.card ι := by
          have h24 : 2 / (δs / 2) = 4 / δs := by ring
          rw [h24, mul_assoc]

end HomologicalEquation

end Dynamics
