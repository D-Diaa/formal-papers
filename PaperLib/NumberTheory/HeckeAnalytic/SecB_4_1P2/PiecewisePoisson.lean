module

public import Mathlib.Analysis.Fourier.PoissonSummation
public import Mathlib.Topology.Order.LeftRightLim

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Analysis.Fourier.FourierCoeffOn

/-!
# Piecewise-Smooth Fourier Inversion and Poisson Summation

This module formalizes the normalized $1$-periodic sawtooth kernel, Dirichlet–Jordan pointwise
Fourier inversion for piecewise-$C^1$ $1$-periodic functions, and the jump-discontinuity Poisson
summation formula on $\mathbb{R}$ using Mathlib's `Function.rightLim` and `Function.leftLim`.

## Main declarations

* `Real.sawtooth`: the $1$-periodic sawtooth function equal to $1/2 - \{t\}$ off $\mathbb{Z}$ and
  $0$ on $\mathbb{Z}$, together with `Real.fourierCoeffOn_sawtooth` and
  `Real.tendsto_sum_sawtooth_fourier`.
* `Real.tendsto_symmSum_fourierCoeffOn_of_piecewiseC1`: Dirichlet–Jordan pointwise convergence of
  symmetric Fourier partial sums to $\frac{1}{2}(F(x^+) + F(x^-))$ for piecewise-$C^1$
  $1$-periodic functions.
* `Real.exists_nat_abs_lt_add_notMem`, `Real.tendsto_symmSum_fourier_of_piecewiseC1`:
  jump-discontinuity Poisson summation formula on $\mathbb{R}$.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Asymptotics TopologicalSpace
open scoped Real Topology FourierTransform Interval

namespace Real

/-! ### 1. The 1-periodic sawtooth kernel and one-sided limit translation helpers -/

section TranslationLemmas

private lemma tendsto_add_const_nhdsGT (x c : ℝ) :
    Tendsto (fun y : ℝ ↦ y + c) (𝓝[>] x) (𝓝[>] (x + c)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((continuous_id.add continuous_const).continuousAt.mono_left nhdsWithin_le_nhds)
    (by filter_upwards [self_mem_nhdsWithin] with y hy; simpa [mem_Ioi] using hy)

private lemma tendsto_add_const_nhdsLT (x c : ℝ) :
    Tendsto (fun y : ℝ ↦ y + c) (𝓝[<] x) (𝓝[<] (x + c)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((continuous_id.add continuous_const).continuousAt.mono_left nhdsWithin_le_nhds)
    (by filter_upwards [self_mem_nhdsWithin] with y hy; simpa [mem_Iio] using hy)

private lemma rightLim_comp_add_right {E : Type*} [TopologicalSpace E] [T2Space E]
    {f : ℝ → E} {x c : ℝ} (h : ∃ L, Tendsto f (𝓝[>] (x + c)) (𝓝 L)) :
    Function.rightLim (fun y ↦ f (y + c)) x = Function.rightLim f (x + c) := by
  obtain ⟨L, hL⟩ := h
  exact (rightLim_eq_of_tendsto (hL.comp (tendsto_add_const_nhdsGT x c))).trans
    (rightLim_eq_of_tendsto hL).symm

private lemma leftLim_comp_add_right {E : Type*} [TopologicalSpace E] [T2Space E]
    {f : ℝ → E} {x c : ℝ} (h : ∃ L, Tendsto f (𝓝[<] (x + c)) (𝓝 L)) :
    Function.leftLim (fun y ↦ f (y + c)) x = Function.leftLim f (x + c) := by
  obtain ⟨L, hL⟩ := h
  exact (leftLim_eq_of_tendsto (hL.comp (tendsto_add_const_nhdsLT x c))).trans
    (leftLim_eq_of_tendsto hL).symm

end TranslationLemmas

section Sawtooth

/-- The normalized $1$-periodic sawtooth function with jump $+1$ at integers:
`0` if `Int.fract t = 0`, and `1 / 2 - Int.fract t` otherwise. -/
noncomputable def sawtooth (t : ℝ) : ℝ :=
  if Int.fract t = 0 then 0 else 1 / 2 - Int.fract t

/-- Definitional unfolding of `Real.sawtooth`. -/
theorem sawtooth_def (t : ℝ) :
    sawtooth t = if Int.fract t = 0 then 0 else 1 / 2 - Int.fract t := rfl

/-- At any integer `k : ℤ`, `sawtooth (k : ℝ) = 0`. -/
@[simp] theorem sawtooth_intCast (k : ℤ) : sawtooth (k : ℝ) = 0 := by simp [sawtooth]

/-- At `0`, `sawtooth 0 = 0`. -/
@[simp] theorem sawtooth_zero : sawtooth 0 = 0 := by simp [sawtooth]

/-- On `(0, 1)`, `sawtooth t = 1 / 2 - t`. -/
theorem sawtooth_of_mem_Ioo {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    sawtooth t = 1 / 2 - t := by
  simp [sawtooth, Int.fract_eq_self.mpr ⟨ht.1.le, ht.2⟩, ht.1.ne']

/-- `Real.sawtooth` is $1$-periodic. -/
theorem periodic_sawtooth : Function.Periodic sawtooth 1 := fun t ↦ by
  simp [sawtooth, Int.fract_add_one]

/-- Integer shift invariance of `Real.sawtooth`. -/
@[simp] theorem sawtooth_add_intCast (t : ℝ) (k : ℤ) : sawtooth (t + k) = sawtooth t := by
  simp [sawtooth, Int.fract_add_intCast]

/-- `Real.sawtooth` is odd: `sawtooth (-t) = -sawtooth t`. -/
@[simp] theorem sawtooth_neg (t : ℝ) : sawtooth (-t) = -sawtooth t := by
  by_cases ht : Int.fract t = 0
  · simp [sawtooth, ht, Int.fract_neg_eq_zero.mpr ht]
  · have hnt : 1 - Int.fract t ≠ 0 := sub_ne_zero.2 (Int.fract_lt_one t).ne'
    simp [sawtooth, ht, Int.fract_neg ht, hnt]; ring

/-- Right-hand limit of `Real.sawtooth` at `0`: $\lim_{t \to 0^+} B_1(t) = 1/2$. -/
theorem tendsto_sawtooth_nhdsGT_zero : Tendsto sawtooth (𝓝[>] 0) (𝓝 (1 / 2 : ℝ)) := by
  have hev : sawtooth =ᶠ[𝓝[>] (0 : ℝ)] fun t : ℝ ↦ 1 / 2 - t := by
    filter_upwards [inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds one_pos))]
      with t ht using sawtooth_of_mem_Ioo ht
  refine Tendsto.congr' hev.symm ?_
  have hc : Continuous (fun t : ℝ ↦ (1 / 2 : ℝ) - t) := by fun_prop
  simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds

/-- Left-hand limit of `Real.sawtooth` at `0`: $\lim_{t \to 0^-} B_1(t) = -1/2$. -/
theorem tendsto_sawtooth_nhdsLT_zero : Tendsto sawtooth (𝓝[<] 0) (𝓝 (-1 / 2 : ℝ)) := by
  have hneg : Tendsto (fun t : ℝ ↦ -t) (𝓝[<] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with t ht; exact neg_pos.mpr ht)
  simpa [Function.comp_def, sawtooth_neg, neg_div] using
    (tendsto_sawtooth_nhdsGT_zero.comp hneg).neg

private lemma continuousAt_and_hasDerivAt_sawtooth {t : ℝ} (ht : Int.fract t ≠ 0) :
    ContinuousAt sawtooth t ∧ HasDerivAt sawtooth (-1) t := by
  let n : ℤ := ⌊t⌋
  have hnt : (n : ℝ) < t := lt_of_le_of_ne (Int.floor_le t) fun h ↦ by
    apply ht; rw [← h, Int.fract_intCast]
  have hmem : Ioo (n : ℝ) ((n : ℝ) + 1) ∈ 𝓝 t := Ioo_mem_nhds hnt (Int.lt_floor_add_one t)
  have heq : ∀ y ∈ Ioo (n : ℝ) ((n : ℝ) + 1), sawtooth y = 1 / 2 - (y - n) := fun y hy ↦ by
    have hfr : Int.fract (y - n) = y - n :=
      Int.fract_eq_self.mpr ⟨sub_nonneg.2 hy.1.le, sub_lt_iff_lt_add'.2 hy.2⟩
    have hne : y - n ≠ 0 := sub_ne_zero.2 hy.1.ne'
    calc sawtooth y = sawtooth ((y - n) + n) := by congr 1; ring
      _ = sawtooth (y - n) := sawtooth_add_intCast (y - n) n
      _ = 1 / 2 - (y - n) := by simp [sawtooth, hfr, hne]
  have hcont : ContinuousAt (fun y : ℝ ↦ (1 / 2 : ℝ) - (y - n)) t := by fun_prop
  have hderiv : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) - (y - n)) (-1) t := by
    have hd := (hasDerivAt_id t).sub_const (n : ℝ)
    simpa using hd.const_sub (1 / 2 : ℝ)
  exact ⟨hcont.congr_of_eventuallyEq (eventually_of_mem hmem heq),
    hderiv.congr_of_eventuallyEq (eventually_of_mem hmem heq)⟩

/-- Away from integers, `Real.sawtooth` is continuous. -/
theorem continuousAt_sawtooth {t : ℝ} (ht : Int.fract t ≠ 0) : ContinuousAt sawtooth t :=
  (continuousAt_and_hasDerivAt_sawtooth ht).1

/-- Away from integers, `Real.sawtooth` has derivative `-1`. -/
theorem hasDerivAt_sawtooth {t : ℝ} (ht : Int.fract t ≠ 0) : HasDerivAt sawtooth (-1) t :=
  (continuousAt_and_hasDerivAt_sawtooth ht).2

/-- Exact Fourier coefficients of `Real.sawtooth` on `[0, 1]`: `0` at `m = 0`, and
`(2 * π * I * m)⁻¹` for `m ≠ 0`. -/
theorem fourierCoeffOn_sawtooth (m : ℤ) :
    fourierCoeffOn zero_lt_one (fun t : ℝ ↦ (sawtooth t : ℂ)) m =
      if m = 0 then 0 else (2 * (π : ℂ) * I * m)⁻¹ := by
  let g : ℝ → ℂ := fun t ↦ ((1 / 2 - t : ℝ) : ℂ)
  have hcongr : (fun t : ℝ ↦ (sawtooth t : ℂ)) =ᵐ[volume.restrict (Ioc 0 1)] g := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    simp [g, sawtooth_of_mem_Ioo ht]
  rw [fourierCoeffOn_congr_ae zero_lt_one hcongr]
  rcases eq_or_ne m 0 with rfl | hm
  · simp only [↓reduceIte, fourierCoeffOn_eq_integral, sub_zero, div_one, one_smul, neg_zero,
      fourier_zero, smul_eq_mul, one_mul, g]
    have h1 : IntervalIntegrable (fun x : ℝ ↦ x) volume 0 1 :=
      continuous_id.intervalIntegrable 0 1
    rw [intervalIntegral.integral_ofReal,
      intervalIntegral.integral_sub (f := fun _ : ℝ ↦ (1 / 2 : ℝ)) (g := fun x : ℝ ↦ x)
        intervalIntegrable_const h1,
      intervalIntegral.integral_const, integral_id]
    norm_num
  · simp only [hm, ↓reduceIte]
    have hderiv : ∀ x ∈ [[(0 : ℝ), 1]], HasDerivAt g (-1) x := fun x _ ↦ by
      have hd : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) - t) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub (1 / 2 : ℝ)
      simpa [g] using hd.ofReal_comp
    have hcoeff := fourierCoeffOn_of_hasDerivAt zero_lt_one hm hderiv intervalIntegrable_const
    have hconst : fourierCoeffOn zero_lt_one (fun _ : ℝ ↦ (-1 : ℂ)) m = 0 := by
      have h0 : (fun _ : ℝ ↦ (-1 : ℂ)) =
          fun t : ℝ ↦ (-1 : ℂ) * fourier (T := (1 : ℝ) - 0) 0 (t : AddCircle ((1 : ℝ) - 0)) := by
        ext; simp
      rw [h0, fourierCoeffOn.const_mul, TauCeti.fourierCoeffOn_fourier zero_lt_one 0 m,
        Pi.single_eq_of_ne hm, mul_zero]
    have hg10 : g 1 - g 0 = -1 := by simp [g]
    have hf0 : fourier (T := (1 : ℝ) - 0) (-m) ((0 : ℝ) : AddCircle ((1 : ℝ) - 0)) = 1 := by
      simp [QuotientAddGroup.mk_zero]
    rw [hcoeff, hconst, hg10, mul_zero, sub_zero, hf0, one_mul]
    have h2pi : (2 : ℂ) * π * I * m ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero) (Int.cast_ne_zero.mpr hm)
    field_simp [h2pi]

private lemma sin_mul_sum_two_cos (M : ℕ) (u : ℝ) :
    Real.sin (π * u) * (∑ m ∈ Finset.Icc 1 M, 2 * Real.cos (2 * π * (m : ℝ) * u)) =
      Real.sin ((2 * (M : ℝ) + 1) * π * u) - Real.sin (π * u) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 M), mul_add, ih,
      show (2 * ((M + 1 : ℕ) : ℝ) + 1) * π * u = 2 * π * ((M + 1 : ℕ) : ℝ) * u + π * u by
        push_cast; ring,
      show (2 * (M : ℝ) + 1) * π * u = 2 * π * ((M + 1 : ℕ) : ℝ) * u - π * u by
        push_cast; ring, Real.sin_add, Real.sin_sub]
    ring

private lemma sawtoothSymmSum_eq_sin_sum (M : ℕ) (t : ℝ) :
    (∑ m ∈ Finset.Icc (-(M : ℤ)) M,
        (if m = 0 then (0 : ℂ) else (2 * (π : ℂ) * I * m)⁻¹) *
          Complex.exp (2 * (π : ℂ) * I * m * t)) =
      ((∑ m ∈ Finset.Icc 1 M, Real.sin (2 * π * (m : ℝ) * t) / (π * (m : ℝ)) : ℝ) : ℂ) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hset : Finset.Icc (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ) =
        insert ((M + 1 : ℕ) : ℤ)
          (insert (-((M + 1 : ℕ) : ℤ)) (Finset.Icc (-(M : ℤ)) (M : ℤ))) := by
      ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot1 : ((M + 1 : ℕ) : ℤ) ∉
        insert (-((M + 1 : ℕ) : ℤ)) (Finset.Icc (-(M : ℤ)) (M : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hnot2 : -((M + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
      simp only [Finset.mem_Icc]; omega
    rw [hset, Finset.sum_insert hnot1, Finset.sum_insert hnot2, ih,
      Finset.sum_Icc_succ_top (Nat.le_add_left 1 M), ofReal_add]
    have hne1 : ((M + 1 : ℕ) : ℤ) ≠ 0 := by omega
    have hne2 : -((M + 1 : ℕ) : ℤ) ≠ 0 := by omega
    simp only [hne1, ↓reduceIte, hne2, Int.cast_neg, Int.cast_natCast]
    set θ : ℝ := 2 * π * ((M + 1 : ℕ) : ℝ) * t
    have hexp_pos : Complex.exp (2 * (π : ℂ) * I * ((M + 1 : ℕ) : ℂ) * t) =
        (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I := by
      rw [show 2 * (π : ℂ) * I * ((M + 1 : ℕ) : ℂ) * t = (θ : ℂ) * I by
        dsimp [θ]; push_cast; ring, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    have hexp_neg : Complex.exp (2 * (π : ℂ) * I * (-((M + 1 : ℕ) : ℂ)) * t) =
        (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * I := by
      rw [show 2 * (π : ℂ) * I * (-((M + 1 : ℕ) : ℂ)) * t = -(θ : ℂ) * I by
        dsimp [θ]; push_cast; ring, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
        Complex.ofReal_cos, Complex.ofReal_sin]; ring
    have hm_ne : ((M + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero M)
    have hpi_ne : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [hexp_pos, hexp_neg]
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast, θ]
    field_simp [hm_ne, hpi_ne, I_ne_zero]; ring

private lemma tendsto_sin_sum_of_mem_Ioo {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun M : ℕ ↦ ∑ m ∈ Finset.Icc 1 M, Real.sin (2 * π * (m : ℝ) * t) / (π * (m : ℝ)))
      atTop (𝓝 (1 / 2 - t)) := by
  rcases ht with ⟨ht0, ht1⟩
  have hsin_ne : ∀ u ∈ [[t, (1 / 2 : ℝ)]], Real.sin (π * u) ≠ 0 := fun u hu ↦ by
    rw [Set.mem_uIcc] at hu
    have hu0 : 0 < u := by rcases hu with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
    have hu1 : u < 1 := by rcases hu with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
    exact (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hu0)
      (by nlinarith [Real.pi_pos])).ne'
  let g : ℝ → ℝ := fun u ↦ (Real.sin (π * u))⁻¹
  let g' : ℝ → ℝ := fun u ↦ -(π * Real.cos (π * u)) / (Real.sin (π * u)) ^ 2
  have hg_cont : ContinuousOn g [[t, (1 / 2 : ℝ)]] := ContinuousOn.inv₀ (by fun_prop) hsin_ne
  have hg'_cont : ContinuousOn g' [[t, (1 / 2 : ℝ)]] :=
    (Continuous.continuousOn (by fun_prop)).div (Continuous.continuousOn (by fun_prop))
      (fun u hu ↦ pow_ne_zero 2 (hsin_ne u hu))
  have hg_deriv : ∀ u ∈ Ioo (min t (1 / 2 : ℝ)) (max t (1 / 2 : ℝ)),
      HasDerivAt g (g' u) u := fun u hu ↦
    (((Real.hasDerivAt_sin (π * u)).comp u
      (by simpa using (hasDerivAt_id' u).const_mul π)).inv
      (hsin_ne u (Ioo_subset_Icc_self hu))).congr_deriv (by dsimp [g']; ring)
  rcases isCompact_uIcc.exists_bound_of_continuousOn hg'_cont with ⟨K, hK⟩
  have hK_nn : 0 ≤ K := le_trans (norm_nonneg _) (hK (1 / 2) right_mem_uIcc)
  have hident : ∀ M : ℕ,
      (∑ m ∈ Finset.Icc 1 M, Real.sin (2 * π * (m : ℝ) * t) / (π * (m : ℝ))) =
        (1 / 2 - t) - ∫ u in t..(1 / 2 : ℝ), g u * Real.sin ((2 * (M : ℝ) + 1) * π * u) := by
    intro M
    have hterm_int : ∀ m ∈ Finset.Icc 1 M,
        -(Real.sin (2 * π * (m : ℝ) * t) / (π * (m : ℝ))) =
          ∫ u in t..(1 / 2 : ℝ), 2 * Real.cos (2 * π * (m : ℝ) * u) := fun m hm ↦ by
      have hm_ne : (m : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hm).1; omega)
      have hd : ∀ u : ℝ, HasDerivAt (fun s : ℝ ↦ Real.sin (2 * π * (m : ℝ) * s) / (π * (m : ℝ)))
          (2 * Real.cos (2 * π * (m : ℝ) * u)) u := fun u ↦
        (((Real.hasDerivAt_sin _).comp u
          (by simpa using (hasDerivAt_id' u).const_mul (2 * π * (m : ℝ)))).div_const
          (π * (m : ℝ))).congr_deriv (by have hpi := Real.pi_ne_zero; field_simp [hpi, hm_ne])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hd u)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
        show 2 * π * (m : ℝ) * (1 / 2 : ℝ) = (m : ℝ) * π by ring,
        Real.sin_nat_mul_pi, zero_div, zero_sub]
    have hneg_sum : -(∑ m ∈ Finset.Icc 1 M, Real.sin (2 * π * (m : ℝ) * t) / (π * (m : ℝ))) =
        ∫ u in t..(1 / 2 : ℝ), ∑ m ∈ Finset.Icc 1 M, 2 * Real.cos (2 * π * (m : ℝ) * u) := by
      rw [intervalIntegral.integral_finsetSum
            (fun m _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _),
        ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl hterm_int
    have hcongr : ∫ u in t..(1 / 2 : ℝ), (∑ m ∈ Finset.Icc 1 M, 2 * Real.cos (2 * π * (m : ℝ) * u))
        = ∫ u in t..(1 / 2 : ℝ), (-1 + g u * Real.sin ((2 * (M : ℝ) + 1) * π * u)) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      have hne := hsin_ne u hu
      apply mul_left_cancel₀ hne; dsimp [g]
      rw [sin_mul_sum_two_cos M u, mul_add, mul_neg, mul_one, ← mul_assoc, mul_inv_cancel₀ hne,
        one_mul]; ring
    have hint_g : IntervalIntegrable (fun u ↦ g u * Real.sin ((2 * (M : ℝ) + 1) * π * u))
        volume t (1 / 2 : ℝ) :=
      (hg_cont.mul (Continuous.continuousOn (by fun_prop))).intervalIntegrable
    rw [hcongr, intervalIntegral.integral_add intervalIntegrable_const hint_g,
      intervalIntegral.integral_const, smul_eq_mul] at hneg_sum
    linarith
  have hrem_tendsto : Tendsto
      (fun M : ℕ ↦ ∫ u in t..(1 / 2 : ℝ), g u * Real.sin ((2 * (M : ℝ) + 1) * π * u))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm
      (a := fun M : ℕ ↦ (‖g (1 / 2)‖ + ‖g t‖ + K * |1 / 2 - t|) / ((2 * (M : ℝ) + 1) * π))
      (fun M ↦ ?_) (tendsto_const_nhds.div_atTop (Tendsto.atTop_mul_const Real.pi_pos
        (tendsto_atTop_add_const_right _ 1
          (Tendsto.const_mul_atTop two_pos tendsto_natCast_atTop_atTop))))
    set ω : ℝ := (2 * (M : ℝ) + 1) * π
    have hω_pos : 0 < ω := by dsimp [ω]; positivity
    let v : ℝ → ℝ := fun u ↦ -Real.cos (ω * u) / ω
    have hv_deriv : ∀ u ∈ Ioo (min t (1 / 2 : ℝ)) (max t (1 / 2 : ℝ)),
        HasDerivAt v (Real.sin (ω * u)) u := fun u _ ↦
      (((Real.hasDerivAt_cos (ω * u)).comp u
        (by simpa using (hasDerivAt_id' u).const_mul ω)).neg.div_const ω).congr_deriv
        (by field_simp [hω_pos.ne'])
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hg_cont
      (Continuous.continuousOn (by dsimp [v]; fun_prop)) hg_deriv hv_deriv
      hg'_cont.intervalIntegrable (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have hv_bound : ∀ u : ℝ, ‖v u‖ ≤ 1 / ω := fun u ↦ by
      rw [Real.norm_eq_abs]; dsimp [v]; rw [abs_div, abs_neg, abs_of_pos hω_pos]
      exact div_le_div_of_nonneg_right (Real.abs_cos_le_one (ω * u)) hω_pos.le
    have hint_bound : ‖∫ u in t..(1 / 2 : ℝ), g' u * v u‖ ≤ K * |1 / 2 - t| * (1 / ω) :=
      (intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ by
        rw [norm_mul]; exact mul_le_mul (hK u (Ioc_subset_Icc_self hu)) (hv_bound u)
          (norm_nonneg _) hK_nn).trans_eq (by ring)
    calc ‖g (1 / 2) * v (1 / 2) - g t * v t - ∫ u in t..(1 / 2 : ℝ), g' u * v u‖
      _ ≤ (‖g (1 / 2) * v (1 / 2)‖ + ‖g t * v t‖) + K * |1 / 2 - t| * (1 / ω) :=
          (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) hint_bound)
      _ ≤ (‖g (1 / 2)‖ * (1 / ω) + ‖g t‖ * (1 / ω)) + K * |1 / 2 - t| * (1 / ω) := by
          rw [norm_mul, norm_mul]; gcongr; exacts [hv_bound (1 / 2), hv_bound t]
      _ = (‖g (1 / 2)‖ + ‖g t‖ + K * |1 / 2 - t|) / ω := by ring
  simp_rw [hident]; simpa using tendsto_const_nhds.sub hrem_tendsto

/-- Pointwise convergence of the symmetric Fourier partial sums of `Real.sawtooth` at every
`t : ℝ`: $\lim_{M \to \infty} \sum_{1 \le |m| \le M} \frac{e^{2\pi i m t}}{2\pi i m} = B_1(t)$. -/
theorem tendsto_sum_sawtooth_fourier (t : ℝ) :
    Tendsto (fun M : ℕ ↦ ∑ m ∈ Finset.Icc (-(M : ℤ)) M,
        fourierCoeffOn zero_lt_one (fun u : ℝ ↦ (sawtooth u : ℂ)) m *
          Complex.exp (2 * (π : ℂ) * I * m * t))
      atTop (𝓝 (sawtooth t : ℂ)) := by
  have hrew : (fun M : ℕ ↦ ∑ m ∈ Finset.Icc (-(M : ℤ)) M,
      fourierCoeffOn zero_lt_one (fun u : ℝ ↦ (sawtooth u : ℂ)) m *
        Complex.exp (2 * (π : ℂ) * I * m * t)) =
      fun M : ℕ ↦ ((∑ m ∈ Finset.Icc 1 M,
        Real.sin (2 * π * (m : ℝ) * t) / (π * (m : ℝ)) : ℝ) : ℂ) := by
    ext M; simp_rw [fourierCoeffOn_sawtooth]; exact sawtoothSymmSum_eq_sin_sum M t
  rw [hrew]
  by_cases ht : Int.fract t = 0
  · have hzero : ∀ M : ℕ, ∑ m ∈ Finset.Icc 1 M,
        Real.sin (2 * π * (m : ℝ) * t) / (π * (m : ℝ)) = 0 := fun M ↦
      Finset.sum_eq_zero fun m _ ↦ by
        have htZ : t = (⌊t⌋ : ℝ) := by linarith [Int.fract_add_floor t]
        rw [htZ, show 2 * π * (m : ℝ) * (⌊t⌋ : ℝ) = ((2 * (m : ℤ) * ⌊t⌋ : ℤ) : ℝ) * π by
            push_cast; ring, Real.sin_int_mul_pi, zero_div]
    simp only [hzero, ofReal_zero, sawtooth, ht, ↓reduceIte]; exact tendsto_const_nhds
  · have hsin_per : ∀ M : ℕ,
        ∑ m ∈ Finset.Icc 1 M, Real.sin (2 * π * (m : ℝ) * t) / (π * (m : ℝ)) =
          ∑ m ∈ Finset.Icc 1 M, Real.sin (2 * π * (m : ℝ) * Int.fract t) / (π * (m : ℝ)) := by
      intro M; refine Finset.sum_congr rfl fun m _ ↦ ?_
      conv_lhs => rw [← Int.fract_add_floor t]
      rw [show 2 * π * (m : ℝ) * (Int.fract t + (⌊t⌋ : ℝ)) =
          2 * π * (m : ℝ) * Int.fract t + ((m : ℤ) * ⌊t⌋ : ℤ) * (2 * π) by push_cast; ring,
        Real.sin_add_int_mul_two_pi]
    simp_rw [hsin_per]
    have hsaw : sawtooth t = 1 / 2 - Int.fract t := by simp [sawtooth, ht]
    rw [hsaw]
    exact (Complex.continuous_ofReal.tendsto _).comp (tendsto_sin_sum_of_mem_Ioo
      ⟨lt_of_le_of_ne (Int.fract_nonneg t) (Ne.symm ht), Int.fract_lt_one t⟩)

end Sawtooth

/-! ### 2. Piecewise-C¹ periodic Fourier inversion and Poisson summation -/

section PiecewiseC1Fourier

private lemma discrete_fract_mem_finset {S : Finset ℝ} (x : ℝ) :
    ∃ δ > 0, ∀ y : ℝ, y ≠ x → |y - x| < δ → Int.fract y ∉ S := by
  let k : ℤ := ⌊x⌋
  let P : Finset ℝ := (({k - 1, k, k + 1} : Finset ℤ) ×ˢ S).image fun p ↦ (p.1 : ℝ) + p.2
  let Q : Finset ℝ := P.erase x
  let d : ℝ := if hQ : Q.Nonempty then (Q.image (fun z ↦ |z - x|)).min' (hQ.image _) else 1
  have hd_pos : 0 < d := by
    dsimp only [d]; split_ifs with hQ
    · rw [Finset.lt_min'_iff]; rintro r hr
      rcases Finset.mem_image.mp hr with ⟨z, hz, rfl⟩
      exact abs_pos.2 (sub_ne_zero.2 (Finset.mem_erase.mp hz).1)
    · exact one_pos
  refine ⟨min (1 / 2) d, lt_min (by norm_num) hd_pos, fun y hyx hyδ hmem ↦ ?_⟩
  have hy_half : |y - x| < 1 / 2 := hyδ.trans_le (min_le_left _ _)
  have hy_d : |y - x| < d := hyδ.trans_le (min_le_right _ _)
  have hk_range : ⌊y⌋ ∈ ({k - 1, k, k + 1} : Finset ℤ) := by
    have h1 : (k : ℝ) - 3 / 2 < (⌊y⌋ : ℝ) := by
      linarith [Int.floor_le x, Int.sub_one_lt_floor y, (abs_lt.mp hy_half).1]
    have h2 : (⌊y⌋ : ℝ) < (k : ℝ) + 3 / 2 := by
      linarith [Int.lt_floor_add_one x, Int.floor_le y, (abs_lt.mp hy_half).2]
    have hk1 : k - 2 < ⌊y⌋ := by
      exact_mod_cast (by push_cast; linarith : ((k - 2 : ℤ) : ℝ) < (⌊y⌋ : ℝ))
    have hk2 : ⌊y⌋ < k + 2 := by
      exact_mod_cast (by push_cast; linarith : (⌊y⌋ : ℝ) < ((k + 2 : ℤ) : ℝ))
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have hyQ : y ∈ Q := Finset.mem_erase.mpr ⟨hyx, Finset.mem_image.mpr
    ⟨(⌊y⌋, Int.fract y), Finset.mem_product.mpr ⟨hk_range, hmem⟩, Int.floor_add_fract y⟩⟩
  have hd_le : d ≤ |y - x| := by
    have hQne : Q.Nonempty := ⟨y, hyQ⟩
    dsimp only [d]; simp only [hQne, ↓reduceDIte]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hyQ)
  linarith

private lemma open_compl_fract_mem_finset {S : Finset ℝ} {x : ℝ} (hx : Int.fract x ∉ S) :
    ∃ δ > 0, ∀ y : ℝ, |y - x| < δ → Int.fract y ∉ S := by
  obtain ⟨δ, hδ, hne⟩ := discrete_fract_mem_finset (S := S) x
  exact ⟨δ, hδ, fun y hy ↦ by rcases eq_or_ne y x with rfl | hyx; exacts [hx, hne y hyx hy]⟩

private lemma integral_mul_fourier_neg_aux {G G' : ℝ → ℂ} {S : Finset ℝ} {m : ℤ} (hm : m ≠ 0)
    (n : ℕ) :
    ∀ ⦃a b : ℝ⦄, a ≤ b → (S.filter (· ∈ Ioo a b)).card ≤ n →
      ContinuousOn G (Icc a b) → IntervalIntegrable G' volume a b →
      (∀ x ∈ Ioo a b, x ∉ S → HasDerivAt G (G' x) x) →
      ∫ x in a..b, G x * fourier (-m) (x : UnitAddCircle) =
        G b * ((-2 * (π : ℂ) * I * m)⁻¹ * fourier (-m) (b : UnitAddCircle)) -
        G a * ((-2 * (π : ℂ) * I * m)⁻¹ * fourier (-m) (a : UnitAddCircle)) -
        ∫ x in a..b, G' x * ((-2 * (π : ℂ) * I * m)⁻¹ * fourier (-m) (x : UnitAddCircle)) := by
  let v : ℝ → ℂ := fun x ↦ (-2 * (π : ℂ) * I * m)⁻¹ * fourier (-m) (x : UnitAddCircle)
  have hv_cont : Continuous v :=
    continuous_const.mul ((fourier (-m)).continuous.comp (AddCircle.continuous_mk' 1))
  have hv_deriv : ∀ x : ℝ, HasDerivAt v (fourier (-m) (x : UnitAddCircle)) x := fun x ↦ by
    simpa [v] using has_antideriv_at_fourier_neg (T := 1) ⟨one_pos⟩ hm x
  induction n with
  | zero =>
    intro a b hab hcard hG hG' hderiv
    have hempty : S.filter (· ∈ Ioo a b) = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    have hderiv_all : ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt G (G' x) x := by
      rw [min_eq_left hab, max_eq_right hab]; intro x hx; refine hderiv x hx fun hxS ↦ ?_
      have hx' : x ∈ S.filter (· ∈ Ioo a b) := Finset.mem_filter.mpr ⟨hxS, hx⟩
      rw [hempty] at hx'; simp at hx'
    rw [← uIcc_of_le hab] at hG
    exact intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hG hv_cont.continuousOn
      hderiv_all (fun x _ ↦ hv_deriv x) hG'
      (((fourier (-m)).continuous.comp (AddCircle.continuous_mk' 1)).intervalIntegrable a b)
  | succ n ih =>
    intro a b hab hcard hG hG' hderiv
    by_cases hne : (S.filter (· ∈ Ioo a b)).Nonempty
    · obtain ⟨s, hs⟩ := hne; rw [Finset.mem_filter] at hs; rcases hs with ⟨hsS, has, hsb⟩
      have hcardL : (S.filter (· ∈ Ioo a s)).card ≤ n := Nat.lt_succ_iff.mp ((Finset.card_lt_card
        (by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨s, Finset.mem_filter.mpr ⟨hsS, has, hsb⟩, by simp⟩
          · intro z hz; rw [Finset.mem_filter] at hz ⊢
            exact ⟨hz.1, hz.2.1, hz.2.2.trans hsb⟩)).trans_le hcard)
      have hcardR : (S.filter (· ∈ Ioo s b)).card ≤ n := Nat.lt_succ_iff.mp ((Finset.card_lt_card
        (by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨s, Finset.mem_filter.mpr ⟨hsS, has, hsb⟩, by simp⟩
          · intro z hz; rw [Finset.mem_filter] at hz ⊢
            exact ⟨hz.1, has.trans hz.2.1, hz.2.2⟩)).trans_le hcard)
      have hGL := ih has.le hcardL (hG.mono (Icc_subset_Icc_right hsb.le))
        (hG'.mono_set (uIcc_subset_uIcc_left (mem_uIcc_of_le has.le hsb.le)))
        (fun x hx hxS ↦ hderiv x ⟨hx.1, hx.2.trans hsb⟩ hxS)
      have hGR := ih hsb.le hcardR (hG.mono (Icc_subset_Icc_left has.le))
        (hG'.mono_set (uIcc_subset_uIcc_right (mem_uIcc_of_le has.le hsb.le)))
        (fun x hx hxS ↦ hderiv x ⟨has.trans hx.1, hx.2⟩ hxS)
      have hfc : Continuous (fun x : ℝ ↦ (fourier (-m) (x : UnitAddCircle) : ℂ)) :=
        (fourier (-m)).continuous.comp (AddCircle.continuous_mk' 1)
      have hint1L : IntervalIntegrable (fun x ↦ G x * fourier (-m) (x : UnitAddCircle))
          volume a s :=
        ((hG.mono (Icc_subset_Icc_right hsb.le)).mul hfc.continuousOn).intervalIntegrable_of_Icc
          has.le
      have hint1R : IntervalIntegrable (fun x ↦ G x * fourier (-m) (x : UnitAddCircle))
          volume s b :=
        ((hG.mono (Icc_subset_Icc_left has.le)).mul hfc.continuousOn).intervalIntegrable_of_Icc
          hsb.le
      have hint2L : IntervalIntegrable (fun x ↦ G' x * v x) volume a s :=
        (hG'.mono_set (uIcc_subset_uIcc_left (mem_uIcc_of_le has.le hsb.le))).mul_continuousOn
          hv_cont.continuousOn
      have hint2R : IntervalIntegrable (fun x ↦ G' x * v x) volume s b :=
        (hG'.mono_set (uIcc_subset_uIcc_right (mem_uIcc_of_le has.le hsb.le))).mul_continuousOn
          hv_cont.continuousOn
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1L hint1R, hGL, hGR,
        ← intervalIntegral.integral_add_adjacent_intervals hint2L hint2R]
      dsimp only [v]; ring
    · have hempty : S.filter (· ∈ Ioo a b) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      exact ih hab (by rw [hempty, Finset.card_empty]; exact Nat.zero_le n) hG hG' hderiv

private lemma tendsto_Icc_symmSum_of_hasSum {f : ℤ → ℂ} {L : ℂ} (h : HasSum f L) :
    Tendsto (fun M : ℕ ↦ ∑ m ∈ Finset.Icc (-(M : ℤ)) M, f m) atTop (𝓝 L) := by
  have h1 : Tendsto (fun s : Finset ℤ ↦ ∑ m ∈ s, f m) atTop (𝓝 L) := h
  refine h1.comp (tendsto_atTop_atTop.2 fun s ↦ ⟨s.sup Int.natAbs, fun M hM z hz ↦ ?_⟩)
  have hz_abs : z.natAbs ≤ M := (Finset.le_sup hz).trans hM
  rw [Finset.mem_Icc]; omega

private lemma periodic_rightLim_one {F : ℝ → ℂ} (hper : Function.Periodic F 1)
    (hlimR : ∀ x : ℝ, ∃ L, Tendsto F (𝓝[>] x) (𝓝 L)) :
    Function.Periodic (Function.rightLim F) 1 :=
  fun y ↦ by
    rw [← rightLim_comp_add_right (hlimR (y + 1))]
    congr 1; ext z; exact hper z

private lemma periodic_leftLim_one {F : ℝ → ℂ} (hper : Function.Periodic F 1)
    (hlimL : ∀ x : ℝ, ∃ L, Tendsto F (𝓝[<] x) (𝓝 L)) :
    Function.Periodic (Function.leftLim F) 1 :=
  fun y ↦ by
    rw [← leftLim_comp_add_right (hlimL (y + 1))]
    congr 1; ext z; exact hper z

private lemma continuous_sub_sawtoothJump {F : ℝ → ℂ} {S : Finset ℝ}
    (hper : Function.Periodic F 1) (hS : ∀ s ∈ S, s ∈ Set.Ico (0 : ℝ) 1)
    (hlimR : ∀ x : ℝ, ∃ L, Tendsto F (𝓝[>] x) (𝓝 L))
    (hlimL : ∀ x : ℝ, ∃ L, Tendsto F (𝓝[<] x) (𝓝 L))
    (hcont : ∀ x : ℝ, Int.fract x ∉ S → ContinuousAt F x) :
    Continuous (fun y : ℝ ↦ (Function.rightLim F y + Function.leftLim F y) / 2 -
      ∑ s ∈ S, (Function.rightLim F s - Function.leftLim F s) * (sawtooth (y - s) : ℂ)) := by
  let Fmid : ℝ → ℂ := fun y ↦ (Function.rightLim F y + Function.leftLim F y) / 2
  let jump : ℝ → ℂ := fun y ↦
    ∑ s ∈ S, (Function.rightLim F s - Function.leftLim F s) * (sawtooth (y - s) : ℂ)
  have hper_R : Function.Periodic (Function.rightLim F) 1 := periodic_rightLim_one hper hlimR
  have hper_L : Function.Periodic (Function.leftLim F) 1 := periodic_leftLim_one hper hlimL
  have hFmid_eq_off : ∀ y : ℝ, Int.fract y ∉ S → Fmid y = F y := fun y hy ↦ by
    have hc := hcont y hy
    simp only [Fmid, hc.continuousWithinAt.rightLim_eq, hc.continuousWithinAt.leftLim_eq]
    ring
  have hfract_sub_ne : ∀ y : ℝ, ∀ s ∈ S, Int.fract y ≠ s → Int.fract (y - s) ≠ 0 := by
    intro y s hs hne hzero; apply hne
    have hy : y = s + (⌊y - s⌋ : ℤ) := by linarith [Int.fract_add_floor (y - s)]
    rw [hy, Int.fract_add_intCast, Int.fract_eq_self.mpr (hS s hs)]
  rw [continuous_iff_continuousAt]; intro y
  by_cases hyS : Int.fract y ∈ S
  · set s₀ : ℝ := Int.fract y
    obtain ⟨δ, hδ, hno⟩ := discrete_fract_mem_finset (S := S) y
    have hball_ne : ∀ {z : ℝ}, z ∈ Metric.ball y δ \ {y} → Int.fract z ∉ S := fun hz ↦
      hno _ hz.2 (by simpa [Real.dist_eq] using hz.1)
    obtain ⟨LR, hLR⟩ := hlimR y; obtain ⟨LL, hLL⟩ := hlimL y
    have hFmid_R : Tendsto Fmid (𝓝[>] y) (𝓝 (Function.rightLim F y)) :=
      (rightLim_eq_of_tendsto hLR ▸ hLR).congr' (by
        filter_upwards [inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds y hδ))
          self_mem_nhdsWithin] with z hz
        exact (hFmid_eq_off z (hball_ne ⟨hz.1, ne_of_gt hz.2⟩)).symm)
    have hFmid_L : Tendsto Fmid (𝓝[<] y) (𝓝 (Function.leftLim F y)) :=
      (leftLim_eq_of_tendsto hLL ▸ hLL).congr' (by
        filter_upwards [inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds y hδ))
          self_mem_nhdsWithin] with z hz
        exact (hFmid_eq_off z (hball_ne ⟨hz.1, ne_of_lt hz.2⟩)).symm)
    have hys0 : y = s₀ + (⌊y⌋ : ℝ) := (Int.fract_add_floor y).symm
    have hper_R_s0 : Function.rightLim F s₀ = Function.rightLim F y := by
      have h := hper_R.int_mul ⌊y⌋ s₀
      rw [mul_one] at h
      rw [hys0, h]
    have hper_L_s0 : Function.leftLim F s₀ = Function.leftLim F y := by
      have h := hper_L.int_mul ⌊y⌋ s₀
      rw [mul_one] at h
      rw [hys0, h]
    have hsaw_sub : ∀ z : ℝ, sawtooth (z - s₀) = sawtooth (z - y) := fun z ↦ by
      rw [show z - s₀ = (z - y) + (⌊y⌋ : ℤ) by linarith [hys0], sawtooth_add_intCast]
    have hsaw_R : Tendsto (fun z : ℝ ↦ (sawtooth (z - s₀) : ℂ)) (𝓝[>] y)
        (𝓝 ((1 / 2 : ℝ) : ℂ)) :=
      ((Complex.continuous_ofReal.tendsto _).comp (tendsto_sawtooth_nhdsGT_zero.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by
            have hc : Continuous (fun z : ℝ ↦ z - y) := by fun_prop
            simpa using (hc.tendsto y).mono_left nhdsWithin_le_nhds)
          (by filter_upwards [self_mem_nhdsWithin] with z hz; exact sub_pos.2 hz)))).congr
        (fun z ↦ by simp [hsaw_sub z])
    have hsaw_L : Tendsto (fun z : ℝ ↦ (sawtooth (z - s₀) : ℂ)) (𝓝[<] y)
        (𝓝 ((-1 / 2 : ℝ) : ℂ)) :=
      ((Complex.continuous_ofReal.tendsto _).comp (tendsto_sawtooth_nhdsLT_zero.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by
            have hc : Continuous (fun z : ℝ ↦ z - y) := by fun_prop
            simpa using (hc.tendsto y).mono_left nhdsWithin_le_nhds)
          (by filter_upwards [self_mem_nhdsWithin] with z hz; exact sub_neg.2 hz)))).congr
        (fun z ↦ by simp [hsaw_sub z])
    have hother_cont : Tendsto (fun z : ℝ ↦ ∑ s ∈ S.erase s₀,
          (Function.rightLim F s - Function.leftLim F s) * (sawtooth (z - s) : ℂ)) (𝓝 y)
        (𝓝 (∑ s ∈ S.erase s₀,
          (Function.rightLim F s - Function.leftLim F s) * (sawtooth (y - s) : ℂ))) :=
      tendsto_finsetSum (S.erase s₀) fun s hs ↦ by
        have hsub_c : ContinuousAt (fun z : ℝ ↦ z - s) y := by fun_prop
        have hsaw_c : ContinuousAt (fun z : ℝ ↦ sawtooth (z - s)) y :=
          ContinuousAt.comp (g := sawtooth) (f := fun z : ℝ ↦ z - s)
            (continuousAt_sawtooth (hfract_sub_ne y s (Finset.mem_erase.mp hs).2
              (Finset.mem_erase.mp hs).1.symm)) hsub_c
        exact tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hsaw_c)
    have hjump_split : ∀ z : ℝ,
        jump z = (Function.rightLim F s₀ - Function.leftLim F s₀) * (sawtooth (z - s₀) : ℂ) +
          ∑ s ∈ S.erase s₀,
            (Function.rightLim F s - Function.leftLim F s) * (sawtooth (z - s) : ℂ) :=
      fun z ↦ by dsimp only [jump]; rw [← Finset.add_sum_erase S _ hyS]
    have hGy_eq : Fmid y - jump y = Fmid y -
        ∑ s ∈ S.erase s₀,
          (Function.rightLim F s - Function.leftLim F s) * (sawtooth (y - s) : ℂ) := by
      simp [hjump_split y, hsaw_sub y]
    refine continuousAt_iff_continuous_left'_right'.2 ⟨?_, ?_⟩
    · have hG_L : Tendsto (fun z ↦ Fmid z - jump z) (𝓝[<] y)
          (𝓝 (Function.leftLim F y -
            ((Function.rightLim F s₀ - Function.leftLim F s₀) * ((-1 / 2 : ℝ) : ℂ) +
              ∑ s ∈ S.erase s₀,
                (Function.rightLim F s - Function.leftLim F s) *
                  (sawtooth (y - s) : ℂ)))) :=
        (hFmid_L.sub ((tendsto_const_nhds.mul hsaw_L).add
          (hother_cont.mono_left nhdsWithin_le_nhds))).congr fun z ↦ by rw [hjump_split z]
      change Tendsto (fun z ↦ Fmid z - jump z) (𝓝[<] y) (𝓝 (Fmid y - jump y))
      rw [hGy_eq]
      convert hG_L using 2
      dsimp only [Fmid]; rw [hper_R_s0, hper_L_s0]; push_cast; ring
    · have hG_R : Tendsto (fun z ↦ Fmid z - jump z) (𝓝[>] y)
          (𝓝 (Function.rightLim F y -
            ((Function.rightLim F s₀ - Function.leftLim F s₀) * ((1 / 2 : ℝ) : ℂ) +
              ∑ s ∈ S.erase s₀,
                (Function.rightLim F s - Function.leftLim F s) *
                  (sawtooth (y - s) : ℂ)))) :=
        (hFmid_R.sub ((tendsto_const_nhds.mul hsaw_R).add
          (hother_cont.mono_left nhdsWithin_le_nhds))).congr fun z ↦ by rw [hjump_split z]
      change Tendsto (fun z ↦ Fmid z - jump z) (𝓝[>] y) (𝓝 (Fmid y - jump y))
      rw [hGy_eq]
      convert hG_R using 2
      dsimp only [Fmid]; rw [hper_R_s0, hper_L_s0]; push_cast; ring
  · obtain ⟨δ, hδ, hno⟩ := open_compl_fract_mem_finset (S := S) hyS
    have hFmid_cont : ContinuousAt Fmid y := (hcont y hyS).congr (by
      filter_upwards [Metric.ball_mem_nhds y hδ] with z hz
      exact (hFmid_eq_off z (hno z (by simpa [Real.dist_eq] using hz))).symm)
    have hjump_cont : Tendsto jump (𝓝 y) (𝓝 (jump y)) := tendsto_finsetSum S fun s hs ↦ by
      have hsub_c : ContinuousAt (fun z : ℝ ↦ z - s) y := by fun_prop
      have hsaw_c : ContinuousAt (fun z : ℝ ↦ sawtooth (z - s)) y :=
        ContinuousAt.comp (g := sawtooth) (f := fun z : ℝ ↦ z - s)
          (continuousAt_sawtooth (hfract_sub_ne y s hs (fun h ↦ hyS (h ▸ hs)))) hsub_c
      exact tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hsaw_c)
    exact hFmid_cont.sub hjump_cont

private lemma intervalIntegrable_sawtooth_sub (s : ℝ) :
    IntervalIntegrable (fun u : ℝ ↦ (sawtooth (u - s) : ℂ)) volume 0 1 := by
  have h1 : Measurable (fun u : ℝ ↦ sawtooth (u - s)) :=
    (Measurable.ite (measurableSet_eq_fun measurable_fract measurable_const)
      measurable_const (measurable_const.sub measurable_fract)).comp
      (measurable_id.sub measurable_const)
  refine (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
    (IntegrableOn.of_bound (by simp)
      (Complex.continuous_ofReal.measurable.comp h1).aestronglyMeasurable.restrict 1
      (ae_of_all _ fun u ↦ ?_))
  rw [Complex.norm_real, Real.norm_eq_abs, sawtooth_def]
  split_ifs
  · norm_num
  · rw [abs_le]; constructor <;> linarith [Int.fract_nonneg (u - s), Int.fract_lt_one (u - s)]

private lemma fourierCoeffOn_sawtooth_sub_mul_exp (s x : ℝ) (m : ℤ) :
    fourierCoeffOn zero_lt_one (fun u : ℝ ↦ (sawtooth (u - s) : ℂ)) m *
        Complex.exp (2 * (π : ℂ) * I * m * x) =
      fourierCoeffOn zero_lt_one (fun u : ℝ ↦ (sawtooth u : ℂ)) m *
        Complex.exp (2 * (π : ℂ) * I * m * (x - s)) := by
  have hper_s : Function.Periodic (fun u : ℝ ↦
      fourier (T := (1 : ℝ) - 0) (-m) (u : AddCircle ((1 : ℝ) - 0)) * (sawtooth (u - s) : ℂ))
      ((1 : ℝ) - 0) := fun u ↦ by
    have h1 : ((u + ((1 : ℝ) - 0) : ℝ) : AddCircle ((1 : ℝ) - 0)) =
        (u : AddCircle ((1 : ℝ) - 0)) := by simp
    dsimp only
    rw [h1, sub_zero, show u + 1 - s = (u - s) + 1 by ring, periodic_sawtooth (u - s)]
  have hshift : fourierCoeffOn zero_lt_one (fun u : ℝ ↦ (sawtooth (u - s) : ℂ)) m =
      Complex.exp (-2 * (π : ℂ) * I * m * s) *
        fourierCoeffOn zero_lt_one (fun u : ℝ ↦ (sawtooth u : ℂ)) m := by
    simp only [fourierCoeffOn_eq_integral, sub_zero, div_one, one_smul, smul_eq_mul]
    have hper_int := hper_s.intervalIntegral_add_eq s 0
    simp only [sub_zero, zero_add] at hper_int
    have hsub := intervalIntegral.integral_comp_sub_right (a := s) (b := s + 1)
      (fun u : ℝ ↦ fourier (T := (1 : ℝ) - 0) (-m) ((u + s : ℝ) : AddCircle ((1 : ℝ) - 0)) *
        (sawtooth u : ℂ)) s
    simp only [sub_self, add_sub_cancel_left] at hsub
    have hfun_eq : (fun u : ℝ ↦ fourier (T := (1 : ℝ) - 0) (-m) (u : AddCircle ((1 : ℝ) - 0)) *
        (sawtooth (u - s) : ℂ)) =
        fun u : ℝ ↦
          fourier (T := (1 : ℝ) - 0) (-m) (((u - s) + s : ℝ) : AddCircle ((1 : ℝ) - 0)) *
            (sawtooth (u - s) : ℂ) :=
      funext fun u ↦ by rw [sub_add_cancel]
    calc ∫ u in (0 : ℝ)..1,
          (fourier (T := (1 : ℝ) - 0) (-m) (u : AddCircle ((1 : ℝ) - 0)) : ℂ) *
            (sawtooth (u - s) : ℂ)
        = ∫ u in s..(s + 1),
            (fourier (T := (1 : ℝ) - 0) (-m) (u : AddCircle ((1 : ℝ) - 0)) : ℂ) *
              (sawtooth (u - s) : ℂ) := hper_int.symm
      _ = ∫ u in (0 : ℝ)..1,
            (fourier (T := (1 : ℝ) - 0) (-m) ((u + s : ℝ) : AddCircle ((1 : ℝ) - 0)) : ℂ) *
              (sawtooth u : ℂ) := by rw [hfun_eq]; exact hsub
      _ = Complex.exp (-2 * (π : ℂ) * I * m * s) *
            ∫ u in (0 : ℝ)..1,
              (fourier (T := (1 : ℝ) - 0) (-m) (u : AddCircle ((1 : ℝ) - 0)) : ℂ) *
                (sawtooth u : ℂ) := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun u _ ↦ ?_
          rw [fourier_coe_apply, fourier_coe_apply]
          simp only [sub_zero, ofReal_one, div_one, Int.cast_neg, ofReal_add]
          rw [← mul_assoc, ← Complex.exp_add]; congr 2; ring
  rw [hshift, mul_assoc, mul_left_comm, ← Complex.exp_add]; congr 2; ring

private lemma tendsto_symmSum_sawtoothJump (F : ℝ → ℂ) (S : Finset ℝ) (x : ℝ) :
    let jump : ℝ → ℂ := fun y ↦
      ∑ s ∈ S, (Function.rightLim F s - Function.leftLim F s) * (sawtooth (y - s) : ℂ)
    Tendsto (fun M : ℕ ↦ ∑ m ∈ Finset.Icc (-(M : ℤ)) M,
        fourierCoeffOn zero_lt_one jump m * Complex.exp (2 * (π : ℂ) * I * m * x))
      atTop (𝓝 (jump x)) := by
  intro jump
  have hj_coeff : ∀ m : ℤ, fourierCoeffOn zero_lt_one jump m =
      ∑ s ∈ S, (Function.rightLim F s - Function.leftLim F s) *
        fourierCoeffOn zero_lt_one (fun u : ℝ ↦ (sawtooth (u - s) : ℂ)) m := fun m ↦ by
    simp only [fourierCoeffOn_eq_integral, sub_zero, div_one, one_smul, smul_eq_mul, jump,
      Finset.mul_sum]
    have hfc : Continuous (fun u : ℝ ↦
        (fourier (T := (1 : ℝ) - 0) (-m) (u : AddCircle ((1 : ℝ) - 0)) : ℂ)) :=
      (fourier (T := (1 : ℝ) - 0) (-m)).continuous.comp (AddCircle.continuous_mk' _)
    have hsum_int : ∀ s ∈ S, IntervalIntegrable
        (fun u : ℝ ↦ (fourier (T := (1 : ℝ) - 0) (-m) (u : AddCircle ((1 : ℝ) - 0)) : ℂ) *
          ((Function.rightLim F s - Function.leftLim F s) * (sawtooth (u - s) : ℂ)))
        volume 0 1 := fun s _ ↦
      ((intervalIntegrable_sawtooth_sub s).const_mul _).continuousOn_mul hfc.continuousOn
    rw [intervalIntegral.integral_finsetSum hsum_int]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u _ ↦ by ring
  have hj_rew : (fun M : ℕ ↦ ∑ m ∈ Finset.Icc (-(M : ℤ)) M,
      fourierCoeffOn zero_lt_one jump m * Complex.exp (2 * (π : ℂ) * I * m * x)) =
      fun M : ℕ ↦ ∑ s ∈ S, (Function.rightLim F s - Function.leftLim F s) *
        (∑ m ∈ Finset.Icc (-(M : ℤ)) M,
          fourierCoeffOn zero_lt_one (fun u : ℝ ↦ (sawtooth u : ℂ)) m *
            Complex.exp (2 * (π : ℂ) * I * m * ((x - s : ℝ) : ℂ))) := by
    ext M; simp_rw [hj_coeff, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [mul_assoc, fourierCoeffOn_sawtooth_sub_mul_exp s x m, Complex.ofReal_sub]
  rw [hj_rew]
  exact tendsto_finsetSum S fun s _ ↦ tendsto_const_nhds.mul (tendsto_sum_sawtooth_fourier (x - s))

/-- **Dirichlet–Jordan Fourier inversion for piecewise-$C^1$ $1$-periodic functions**:
for a $1$-periodic function `F : ℝ → ℂ` with finite jump set `S ⊆ [0, 1)`, one-sided limits
everywhere, continuous and differentiable off `S + ℤ` with derivative `MemLp F' 2` on `(0, 1]`, the
symmetric Fourier partial sums converge at every `x : ℝ` to
`(Function.rightLim F x + Function.leftLim F x) / 2`. -/
theorem tendsto_symmSum_fourierCoeffOn_of_piecewiseC1
    {F F' : ℝ → ℂ} {S : Finset ℝ} (hper : Function.Periodic F 1)
    (hS : ∀ s ∈ S, s ∈ Set.Ico (0 : ℝ) 1)
    (hlimR : ∀ x : ℝ, ∃ L, Tendsto F (𝓝[>] x) (𝓝 L))
    (hlimL : ∀ x : ℝ, ∃ L, Tendsto F (𝓝[<] x) (𝓝 L))
    (hcont : ∀ x : ℝ, Int.fract x ∉ S → ContinuousAt F x)
    (hderiv : ∀ x : ℝ, Int.fract x ∉ S → HasDerivAt F (F' x) x)
    (hL2 : MemLp F' 2 (volume.restrict (Set.Ioc 0 1))) (x : ℝ) :
    Tendsto (fun M : ℕ ↦ ∑ m ∈ Finset.Icc (-(M : ℤ)) M,
        fourierCoeffOn zero_lt_one F m * Complex.exp (2 * (π : ℂ) * I * m * x))
      atTop (𝓝 ((Function.rightLim F x + Function.leftLim F x) / 2)) := by
  let Fmid : ℝ → ℂ := fun y ↦ (Function.rightLim F y + Function.leftLim F y) / 2
  let jump : ℝ → ℂ := fun y ↦
    ∑ s ∈ S, (Function.rightLim F s - Function.leftLim F s) * (sawtooth (y - s) : ℂ)
  let G : ℝ → ℂ := fun y ↦ Fmid y - jump y
  let G' : ℝ → ℂ := fun y ↦ F' y + ∑ s ∈ S, (Function.rightLim F s - Function.leftLim F s)
  have hper_G : Function.Periodic G 1 := fun y ↦ by
    have hR : Function.rightLim F (y + 1) = Function.rightLim F y :=
      periodic_rightLim_one hper hlimR y
    have hL : Function.leftLim F (y + 1) = Function.leftLim F y :=
      periodic_leftLim_one hper hlimL y
    have hj : jump (y + 1) = jump y := Finset.sum_congr rfl fun s _ ↦ by
      rw [show y + 1 - s = (y - s) + 1 by ring, periodic_sawtooth (y - s)]
    simp only [G, Fmid, hR, hL, hj]
  have hFmid_eq_off : ∀ y : ℝ, Int.fract y ∉ S → Fmid y = F y := fun y hy ↦ by
    have hc := hcont y hy
    simp only [Fmid, hc.continuousWithinAt.rightLim_eq, hc.continuousWithinAt.leftLim_eq]
    ring
  have hG_cont : Continuous G := continuous_sub_sawtoothJump hper hS hlimR hlimL hcont
  have hG_deriv : ∀ y ∈ Ioo (0 : ℝ) 1, y ∉ S → HasDerivAt G (G' y) y := by
    intro y hy hyS
    have hy_fr : Int.fract y = y := Int.fract_eq_self.mpr ⟨hy.1.le, hy.2⟩
    have hy_notS : Int.fract y ∉ S := by rwa [hy_fr]
    obtain ⟨δ, hδ, hno⟩ := open_compl_fract_mem_finset (S := S) hy_notS
    have hFmid_d : HasDerivAt Fmid (F' y) y := (hderiv y hy_notS).congr_of_eventuallyEq (by
      filter_upwards [Metric.ball_mem_nhds y hδ] with z hz
      exact hFmid_eq_off z (hno z (by simpa [Real.dist_eq] using hz)))
    have hjump_d :
        HasDerivAt jump (-∑ s ∈ S, (Function.rightLim F s - Function.leftLim F s)) y := by
      have hterm : ∀ s ∈ S, HasDerivAt
          (fun z : ℝ ↦ (Function.rightLim F s - Function.leftLim F s) * (sawtooth (z - s) : ℂ))
          (-(Function.rightLim F s - Function.leftLim F s)) y := fun s hs ↦ by
        have hfr_ne : Int.fract (y - s) ≠ 0 := fun hz ↦ hyS (by
          have hyz : y = s + (⌊y - s⌋ : ℤ) := by linarith [Int.fract_add_floor (y - s)]
          rwa [← hy_fr, hyz, Int.fract_add_intCast, Int.fract_eq_self.mpr (hS s hs)])
        have hd_real : HasDerivAt (fun z : ℝ ↦ sawtooth (z - s)) (-1) y := by
          have hd_sub : HasDerivAt (fun z : ℝ ↦ z - s) 1 y := (hasDerivAt_id y).sub_const s
          simpa [Function.comp_def] using (hasDerivAt_sawtooth hfr_ne).comp y hd_sub
        simpa using (hd_real.ofReal_comp).const_mul (Function.rightLim F s - Function.leftLim F s)
      simpa [Finset.sum_neg_distrib] using HasDerivAt.fun_sum hterm
    convert hFmid_d.sub hjump_d using 1; dsimp only [G']; ring
  have hG'L2 : MemLp G' 2 (volume.restrict (Ioc 0 1)) := hL2.add (memLp_const _)
  have hG'int : IntervalIntegrable G' volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr (hG'L2.integrable one_le_two)
  have hcoeff_G : ∀ m : ℤ, m ≠ 0 →
      fourierCoeffOn zero_lt_one G m =
        (2 * (π : ℂ) * I * m)⁻¹ * fourierCoeffOn zero_lt_one G' m := by
    intro m hm
    have hibp := integral_mul_fourier_neg_aux hm S.card zero_le_one (Finset.card_filter_le S _)
      hG_cont.continuousOn hG'int hG_deriv
    have hG10 : G 1 = G 0 := by simpa using hper_G 0
    have h10 : ((1 : ℝ) : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) := by
      simp [QuotientAddGroup.mk_zero]
    rw [hG10, h10, sub_self, zero_sub] at hibp
    rw [fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral, sub_zero, div_one, one_smul,
      one_smul]
    simp only [smul_eq_mul] at hibp ⊢
    conv_lhs => arg 1; ext y; rw [mul_comm]
    rw [hibp]
    have hm_ne : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
    have hpi_ne : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [show (fun x : ℝ ↦ G' x * ((-2 * (π : ℂ) * I * m)⁻¹ * fourier (-m) (x : UnitAddCircle))) =
        fun x : ℝ ↦ (-2 * (π : ℂ) * I * m)⁻¹ * (fourier (-m) (x : UnitAddCircle) * G' x) by
          ext; ring, intervalIntegral.integral_const_mul]
    field_simp [hm_ne, hpi_ne, I_ne_zero]
  have hsum_G : Summable (fourierCoeffOn zero_lt_one G) := by
    have hL2_sq := (hasSum_sq_fourierCoeffOn zero_lt_one hG'L2).summable
    have hinv_sq : Summable (fun m : ℤ ↦ ‖(2 * (π : ℂ) * I * m)⁻¹‖ ^ 2) := by
      refine ((Real.summable_abs_int_rpow one_lt_two).mul_left ((2 * π)⁻¹ ^ 2)).of_nonneg_of_le
        (fun _ ↦ sq_nonneg _) fun m ↦ ?_
      rcases eq_or_ne m 0 with rfl | hm
      · simp
      · rw [norm_inv, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_intCast,
          inv_pow, mul_pow, Real.rpow_neg (abs_nonneg _), Real.rpow_two, sq_abs, mul_inv,
          inv_pow]
    refine Summable.of_norm_bounded_eventually (g := fun m : ℤ ↦
        (‖(2 * (π : ℂ) * I * m)⁻¹‖ ^ 2 + ‖fourierCoeffOn zero_lt_one G' m‖ ^ 2) / 2)
      ((hinv_sq.add hL2_sq).div_const 2) ?_
    have hfin : {m : ℤ | ¬ m ≠ 0}.Finite := by simp
    filter_upwards [Filter.eventually_cofinite.2 hfin] with m hm
    rw [hcoeff_G m hm, norm_mul]
    linarith [two_mul_le_add_sq ‖(2 * (π : ℂ) * I * m)⁻¹‖ ‖fourierCoeffOn zero_lt_one G' m‖]
  let Gcirc : C(UnitAddCircle, ℂ) := ⟨hper_G.lift, continuous_coinduced_dom.mpr hG_cont⟩
  have hcoeff_Gcirc : ∀ m : ℤ, fourierCoeff Gcirc m = fourierCoeffOn zero_lt_one G m := fun m ↦ by
    rw [fourierCoeff_eq_intervalIntegral _ m 0, fourierCoeffOn_eq_integral]
    simp only [zero_add, sub_zero, div_one, one_smul]
    exact intervalIntegral.integral_congr fun y _ ↦ by simp [Gcirc, Function.Periodic.lift_coe]
  have hG_symm : Tendsto (fun M : ℕ ↦ ∑ m ∈ Finset.Icc (-(M : ℤ)) M,
      fourierCoeffOn zero_lt_one G m * Complex.exp (2 * (π : ℂ) * I * m * x)) atTop (𝓝 (G x)) := by
    refine tendsto_Icc_symmSum_of_hasSum ?_
    have hpt := has_pointwise_sum_fourier_series_of_summable
      (hsum_G.congr fun m ↦ (hcoeff_Gcirc m).symm) (x : UnitAddCircle)
    rw [show Gcirc (x : UnitAddCircle) = G x from Function.Periodic.lift_coe hper_G x] at hpt
    refine hpt.congr_fun fun m ↦ ?_
    rw [hcoeff_Gcirc m, smul_eq_mul, fourier_coe_apply]
    simp only [ofReal_one, div_one]
  have hj_symm : Tendsto (fun M : ℕ ↦ ∑ m ∈ Finset.Icc (-(M : ℤ)) M,
      fourierCoeffOn zero_lt_one jump m * Complex.exp (2 * (π : ℂ) * I * m * x))
      atTop (𝓝 (jump x)) :=
    tendsto_symmSum_sawtoothJump F S x
  have hFmid_ae : Fmid =ᵐ[volume.restrict (Ioc 0 1)] F := by
    have hfin : ({y : ℝ | Int.fract y ∈ S} ∩ Ioc 0 1).Finite :=
      (S.finite_toSet.insert 1).subset fun y hy ↦ by
        rcases eq_or_lt_of_le hy.2.2 with rfl | hy1'
        · exact Set.mem_insert 1 _
        · refine Set.mem_insert_of_mem _ ?_
          have hfr : Int.fract y = y := Int.fract_eq_self.mpr ⟨hy.2.1.le, hy1'⟩
          have hyS : Int.fract y ∈ S := hy.1
          rw [hfr] at hyS
          exact Finset.mem_coe.mpr hyS
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    have hcompl : ∀ᵐ y ∂volume, y ∉ {z : ℝ | Int.fract z ∈ S} ∩ Ioc 0 1 := by
      rw [ae_iff]
      have hset : {a : ℝ | ¬ a ∉ {z : ℝ | Int.fract z ∈ S} ∩ Ioc 0 1} =
          {z : ℝ | Int.fract z ∈ S} ∩ Ioc 0 1 := by ext a; simp
      rw [hset]
      exact hfin.measure_zero volume
    filter_upwards [hcompl] with y hy hyIoc
    exact hFmid_eq_off y fun hyS ↦ hy ⟨hyS, hyIoc⟩
  have hcoeff_eq : ∀ m : ℤ, fourierCoeffOn zero_lt_one F m =
      fourierCoeffOn zero_lt_one G m + fourierCoeffOn zero_lt_one jump m := fun m ↦ by
    have hjump_int : IntervalIntegrable jump volume 0 1 := by
      have h := IntervalIntegrable.sum S (f := fun s u ↦
        (Function.rightLim F s - Function.leftLim F s) * (sawtooth (u - s) : ℂ))
        fun s _ ↦ (intervalIntegrable_sawtooth_sub s).const_mul _
      change IntervalIntegrable (fun u ↦
        (∑ s ∈ S, fun u ↦ (Function.rightLim F s - Function.leftLim F s) *
          (sawtooth (u - s) : ℂ)) u) volume 0 1 at h
      simpa only [jump, Finset.sum_apply] using h
    rw [← fourierCoeffOn_congr_ae zero_lt_one hFmid_ae,
      show Fmid = fun y ↦ G y + jump y from funext fun y ↦ by simp [G],
      TauCeti.fourierCoeffOn_add zero_lt_one (hG_cont.intervalIntegrable 0 1) hjump_int]
  have hsplit_sum : (fun M : ℕ ↦ ∑ m ∈ Finset.Icc (-(M : ℤ)) M,
      fourierCoeffOn zero_lt_one F m * Complex.exp (2 * (π : ℂ) * I * m * x)) =
      fun M : ℕ ↦
        (∑ m ∈ Finset.Icc (-(M : ℤ)) M,
          fourierCoeffOn zero_lt_one G m * Complex.exp (2 * (π : ℂ) * I * m * x)) +
        (∑ m ∈ Finset.Icc (-(M : ℤ)) M,
          fourierCoeffOn zero_lt_one jump m * Complex.exp (2 * (π : ℂ) * I * m * x)) :=
    funext fun M ↦ by simp_rw [hcoeff_eq, add_mul, Finset.sum_add_distrib]
  rw [hsplit_sum]
  simpa [G, Fmid] using hG_symm.add hj_symm

/-- A function with finite one-sided limits everywhere on `ℝ` is bounded on every compact interval
`[a, b]`. -/
theorem bddAbove_norm_Icc_of_limits {f : ℝ → ℂ}
    (hlimR : ∀ x : ℝ, ∃ L, Tendsto f (𝓝[>] x) (𝓝 L))
    (hlimL : ∀ x : ℝ, ∃ L, Tendsto f (𝓝[<] x) (𝓝 L)) (a b : ℝ) :
    BddAbove ((fun x ↦ ‖f x‖) '' Icc a b) := by
  by_cases hab : a ≤ b
  · have hloc : ∀ x : ℝ, ∃ δ > 0, ∃ C : ℝ, ∀ y ∈ Metric.ball x δ, ‖f y‖ ≤ C := by
      intro x; obtain ⟨LR, hLR⟩ := hlimR x; obtain ⟨LL, hLL⟩ := hlimL x
      have hevR : ∀ᶠ y in 𝓝[>] x, ‖f y‖ ≤ ‖LR‖ + 1 := by
        filter_upwards [hLR (Metric.ball_mem_nhds LR one_pos)] with y hy
        have hlt : ‖f y - LR‖ < 1 := by simpa [Complex.dist_eq] using hy
        linarith [norm_sub_norm_le (f y) LR]
      have hevL : ∀ᶠ y in 𝓝[<] x, ‖f y‖ ≤ ‖LL‖ + 1 := by
        filter_upwards [hLL (Metric.ball_mem_nhds LL one_pos)] with y hy
        have hlt : ‖f y - LL‖ < 1 := by simpa [Complex.dist_eq] using hy
        linarith [norm_sub_norm_le (f y) LL]
      rw [Metric.nhdsWithin_basis_ball.eventually_iff] at hevR hevL
      obtain ⟨δR, hδR, hR⟩ := hevR; obtain ⟨δL, hδL, hL⟩ := hevL
      refine ⟨min δR δL, lt_min hδR hδL, max ‖f x‖ (max (‖LR‖ + 1) (‖LL‖ + 1)), fun y hy ↦ ?_⟩
      rcases lt_trichotomy y x with hyx | rfl | hyx
      · exact (hL ⟨Metric.mem_ball.2 ((Metric.mem_ball.1 hy).trans_le (min_le_right _ _)),
          hyx⟩).trans ((le_max_right _ _).trans (le_max_right _ _))
      · exact le_max_left _ _
      · exact (hR ⟨Metric.mem_ball.2 ((Metric.mem_ball.1 hy).trans_le (min_le_left _ _)),
          hyx⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
    choose δ hδ C hC using hloc
    obtain ⟨t, ht⟩ := isCompact_Icc.elim_nhds_subcover (fun x ↦ Metric.ball x (δ x))
      (fun x _ ↦ Metric.ball_mem_nhds x (hδ x))
    have ht_ne : t.Nonempty := by
      obtain ⟨x, hxt, _⟩ := mem_iUnion₂.mp (ht.2 (left_mem_Icc.2 hab)); exact ⟨x, hxt⟩
    refine ⟨t.sup' ht_ne C, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.mp (ht.2 hy)
    exact (hC x y hyx).trans (Finset.le_sup' C hxt)
  · rw [Icc_eq_empty hab]; simp

private lemma exists_summable_bound_add_int {f : ℝ → ℂ} {b : ℝ} (hb : 1 < b)
    (hf_bdd : ∀ c d : ℝ, BddAbove ((fun x ↦ ‖f x‖) '' Icc c d))
    (hf_decay : f =O[cocompact ℝ] (fun x : ℝ ↦ |x| ^ (-b))) (a₁ a₂ : ℝ) :
    ∃ g : ℤ → ℝ, Summable g ∧ ∀ x ∈ Icc a₁ a₂, ∀ k : ℤ, ‖f (x + k)‖ ≤ g k := by
  obtain ⟨C, hC_pos, hC⟩ := hf_decay.exists_pos
  rw [isBigOWith_iff, cocompact_eq_atBot_atTop, eventually_sup, eventually_atBot,
    eventually_atTop] at hC
  obtain ⟨⟨R₁, hR₁⟩, ⟨R₂, hR₂⟩⟩ := hC
  let R : ℝ := max 1 (max (-R₁) R₂)
  let A : ℝ := max |a₁| |a₂|
  let K₀ : ℕ := Nat.ceil (R + A + 1)
  have hK₀_ge : R + A + 1 ≤ (K₀ : ℝ) := Nat.le_ceil _
  obtain ⟨M, hM⟩ := hf_bdd (a₁ - 2 * K₀) (a₂ + 2 * K₀)
  let M₀ : ℝ := max M 0
  let g : ℤ → ℝ := fun k ↦
    if (k.natAbs : ℝ) < 2 * (K₀ : ℝ) then M₀ else (C * (2 : ℝ) ^ b) * |(k : ℝ)| ^ (-b)
  refine ⟨g, ?_, fun x hx k ↦ ?_⟩
  · have hfin : {k : ℤ | ¬ ¬ (k.natAbs : ℝ) < 2 * (K₀ : ℝ)}.Finite :=
      (Finset.Icc (-(2 * (K₀ : ℤ))) (2 * (K₀ : ℤ))).finite_toSet.subset fun k hk ↦ by
        have hk' : k.natAbs < 2 * K₀ := by exact_mod_cast (not_not.mp hk)
        rw [Finset.mem_coe, Finset.mem_Icc]; omega
    refine ((Real.summable_abs_int_rpow hb).mul_left (C * (2 : ℝ) ^ b)).congr_cofinite ?_
    filter_upwards [Filter.eventually_cofinite.2 hfin] with k hk
    have hk' : ¬ (k.natAbs : ℝ) < 2 * (K₀ : ℝ) := hk
    dsimp only [g]
    simp only [hk', ↓reduceIte]
  · dsimp only [g]; split_ifs with hk
    · have hk' : |(k : ℝ)| < 2 * (K₀ : ℝ) := by
        have hcast : ((k.natAbs : ℕ) : ℝ) = |(k : ℝ)| := by
          rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
        linarith
      have hxk : x + k ∈ Icc (a₁ - 2 * K₀) (a₂ + 2 * K₀) := by
        rcases abs_lt.mp hk' with ⟨hk1, hk2⟩; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      exact (hM (mem_image_of_mem _ hxk)).trans (le_max_left _ _)
    · have hk_ge : 2 * (K₀ : ℝ) ≤ |(k : ℝ)| := by
        have hcast : ((k.natAbs : ℕ) : ℝ) = |(k : ℝ)| := by
          rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
        linarith [not_lt.mp hk]
      have hR_pos : 1 ≤ R := le_max_left _ _
      have hA_nn : 0 ≤ A := le_trans (abs_nonneg a₁) (le_max_left _ _)
      have hx_le : |x| ≤ A := abs_le.2 ⟨by linarith [hx.1, neg_le_abs a₁, le_max_left |a₁| |a₂|],
        by linarith [hx.2, le_abs_self a₂, le_max_right |a₁| |a₂|]⟩
      have hxk_ge : |(k : ℝ)| / 2 ≤ |x + k| := by
        have htri : |(k : ℝ)| - |x| ≤ |x + k| := by
          have h := abs_sub_abs_le_abs_sub (k : ℝ) (-x)
          simpa [abs_neg, sub_neg_eq_add, add_comm] using h
        linarith
      have hR_le : R ≤ |x + k| := by linarith
      have hbound_x : ‖f (x + k)‖ ≤ C * |x + k| ^ (-b) := by
        rcases le_or_gt 0 (x + k) with hnn | hneg
        · rw [abs_of_nonneg hnn] at hR_le
          simpa [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)] using
            hR₂ (x + k) ((le_max_right (-R₁) R₂).trans ((le_max_right 1 _).trans hR_le))
        · rw [abs_of_neg hneg] at hR_le
          have h1 : -R₁ ≤ -(x + k) :=
            (le_max_left (-R₁) R₂).trans ((le_max_right 1 _).trans hR_le)
          simpa [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)] using
            hR₁ (x + k) (by linarith)
      have hrpow_le : |x + k| ^ (-b) ≤ (|(k : ℝ)| / 2) ^ (-b) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) hxk_ge (by linarith)
      have hrpow_eq : (|(k : ℝ)| / 2) ^ (-b) = (2 : ℝ) ^ b * |(k : ℝ)| ^ (-b) := by
        rw [div_eq_mul_inv, Real.mul_rpow (abs_nonneg _) (by positivity),
          Real.inv_rpow (by linarith), Real.rpow_neg two_pos.le, inv_inv]; ring
      calc ‖f (x + k)‖ ≤ C * |x + k| ^ (-b) := hbound_x
        _ ≤ C * ((|(k : ℝ)| / 2) ^ (-b)) := mul_le_mul_of_nonneg_left hrpow_le hC_pos.le
        _ = C * (2 : ℝ) ^ b * |(k : ℝ)| ^ (-b) := by rw [hrpow_eq]; ring

private lemma aestronglyMeasurable_of_continuousAt_compl_finset {f : ℝ → ℂ} {T : Finset ℝ}
    (hcont : ∀ x ∉ T, ContinuousAt f x) : AEStronglyMeasurable f volume := by
  have hc : ContinuousOn f (T : Set ℝ)ᶜ :=
    fun x hx ↦ (hcont x (by simpa using hx)).continuousWithinAt
  have hm_compl : AEStronglyMeasurable f (volume.restrict (T : Set ℝ)ᶜ) :=
    hc.aestronglyMeasurable T.finite_toSet.measurableSet.compl
  have hm_T : AEStronglyMeasurable f (volume.restrict (T : Set ℝ)) := by
    rw [Measure.restrict_eq_zero.2 (T.finite_toSet.measure_zero volume)]
    exact aestronglyMeasurable_zero_measure f
  have hadd := hm_T.add_measure hm_compl
  rwa [Measure.restrict_add_restrict_compl T.finite_toSet.measurableSet] at hadd

private lemma integrable_of_piecewise_rpow_decay {f : ℝ → ℂ} {T : Finset ℝ} {b : ℝ}
    (hb : 1 < b) (hcont : ∀ x ∉ T, ContinuousAt f x)
    (hf_bdd : ∀ c d : ℝ, BddAbove ((fun x ↦ ‖f x‖) '' Icc c d))
    (hf_decay : f =O[cocompact ℝ] (fun x : ℝ ↦ |x| ^ (-b))) :
    Integrable f volume := by
  have hmeas := aestronglyMeasurable_of_continuousAt_compl_finset hcont
  obtain ⟨C, _, hC⟩ := hf_decay.exists_pos
  rw [isBigOWith_iff, cocompact_eq_atBot_atTop, eventually_sup, eventually_atBot,
    eventually_atTop] at hC
  obtain ⟨⟨R₁, hR₁⟩, ⟨R₂, hR₂⟩⟩ := hC
  let R : ℝ := max 1 (max (-R₁) R₂)
  have hR_pos : 0 < R := lt_of_lt_of_le one_pos (le_max_left _ _)
  obtain ⟨M, hM⟩ := hf_bdd (-R) R
  have hint_mid : IntegrableOn f (Icc (-R) R) volume :=
    IntegrableOn.of_bound (by simp) hmeas.restrict (max M 0) (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      exact (hM (mem_image_of_mem _ hx)).trans (le_max_left _ _))
  have hint_top : IntegrableOn f (Ioi R) volume :=
    ((integrableOn_Ioi_rpow_of_lt (a := -b) (by linarith) hR_pos).const_mul C).mono'
      hmeas.restrict (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hx_pos : 0 < x := hR_pos.trans hx
        simpa [Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le _), abs_of_pos hx_pos] using
          hR₂ x ((le_max_right (-R₁) R₂).trans ((le_max_right 1 _).trans hx.le)))
  have hint_bot : IntegrableOn f (Iio (-R)) volume := by
    have hpre : Neg.neg ⁻¹' Ioi R = Iio (-R) := by
      ext x; simp [lt_neg]
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage
      (s := Ioi R) measurableSet_Ioi
    rw [hpre] at hmp
    have h_oi : Integrable (fun x : ℝ ↦ C * x ^ (-b)) (volume.restrict (Ioi R)) :=
      (integrableOn_Ioi_rpow_of_lt (a := -b) (by linarith) hR_pos).const_mul C
    refine (hmp.integrable_comp_of_integrable h_oi).mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Iio] with x hx
    have hx_neg : x < 0 := hx.trans (neg_lt_zero.mpr hR_pos)
    have hx_bot : x ≤ R₁ := by
      linarith [hx.le, neg_le_neg ((le_max_left (-R₁) R₂).trans (le_max_right 1 _))]
    simpa [Real.norm_of_nonneg (Real.rpow_nonneg (neg_pos.mpr hx_neg).le _),
      abs_of_neg hx_neg] using hR₁ x hx_bot
  have huniv : (Iio (-R) ∪ Icc (-R) R) ∪ Ioi R = univ := by
    ext x
    simp only [mem_union, mem_Iio, mem_Icc, mem_Ioi, mem_univ, iff_true]
    rcases lt_or_ge x (-R) with h1 | h1
    · exact Or.inl (Or.inl h1)
    · rcases le_or_gt x R with h2 | h2
      exacts [Or.inl (Or.inr ⟨h1, h2⟩), Or.inr h2]
  rw [← integrableOn_univ, ← huniv]
  exact (hint_bot.union hint_mid).union hint_top

/-- For any finite set `T : Finset ℝ` and `x : ℝ`, there exists `N₀ : ℕ` such that
`x + m ∉ T` for all integers `m` with `N₀ < |m|`. -/
theorem exists_nat_abs_lt_add_notMem (T : Finset ℝ) (x : ℝ) :
    ∃ N₀ : ℕ, ∀ m : ℤ, (N₀ : ℤ) < |m| → x + m ∉ T := by
  by_cases hT : T.Nonempty
  · let B : ℝ := T.sup' hT (fun t ↦ |t - x|)
    refine ⟨Nat.ceil B + 1, fun m hm hmem ↦ ?_⟩
    have hle : |x + m - x| ≤ B := Finset.le_sup' (fun t ↦ |t - x|) hmem
    rw [add_sub_cancel_left] at hle
    have h2 : ((Nat.ceil B + 1 : ℕ) : ℝ) < |(m : ℝ)| := by exact_mod_cast hm
    push_cast at h2; linarith [Nat.le_ceil B]
  · rw [Finset.not_nonempty_iff_eq_empty] at hT; exact ⟨0, fun m _ ↦ by simp [hT]⟩

private lemma hasDerivAt_tsum_add_int {f f' : ℝ → ℂ} {T : Finset ℝ} {b : ℝ} (hb : 1 < b)
    (hderiv : ∀ x : ℝ, x ∉ T → HasDerivAt f (f' x) x)
    (hcont' : ∀ x : ℝ, x ∉ T → ContinuousAt f' x)
    (hf_bdd : ∀ c d : ℝ, BddAbove ((fun y ↦ ‖f y‖) '' Icc c d))
    (hf'_bdd : ∀ c d : ℝ, BddAbove ((fun y ↦ ‖f' y‖) '' Icc c d))
    (hf_decay : f =O[cocompact ℝ] (fun x : ℝ ↦ |x| ^ (-b)))
    (hf'_decay : f' =O[cocompact ℝ] (fun x : ℝ ↦ |x| ^ (-b))) :
    let S : Finset ℝ := T.image Int.fract
    ∀ y : ℝ, Int.fract y ∉ S →
      HasDerivAt (fun z : ℝ ↦ ∑' k : ℤ, f (z + k)) (∑' k : ℤ, f' (y + k)) y := by
  intro S y hyS
  let P : ℝ → ℂ := fun z ↦ ∑' k : ℤ, f (z + k)
  let P' : ℝ → ℂ := fun z ↦ ∑' k : ℤ, f' (z + k)
  have hnotT : ∀ z : ℝ, Int.fract z ∉ S → ∀ k : ℤ, z + k ∉ T := fun z hzS k hkT ↦
    hzS (Finset.mem_image.mpr ⟨z + k, hkT, Int.fract_add_intCast z k⟩)
  obtain ⟨δ, hδ, hno⟩ := open_compl_fract_mem_finset (S := S) hyS
  let r : ℝ := δ / 2; have hr : 0 < r := half_pos hδ
  have hr_lt : r < δ := half_lt_self hδ
  obtain ⟨g', hg'_sum, hg'⟩ :=
    exists_summable_bound_add_int hb hf'_bdd hf'_decay (y - r) (y + r)
  obtain ⟨g, hg_sum, hg⟩ := exists_summable_bound_add_int hb hf_bdd hf_decay (y - r) (y + r)
  have hP'_contOn : ContinuousOn P' (Icc (y - r) (y + r)) := fun z hz ↦ by
    have hzS : Int.fract z ∉ S := hno z (by rw [abs_lt]; constructor <;> linarith [hz.1, hz.2])
    obtain ⟨g₂, hg₂_sum, hg₂⟩ := exists_summable_bound_add_int hb hf'_bdd hf'_decay (z - 1) (z + 1)
    refine (tendsto_tsum_of_dominated_convergence hg₂_sum (fun k ↦ ?_) ?_).mono_left
      nhdsWithin_le_nhds
    · have hadd : ContinuousAt (fun w : ℝ ↦ w + (k : ℝ)) z := by fun_prop
      exact ContinuousAt.comp (g := f') (f := fun w : ℝ ↦ w + (k : ℝ))
        (hcont' (z + k) (hnotT z hzS k)) hadd
    · filter_upwards [Icc_mem_nhds (sub_one_lt z) (lt_add_one z)] with w hw k
      exact hg₂ w hw k
  have hP'_contAt : ContinuousAt P' y :=
    hP'_contOn.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  have hswap_le : ∀ a b : ℝ, a ≤ b → uIcc a b ⊆ Icc (y - r) (y + r) →
      (∀ t ∈ uIcc a b, Int.fract t ∉ S) →
      ∫ t in a..b, P' t = ∑' k : ℤ, ∫ t in a..b, f' (t + k) := by
    intro a b hab hsub hball_of
    rw [intervalIntegral.integral_of_le hab]; simp_rw [intervalIntegral.integral_of_le hab]
    have hterm_int : ∀ k : ℤ, IntervalIntegrable (fun t : ℝ ↦ f' (t + k)) volume a b := fun k ↦
      ContinuousOn.intervalIntegrable fun t ht ↦ by
        have hadd : ContinuousAt (fun s : ℝ ↦ s + (k : ℝ)) t := by fun_prop
        exact (ContinuousAt.comp (g := f') (f := fun s : ℝ ↦ s + (k : ℝ))
          (hcont' (t + k) (hnotT t (hball_of t ht) k)) hadd).continuousWithinAt
    refine (MeasureTheory.integral_tsum_of_summable_integral_norm
      (fun k : ℤ ↦ (hterm_int k).1) ?_).symm
    refine (hg'_sum.mul_right (b - a)).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun k ↦ ?_
    have hle := setIntegral_mono_on (hterm_int k).1.norm (integrableOn_const (by simp))
      measurableSet_Ioc
      fun t ht ↦ hg' t (hsub (by rw [uIcc_of_le hab]; exact Ioc_subset_Icc_self ht)) k
    simpa [Real.volume_real_Ioc_of_le hab, smul_eq_mul, mul_comm] using hle
  have hP_eq_int : ∀ z ∈ Ioo (y - r) (y + r), P z - P y = ∫ t in y..z, P' t := fun z hz ↦ by
    have hsub : uIcc y z ⊆ Icc (y - r) (y + r) :=
      Set.uIcc_subset_Icc ⟨by linarith, by linarith⟩ ⟨hz.1.le, hz.2.le⟩
    have hball_of : ∀ t ∈ uIcc y z, Int.fract t ∉ S := fun t ht ↦
      hno t (by have := hsub ht; rw [abs_lt]; constructor <;> linarith [this.1, this.2])
    have hswap : ∫ t in y..z, P' t = ∑' k : ℤ, ∫ t in y..z, f' (t + k) := by
      rcases le_total y z with hyz | hzy
      · exact hswap_le y z hyz hsub hball_of
      · rw [intervalIntegral.integral_symm z y]
        have hneg : (∑' k : ℤ, ∫ t in y..z, f' (t + k)) =
            -(∑' k : ℤ, ∫ t in z..y, f' (t + k)) := by
          rw [← tsum_neg]
          exact tsum_congr fun k ↦ intervalIntegral.integral_symm z y
        rw [hneg, hswap_le z y hzy (uIcc_comm y z ▸ hsub)
          (fun t ht ↦ hball_of t (uIcc_comm y z ▸ ht))]
    rw [hswap]
    have hftc_k : ∀ k : ℤ, ∫ t in y..z, f' (t + k) = f (z + k) - f (y + k) := fun k ↦
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ f (t + k))
        (fun t ht ↦ by
          have hd_add : HasDerivAt (fun s : ℝ ↦ s + (k : ℝ)) 1 t :=
            (hasDerivAt_id t).add_const (k : ℝ)
          have hd_f : HasDerivAt f (f' (t + k)) (t + k) :=
            hderiv (t + k) (hnotT t (hball_of t ht) k)
          simpa [Function.comp_def] using hd_f.scomp t hd_add)
        (ContinuousOn.intervalIntegrable fun t ht ↦ by
          have hadd : ContinuousAt (fun s : ℝ ↦ s + (k : ℝ)) t := by fun_prop
          exact (ContinuousAt.comp (g := f') (f := fun s : ℝ ↦ s + (k : ℝ))
            (hcont' (t + k) (hnotT t (hball_of t ht) k)) hadd).continuousWithinAt)
    simp_rw [hftc_k]
    exact ((hg_sum.of_norm_bounded (fun k ↦ hg z ⟨hz.1.le, hz.2.le⟩ k)).tsum_sub
      (hg_sum.of_norm_bounded (fun k ↦ hg y ⟨by linarith, by linarith⟩ k))).symm
  have hP'_meas_nhds : StronglyMeasurableAtFilter P' (𝓝 y) volume :=
    (hP'_contOn.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo y
      (by constructor <;> linarith)
  have hftc := intervalIntegral.integral_hasDerivAt_right (a := y) (b := y)
    ((hP'_contOn.mono (Set.uIcc_subset_Icc ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩)).intervalIntegrable)
    hP'_meas_nhds hP'_contAt
  exact (hftc.const_add (P y)).congr_of_eventuallyEq (by
    filter_upwards [Ioo_mem_nhds (by linarith : y - r < y) (by linarith : y < y + r)] with z hz
    rw [← hP_eq_int z hz]; ring)

private lemma fourierCoeffOn_tsum_add_int {f : ℝ → ℂ} {T : Finset ℝ} {b : ℝ} (hb : 1 < b)
    (hcont : ∀ x : ℝ, x ∉ T → ContinuousAt f x)
    (hf_bdd : ∀ c d : ℝ, BddAbove ((fun y ↦ ‖f y‖) '' Icc c d))
    (hf_decay : f =O[cocompact ℝ] (fun x : ℝ ↦ |x| ^ (-b))) (m : ℤ) :
    fourierCoeffOn zero_lt_one (fun y : ℝ ↦ ∑' k : ℤ, f (y + k)) m = 𝓕 f m := by
  let P : ℝ → ℂ := fun y ↦ ∑' k : ℤ, f (y + k)
  let e : ℝ → ℂ := fun y ↦ fourier (-m) (y : UnitAddCircle)
  have he_norm : ∀ y : ℝ, ‖e y‖ = 1 := fun y ↦ by dsimp only [e]; exact Circle.norm_coe _
  have he_per : ∀ k : ℤ, ∀ y : ℝ, e (y + k) = e y := fun k y ↦ by
    have h1 : ((y + k : ℝ) : UnitAddCircle) = (y : UnitAddCircle) := by simp
    dsimp only [e]; rw [h1]
  obtain ⟨g, hg_sum, hg⟩ := exists_summable_bound_add_int hb hf_bdd hf_decay 0 1
  have hf_meas := aestronglyMeasurable_of_continuousAt_compl_finset hcont
  have he_meas : AEStronglyMeasurable e volume :=
    ((fourier (-m)).continuous.comp (AddCircle.continuous_mk' 1)).aestronglyMeasurable
  have hef_int : Integrable (fun y : ℝ ↦ e y * f y) volume :=
    (integrable_of_piecewise_rpow_decay hb hcont hf_bdd hf_decay).norm.mono'
      (he_meas.mul hf_meas) (ae_of_all _ fun y ↦ by rw [norm_mul, he_norm y, one_mul])
  have hk_int : ∀ k : ℤ, IntegrableOn (fun y : ℝ ↦ e y * f (y + k)) (Ioc 0 1) volume := fun k ↦
    IntegrableOn.of_bound (by simp)
      (he_meas.restrict.mul
        ((hf_meas.comp_quasiMeasurePreserving
          (measurePreserving_add_right volume (k : ℝ)).quasiMeasurePreserving).restrict))
      (g k) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
        rw [norm_mul, he_norm y, one_mul]; exact hg y (Ioc_subset_Icc_self hy) k)
  have hnorm_sum : Summable (fun k : ℤ ↦ ∫ y in Ioc (0 : ℝ) 1, ‖e y * f (y + k)‖) :=
    hg_sum.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun k ↦ by
      have hle := setIntegral_mono_on (hk_int k).norm (integrableOn_const (C := g k) (by simp))
        measurableSet_Ioc fun y hy ↦ by
          rw [norm_mul, he_norm y, one_mul]; exact hg y (Ioc_subset_Icc_self hy) k
      simpa [Real.volume_real_Ioc_of_le zero_le_one] using hle
  have hP_tsum : (fun y : ℝ ↦ fourier (-m) (y : UnitAddCircle) • P y) =
      fun y ↦ ∑' k : ℤ, (e y * f (y + k)) :=
    funext fun y ↦ by simp only [e, smul_eq_mul, P, tsum_mul_left]
  rw [fourierCoeffOn_eq_integral, sub_zero, div_one, one_smul,
    intervalIntegral.integral_of_le zero_le_one, hP_tsum,
    ← MeasureTheory.integral_tsum_of_summable_integral_norm hk_int hnorm_sum]
  have hterm_eq : ∀ k : ℤ, (∫ y in Ioc (0 : ℝ) 1, e y * f (y + k)) =
      ∫ y in (0 : ℝ)..1, (fun z : ℝ ↦ e z * f z) (y + k) := fun k ↦ by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    exact intervalIntegral.integral_congr fun y _ ↦ by dsimp only; rw [he_per k y]
  simp_rw [hterm_eq]
  rw [hef_int.hasSum_intervalIntegral_comp_add_int.tsum_eq, Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp only [e, fourier_coe_apply, ofReal_one, div_one, Int.cast_neg, smul_eq_mul]
  congr 2; push_cast; ring

/-- **Piecewise-$C^1$ Poisson summation formula**:
for `f : ℝ → ℂ` with finite jump set `T : Finset ℝ`, one-sided limits everywhere, continuous and
differentiable off `T` with derivative `f'` continuous off `T` and bounded on compact sets, and
`O(|x| ^ (-b))` decay (`1 < b`) for both `f` and `f'`, the symmetric Fourier partial sums
converge at every `x : ℝ` to the jump-averaged periodization. -/
theorem tendsto_symmSum_fourier_of_piecewiseC1
    {f f' : ℝ → ℂ} {T : Finset ℝ} {b : ℝ} (hb : 1 < b)
    (hlimR : ∀ x : ℝ, ∃ L, Tendsto f (𝓝[>] x) (𝓝 L))
    (hlimL : ∀ x : ℝ, ∃ L, Tendsto f (𝓝[<] x) (𝓝 L))
    (hcont : ∀ x : ℝ, x ∉ T → ContinuousAt f x)
    (hderiv : ∀ x : ℝ, x ∉ T → HasDerivAt f (f' x) x)
    (hcont' : ∀ x : ℝ, x ∉ T → ContinuousAt f' x)
    (hf_decay : f =O[cocompact ℝ] (fun x : ℝ ↦ |x| ^ (-b)))
    (hf'_decay : f' =O[cocompact ℝ] (fun x : ℝ ↦ |x| ^ (-b)))
    (hf'_bdd : ∀ K : Set ℝ, IsCompact K → BddAbove ((fun x ↦ ‖f' x‖) '' K))
    (x : ℝ) {N₀ : ℕ} (hN₀ : ∀ m : ℤ, (N₀ : ℤ) < |m| → x + m ∉ T) :
    Tendsto (fun M : ℕ ↦ ∑ m ∈ Finset.Icc (-(M : ℤ)) M,
        𝓕 f m * Complex.exp (2 * (π : ℂ) * I * m * x))
      atTop
      (𝓝 ((∑ m ∈ Finset.Icc (-(N₀ : ℤ)) N₀,
          (Function.rightLim f (x + m) + Function.leftLim f (x + m)) / 2) +
        ∑' m : {m : ℤ // (N₀ : ℤ) < |m|}, f (x + m.1))) := by
  have hf_bdd := bddAbove_norm_Icc_of_limits hlimR hlimL
  have hf'_bdd_Icc : ∀ c d : ℝ, BddAbove ((fun y ↦ ‖f' y‖) '' Icc c d) := fun c d ↦
    hf'_bdd (Icc c d) isCompact_Icc
  let P : ℝ → ℂ := fun y ↦ ∑' k : ℤ, f (y + k)
  let P' : ℝ → ℂ := fun y ↦ ∑' k : ℤ, f' (y + k)
  let S : Finset ℝ := T.image Int.fract
  have hS : ∀ s ∈ S, s ∈ Set.Ico (0 : ℝ) 1 := fun s hs ↦ by
    rcases Finset.mem_image.mp hs with ⟨t, _, rfl⟩; exact ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
  have hper : Function.Periodic P 1 := fun y ↦ by
    dsimp only [P]
    rw [show (fun k : ℤ ↦ f ((y + 1) + k)) = fun k : ℤ ↦ f (y + ((k + 1 : ℤ) : ℝ)) from
      funext fun k ↦ by congr 1; push_cast; ring]
    exact (Equiv.addRight (1 : ℤ)).tsum_eq (fun k : ℤ ↦ f (y + (k : ℝ)))
  have hnotT : ∀ y : ℝ, Int.fract y ∉ S → ∀ k : ℤ, y + k ∉ T := fun y hyS k hkT ↦
    hyS (Finset.mem_image.mpr ⟨y + k, hkT, Int.fract_add_intCast y k⟩)
  have hP_limits : ∀ y : ℝ,
      Tendsto P (𝓝[>] y) (𝓝 (∑' k : ℤ, Function.rightLim f (y + k))) ∧
      Tendsto P (𝓝[<] y) (𝓝 (∑' k : ℤ, Function.leftLim f (y + k))) := by
    intro y
    obtain ⟨g, hg_sum, hg⟩ := exists_summable_bound_add_int hb hf_bdd hf_decay (y - 1) (y + 1)
    refine ⟨tendsto_tsum_of_dominated_convergence hg_sum (fun k ↦ ?_) ?_,
      tendsto_tsum_of_dominated_convergence hg_sum (fun k ↦ ?_) ?_⟩
    · obtain ⟨LR, hLR⟩ := hlimR (y + k)
      rw [rightLim_eq_of_tendsto hLR]; exact hLR.comp (tendsto_add_const_nhdsGT y k)
    · filter_upwards
        [inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds (lt_add_one y)))]
        with z hz k using hg z ⟨by linarith [mem_Ioi.mp hz.1], (mem_Iio.mp hz.2).le⟩ k
    · obtain ⟨LL, hLL⟩ := hlimL (y + k)
      rw [leftLim_eq_of_tendsto hLL]; exact hLL.comp (tendsto_add_const_nhdsLT y k)
    · filter_upwards
        [inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds (sub_one_lt y))) self_mem_nhdsWithin]
        with z hz k using hg z ⟨(mem_Ioi.mp hz.1).le, by linarith [mem_Iio.mp hz.2]⟩ k
  have hP_cont : ∀ y : ℝ, Int.fract y ∉ S → ContinuousAt P y := fun y hyS ↦ by
    obtain ⟨g, hg_sum, hg⟩ := exists_summable_bound_add_int hb hf_bdd hf_decay (y - 1) (y + 1)
    refine tendsto_tsum_of_dominated_convergence hg_sum (fun k ↦ ?_) ?_
    · have hadd : ContinuousAt (fun z : ℝ ↦ z + (k : ℝ)) y := by fun_prop
      exact ContinuousAt.comp (g := f) (f := fun z : ℝ ↦ z + (k : ℝ))
        (hcont (y + k) (hnotT y hyS k)) hadd
    · filter_upwards [Icc_mem_nhds (sub_one_lt y) (lt_add_one y)] with z hz k
      exact hg z hz k
  have hP_deriv : ∀ y : ℝ, Int.fract y ∉ S → HasDerivAt P (P' y) y :=
    hasDerivAt_tsum_add_int hb hderiv hcont' hf_bdd hf'_bdd_Icc hf_decay hf'_decay
  have hP'L2 : MemLp P' 2 (volume.restrict (Ioc 0 1)) := by
    obtain ⟨g', hg'_sum, hg'⟩ := exists_summable_bound_add_int hb hf'_bdd_Icc hf'_decay 0 1
    have hf'_meas := aestronglyMeasurable_of_continuousAt_compl_finset hcont'
    have hP'_meas : AEStronglyMeasurable P' (volume.restrict (Ioc 0 1)) := by
      refine aestronglyMeasurable_of_tendsto_ae (u := atTop)
        (f := fun M : ℕ ↦ fun y : ℝ ↦ ∑ k ∈ Finset.Icc (-(M : ℤ)) M, f' (y + (k : ℝ))) ?_ ?_
      · intro M
        refine Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦ ?_
        exact (hf'_meas.comp_quasiMeasurePreserving
          (measurePreserving_add_right volume (k : ℝ)).quasiMeasurePreserving).restrict
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
        exact tendsto_Icc_symmSum_of_hasSum
          (hg'_sum.of_norm_bounded (fun k ↦ hg' y (Ioc_subset_Icc_self hy) k)).hasSum
    refine MemLp.of_bound hP'_meas (∑' k : ℤ, g' k) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    have hsum_y : Summable (fun k : ℤ ↦ f' (y + k)) :=
      hg'_sum.of_norm_bounded (fun k ↦ hg' y (Ioc_subset_Icc_self hy) k)
    exact (norm_tsum_le_tsum_norm hsum_y.norm).trans
      (hsum_y.norm.tsum_le_tsum (fun k ↦ hg' y (Ioc_subset_Icc_self hy) k) hg'_sum)
  have hinv := tendsto_symmSum_fourierCoeffOn_of_piecewiseC1 hper hS
    (fun y ↦ ⟨_, (hP_limits y).1⟩) (fun y ↦ ⟨_, (hP_limits y).2⟩) hP_cont hP_deriv hP'L2 x
  have hcoeff_P : ∀ m : ℤ, fourierCoeffOn zero_lt_one P m = 𝓕 f m :=
    fourierCoeffOn_tsum_add_int hb hcont hf_bdd hf_decay
  have hRHS_eq : (Function.rightLim P x + Function.leftLim P x) / 2 =
      (∑ m ∈ Finset.Icc (-(N₀ : ℤ)) N₀,
          (Function.rightLim f (x + m) + Function.leftLim f (x + m)) / 2) +
        ∑' m : {m : ℤ // (N₀ : ℤ) < |m|}, f (x + m.1) := by
    rw [rightLim_eq_of_tendsto (hP_limits x).1, leftLim_eq_of_tendsto (hP_limits x).2]
    obtain ⟨g, hg_sum, hg⟩ := exists_summable_bound_add_int hb hf_bdd hf_decay x x
    have hf_sum : Summable (fun m : ℤ ↦ f (x + m)) :=
      hg_sum.of_norm_bounded (fun m ↦ hg x (left_mem_Icc.mpr le_rfl) m)
    have hfin_compl : ∀ᶠ m : ℤ in cofinite, (N₀ : ℤ) < |m| := Filter.eventually_cofinite.2
      ((Finset.Icc (-(N₀ : ℤ)) N₀).finite_toSet.subset fun m hm ↦ by
        rw [Finset.mem_coe, Finset.mem_Icc]
        simp only [Set.mem_ofPred_eq, not_lt] at hm
        have hm2 := abs_le.mp hm
        exact ⟨hm2.1, hm2.2⟩)
    have hR_sum : Summable (fun m : ℤ ↦ Function.rightLim f (x + m)) :=
      hf_sum.congr_cofinite (hfin_compl.mono fun m hm ↦
        ((hcont (x + m) (hN₀ m hm)).continuousWithinAt.rightLim_eq).symm)
    have hL_sum : Summable (fun m : ℤ ↦ Function.leftLim f (x + m)) :=
      hf_sum.congr_cofinite (hfin_compl.mono fun m hm ↦
        ((hcont (x + m) (hN₀ m hm)).continuousWithinAt.leftLim_eq).symm)
    have havg_sum :
        Summable (fun m : ℤ ↦ (Function.rightLim f (x + m) + Function.leftLim f (x + m)) / 2) :=
      (hR_sum.add hL_sum).div_const 2
    rw [← hR_sum.tsum_add hL_sum, ← tsum_div_const,
      ← havg_sum.sum_add_tsum_compl (s := Finset.Icc (-(N₀ : ℤ)) N₀)]
    congr 1
    let e_sub : {m : ℤ // m ∉ (Finset.Icc (-(N₀ : ℤ)) N₀ : Set ℤ)} ≃
        {m : ℤ // (N₀ : ℤ) < |m|} :=
      ⟨fun m ↦ ⟨m.1, by
          have hm := m.2
          simp only [Finset.mem_coe, Finset.mem_Icc, not_and, not_le] at hm
          by_cases hneg : -(N₀ : ℤ) ≤ m.1
          · exact lt_of_lt_of_le (hm hneg) (le_abs_self m.1)
          · push Not at hneg
            exact lt_of_lt_of_le (by omega) (neg_le_abs m.1)⟩,
       fun m ↦ ⟨m.1, by
          have hm := m.2
          simp only [Finset.mem_coe, Finset.mem_Icc]
          intro ⟨h1, h2⟩
          have hle : |m.1| ≤ (N₀ : ℤ) := abs_le.mpr ⟨h1, h2⟩
          omega⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩
    have he_tsum := e_sub.tsum_eq (fun m : {m : ℤ // (N₀ : ℤ) < |m|} ↦
      (Function.rightLim f (x + m.1) + Function.leftLim f (x + m.1)) / 2)
    change ∑' (c : {m : ℤ // m ∉ (Finset.Icc (-(N₀ : ℤ)) N₀ : Set ℤ)}),
        (Function.rightLim f (x + (e_sub c).1) + Function.leftLim f (x + (e_sub c).1)) / 2 = _
    rw [he_tsum]
    refine tsum_congr fun m ↦ ?_
    have hc := hcont (x + m.1) (hN₀ m.1 m.2)
    simp [hc.continuousWithinAt.rightLim_eq, hc.continuousWithinAt.leftLim_eq]
  simp_rw [hcoeff_P] at hinv; rwa [hRHS_eq] at hinv

end PiecewiseC1Fourier

end Real
