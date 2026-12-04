module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Discrete and Continuous Fourier Multipliers on $\mathbb{Z}^d$ and $\mathbb{R}^d$

This module defines the discrete Fourier transform `discFourier`, discrete Fourier multiplier
`discMult`, continuous Fourier transform/multiplier `contFourier`, `contFourierInv`, `contMult`,
and $Q^{-1}$-periodization `periodize` on $\mathbb{Z}^d$ and $\mathbb{R}^d$, together with
linearity, shift-average evaluation, $\ell^2$ Plancherel bounds (scalar and Hilbert-valued), and
multiplier composition.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology BigOperators

namespace MeasureTheory.IonescuWainger

@[expose] public section

/-! ### 1. Core Definitions -/

/-- The unit half-open cube $[0, 1)^d \subseteq \mathbb{R}^d$. -/
def unitCube (d : ℕ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun _ : Fin d ↦ Set.Ico (0 : ℝ) 1

/-- The symmetric closed cube $[-r, r]^d \subseteq \mathbb{R}^d$. -/
def symmCube (d : ℕ) (r : ℝ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (-r) r

/-- The discrete Fourier transform
$\hat{f}(\xi) = \sum_{n \in \mathbb{Z}^d} f(n) e(-n \cdot \xi)$. -/
noncomputable def discFourier {d : ℕ} (f : (Fin d → ℤ) → ℂ) (ξ : Fin d → ℝ) : ℂ :=
  ∑' n : Fin d → ℤ,
    f n * Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ))

/-- The discrete Fourier multiplier operator $(T_m f)(n) = \int_{[0, 1)^d} m(\xi) \hat{f}(\xi)
e(n \cdot \xi)\,d\xi$. -/
noncomputable def discMult {d : ℕ} (m : (Fin d → ℝ) → ℂ) (f : (Fin d → ℤ) → ℂ)
    (n : Fin d → ℤ) : ℂ :=
  ∫ ξ in unitCube d,
    m ξ * discFourier f ξ *
      Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ))

/-- The continuous Fourier transform on $\mathbb{R}^d = \mathrm{Fin}\,d \to \mathbb{R}$. -/
noncomputable def contFourier {d : ℕ} (f : (Fin d → ℝ) → ℂ) (ξ : Fin d → ℝ) : ℂ :=
  ∫ x : Fin d → ℝ,
    f x * Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))

/-- The continuous inverse Fourier transform on $\mathbb{R}^d = \mathrm{Fin}\,d \to \mathbb{R}$. -/
noncomputable def contFourierInv {d : ℕ} (g : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  ∫ ξ : Fin d → ℝ,
    g ξ * Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))

/-- The continuous Fourier multiplier $T_m^{\mathrm{cont}} f(x) = \int m(\xi) \hat{f}(\xi)
e(x \cdot \xi)\,d\xi$. -/
noncomputable def contMult {d : ℕ} (m : (Fin d → ℝ) → ℂ) (f : (Fin d → ℝ) → ℂ)
    (x : Fin d → ℝ) : ℂ :=
  contFourierInv (fun ξ ↦ m ξ * contFourier f ξ) x

/-- The $Q^{-1}$-periodization $\sum_{\ell \in \mathbb{Z}^d} m(\xi - \ell / Q)$ of a symbol on
$\mathbb{R}^d$. -/
noncomputable def periodize {d : ℕ} (Q : ℕ) (m : (Fin d → ℝ) → ℂ) (ξ : Fin d → ℝ) : ℂ :=
  ∑' ℓ : Fin d → ℤ, m fun i ↦ ξ i - (ℓ i : ℝ) / (Q : ℝ)

@[simp]
theorem discFourier_zero {d : ℕ} (ξ : Fin d → ℝ) : discFourier (0 : (Fin d → ℤ) → ℂ) ξ = 0 := by
  simp [discFourier]

@[simp]
theorem discMult_zero_right {d : ℕ} (m : (Fin d → ℝ) → ℂ) (n : Fin d → ℤ) :
    discMult m (0 : (Fin d → ℤ) → ℂ) n = 0 := by
  simp [discMult]

@[simp]
theorem discMult_zero_left {d : ℕ} (f : (Fin d → ℤ) → ℂ) (n : Fin d → ℤ) :
    discMult (0 : (Fin d → ℝ) → ℂ) f n = 0 := by
  simp [discMult]

@[simp]
theorem periodize_zero {d : ℕ} (Q : ℕ) (ξ : Fin d → ℝ) :
    periodize Q (0 : (Fin d → ℝ) → ℂ) ξ = 0 := by
  simp [periodize]

end

/-! ### 2. Basic Properties of `discFourier` and `discMult` -/

section DiscreteFourierBasics

private lemma norm_exp_phase {d : ℕ} (s : ℝ) (u v : Fin d → ℝ) :
    ‖Complex.exp ((s : ℂ) * Complex.I * ∑ i : Fin d, (u i : ℂ) * (v i : ℂ))‖ = 1 := by
  have hre : ((s : ℂ) * Complex.I * ∑ i : Fin d, (u i : ℂ) * (v i : ℂ)).re = 0 := by
    have hsum : (∑ i : Fin d, (u i : ℂ) * (v i : ℂ)) = ((∑ i : Fin d, u i * v i : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hsum]
    have hmul : (s : ℂ) * Complex.I * ((∑ i : Fin d, u i * v i : ℝ) : ℂ) =
        ((s * ∑ i : Fin d, u i * v i : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hmul, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
  rw [Complex.norm_exp, hre, Real.exp_zero]

private lemma norm_exp_two_pi_I_sum {d : ℕ} (u v : Fin d → ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (u i : ℂ) * (v i : ℂ))‖ = 1 := by
  simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using norm_exp_phase (2 * Real.pi) u v

private lemma norm_exp_neg_two_pi_I_sum {d : ℕ} (u v : Fin d → ℝ) :
    ‖Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (u i : ℂ) * (v i : ℂ))‖ = 1 := by
  have h := norm_exp_phase (-2 * Real.pi) u v
  simpa [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat] using h

private lemma norm_exp_two_pi_I_int {d : ℕ} (k : Fin d → ℤ) (ξ : Fin d → ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (k i : ℂ) * (ξ i : ℂ))‖ = 1 := by
  simpa only [Complex.ofReal_intCast] using norm_exp_two_pi_I_sum (fun i ↦ (k i : ℝ)) ξ

private lemma norm_exp_neg_two_pi_I_int {d : ℕ} (k : Fin d → ℤ) (ξ : Fin d → ℝ) :
    ‖Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (k i : ℂ) * (ξ i : ℂ))‖ = 1 := by
  simpa only [Complex.ofReal_intCast] using norm_exp_neg_two_pi_I_sum (fun i ↦ (k i : ℝ)) ξ

public theorem measurableSet_unitCube (d : ℕ) : MeasurableSet (unitCube d) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico

public theorem volume_unitCube (d : ℕ) : volume (unitCube d) = 1 := by
  simp [unitCube, volume_pi, Measure.pi_pi, Real.volume_Ico]

public theorem discFourier_eq_sum {d : ℕ} {f : (Fin d → ℤ) → ℂ} {S : Finset (Fin d → ℤ)}
    (hS : Function.support f ⊆ (S : Set (Fin d → ℤ))) (ξ : Fin d → ℝ) :
    discFourier f ξ = ∑ n ∈ S,
      f n * Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ)) := by
  refine tsum_eq_sum fun n hn ↦ ?_
  have h0 : f n = 0 := Function.notMem_support.mp fun h ↦ hn (hS h)
  simp [h0]

public theorem continuous_discFourier_of_finite_support {d : ℕ} {f : (Fin d → ℤ) → ℂ}
    (hf : (Function.support f).Finite) : Continuous (discFourier f) := by
  have hEq : discFourier f = fun ξ ↦ ∑ n ∈ hf.toFinset,
      f n * Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ)) := by
    ext ξ
    exact discFourier_eq_sum (fun x hx ↦ hf.mem_toFinset.mpr hx) ξ
  rw [hEq]
  fun_prop

public theorem discFourier_periodic {d : ℕ} (f : (Fin d → ℤ) → ℂ) (ξ : Fin d → ℝ)
    (k : Fin d → ℤ) :
    discFourier f (fun i ↦ ξ i + (k i : ℝ)) = discFourier f ξ := by
  unfold discFourier
  refine tsum_congr fun n ↦ ?_
  congr 1
  have harg : -2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * ((ξ i + (k i : ℝ) : ℝ) : ℂ) =
      (-2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ)) +
      ((-∑ i : Fin d, n i * k i : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    simp only [mul_add, Finset.sum_add_distrib]
    congr 1
    simp only [neg_mul, Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun i _ ↦ by ring)
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma integral_Ico_exp_two_pi_I_int (k : ℤ) :
    ∫ t in Set.Ico (0 : ℝ) 1, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) =
      if k = 0 then 1 else 0 := by
  rw [MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  by_cases hk : k = 0
  · subst hk
    simp
  · simp only [hk, ↓reduceIte]
    have hc : (2 * Real.pi * Complex.I * (k : ℂ)) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero) ?_
      · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      · exact Int.cast_ne_zero.mpr hk
    have hEq : (fun t : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))) =
        fun t : ℝ ↦ Complex.exp ((2 * Real.pi * Complex.I * (k : ℂ)) * t) := rfl
    rw [hEq, integral_exp_mul_complex hc]
    have h1 : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (1 : ℝ)) = 1 := by
      have : 2 * Real.pi * Complex.I * (k : ℂ) * (1 : ℝ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    rw [h1]
    simp

public theorem integral_unitCube_exp_two_pi_I {d : ℕ} (k : Fin d → ℤ) :
    ∫ ξ in unitCube d,
      Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (k i : ℂ) * (ξ i : ℂ)) =
      if k = 0 then 1 else 0 := by
  have hprod : (fun ξ : Fin d → ℝ ↦
      Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (k i : ℂ) * (ξ i : ℂ))) =
      fun ξ ↦ ∏ i : Fin d, Complex.exp (2 * Real.pi * Complex.I * (k i : ℂ) * (ξ i : ℂ)) := by
    ext ξ
    rw [Finset.mul_sum, Complex.exp_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    ring_nf
  rw [hprod, unitCube, volume_pi, Measure.restrict_pi_pi]
  have hfub := MeasureTheory.integral_fintype_prod_eq_prod
    (μ := fun _ : Fin d ↦ (volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1))
    (f := fun (i : Fin d) (t : ℝ) ↦ Complex.exp (2 * Real.pi * Complex.I * (k i : ℂ) * (t : ℂ)))
  rw [hfub]
  simp_rw [integral_Ico_exp_two_pi_I_int]
  by_cases hk : k = 0
  · subst hk
    simp
  · simp only [hk, ↓reduceIte]
    have hex : ∃ i : Fin d, k i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hk (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

public theorem discMult_add {d : ℕ} {m : (Fin d → ℝ) → ℂ} {f g : (Fin d → ℤ) → ℂ}
    (hm : AEStronglyMeasurable m (volume.restrict (unitCube d)))
    (hmb : ∃ C : ℝ, ∀ᵐ ξ ∂(volume.restrict (unitCube d)), ‖m ξ‖ ≤ C)
    (hf : (Function.support f).Finite) (hg : (Function.support g).Finite) (n : Fin d → ℤ) :
    discMult m (f + g) n = discMult m f n + discMult m g n := by
  have hFadd : ∀ ξ, discFourier (f + g) ξ = discFourier f ξ + discFourier g ξ := fun ξ ↦ by
    have hS : Function.support f ⊆ ((hf.union hg).toFinset : Set (Fin d → ℤ)) :=
      fun x hx ↦ (hf.union hg).mem_toFinset.mpr (Or.inl hx)
    have hSg : Function.support g ⊆ ((hf.union hg).toFinset : Set (Fin d → ℤ)) :=
      fun x hx ↦ (hf.union hg).mem_toFinset.mpr (Or.inr hx)
    have hSfg : Function.support (f + g) ⊆ ((hf.union hg).toFinset : Set (Fin d → ℤ)) :=
      fun x hx ↦ (hf.union hg).mem_toFinset.mpr (by
        by_contra hnot
        simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hnot
        exact hx (by simp [hnot.1, hnot.2]))
    rw [discFourier_eq_sum hSfg, discFourier_eq_sum hS, discFourier_eq_sum hSg,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by simp [add_mul]
  obtain ⟨C, hC⟩ := hmb
  have hint : ∀ h : (Fin d → ℤ) → ℂ, (Function.support h).Finite →
      IntegrableOn (fun ξ ↦ m ξ * discFourier h ξ *
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ)))
        (unitCube d) volume := fun h hh ↦ by
    have hcontF : Continuous (discFourier h) := continuous_discFourier_of_finite_support hh
    have hcontE : Continuous fun ξ : Fin d → ℝ ↦
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ)) := by
      fun_prop
    have hB : ∃ M : ℝ, ∀ ξ, ‖discFourier h ξ‖ ≤ M := by
      refine ⟨∑ k ∈ hh.toFinset, ‖h k‖, fun ξ ↦ ?_⟩
      rw [discFourier_eq_sum (fun x hx ↦ hh.mem_toFinset.mpr hx)]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [norm_mul, norm_exp_neg_two_pi_I_int k ξ, mul_one]
    obtain ⟨M, hM⟩ := hB
    have hmeas : AEStronglyMeasurable (fun ξ ↦ m ξ * discFourier h ξ *
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ)))
        (volume.restrict (unitCube d)) :=
      (hm.mul hcontF.aestronglyMeasurable).mul hcontE.aestronglyMeasurable
    have hfin : volume (unitCube d) < ⊤ := by rw [volume_unitCube]; exact ENNReal.one_lt_top
    refine Integrable.mono' (integrableOn_const (C := max C 0 * max M 0) hfin.ne) hmeas ?_
    filter_upwards [hC] with ξ hξ
    rw [norm_mul, norm_mul, norm_exp_two_pi_I_int n ξ, mul_one]
    exact mul_le_mul (hξ.trans (le_max_left _ _)) ((hM ξ).trans (le_max_left _ _))
      (norm_nonneg _) (le_max_right _ _)
  unfold discMult
  have hpt : (fun ξ ↦ m ξ * discFourier (f + g) ξ *
      Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ))) =
      fun ξ ↦ m ξ * discFourier f ξ *
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ)) +
      m ξ * discFourier g ξ *
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ)) := by
    ext ξ; rw [hFadd]; ring
  rw [hpt, integral_add (hint f hf) (hint g hg)]

public theorem discMult_smul {d : ℕ} (m : (Fin d → ℝ) → ℂ) (c : ℂ) (f : (Fin d → ℤ) → ℂ)
    (n : Fin d → ℤ) :
    discMult m (c • f) n = c * discMult m f n := by
  have hF : ∀ ξ, discFourier (c • f) ξ = c * discFourier f ξ := fun ξ ↦ by
    unfold discFourier
    rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ by simp [mul_assoc]
  unfold discMult
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp only
  rw [hF]; ring

public theorem discMult_congr_ae {d : ℕ} {m₁ m₂ : (Fin d → ℝ) → ℂ}
    (hm : m₁ =ᵐ[volume.restrict (unitCube d)] m₂) (f : (Fin d → ℤ) → ℂ) (n : Fin d → ℤ) :
    discMult m₁ f n = discMult m₂ f n := by
  unfold discMult
  refine integral_congr_ae ?_
  filter_upwards [hm] with ξ hξ
  rw [hξ]

public theorem discMult_shift_avg {d : ℕ} {ι : Type*} (S : Finset ι) (w : ι → ℂ)
    (v : ι → Fin d → ℤ) {f : (Fin d → ℤ) → ℂ} (hf : (Function.support f).Finite)
    (n : Fin d → ℤ) :
    discMult (fun ξ ↦ ∑ r ∈ S, w r *
      Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (v r i : ℂ) * (ξ i : ℂ))) f n =
      ∑ r ∈ S, w r * f (n - v r) := by
  let hS := hf.toFinset
  have hEq : ∀ ξ, discFourier f ξ = ∑ k ∈ hS,
      f k * Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (k i : ℂ) * (ξ i : ℂ)) :=
    fun ξ ↦ discFourier_eq_sum (fun x hx ↦ hf.mem_toFinset.mpr hx) ξ
  have hcomp : IsCompact (Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : unitCube d ⊆ Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1 :=
    Set.pi_mono fun _ _ ↦ Set.Ico_subset_Icc_self
  have hrew : ∀ ξ, (∑ r ∈ S, w r *
      Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (v r i : ℂ) * (ξ i : ℂ))) *
      discFourier f ξ *
      Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ)) =
      ∑ r ∈ S, ∑ k ∈ hS, w r * f k * Complex.exp (2 * Real.pi * Complex.I *
        ∑ i : Fin d, ((n i - v r i - k i : ℤ) : ℂ) * (ξ i : ℂ)) := fun ξ ↦ by
    rw [hEq ξ, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hexp : Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (v r i : ℂ) * (ξ i : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (k i : ℂ) * (ξ i : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I *
          ∑ i : Fin d, ((n i - v r i - k i : ℤ) : ℂ) * (ξ i : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      simp only [sub_mul, Finset.sum_sub_distrib, neg_mul]
      ring
    calc w r * Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (v r i : ℂ) * (ξ i : ℂ)) *
            (f k * Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (k i : ℂ) * (ξ i : ℂ))) *
            Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ))
        = w r * f k *
            (Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (v r i : ℂ) * (ξ i : ℂ)) *
            Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (k i : ℂ) * (ξ i : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ))) := by ring
      _ = _ := by rw [hexp]
  have hint_term : ∀ (r : ι) (k : Fin d → ℤ), IntegrableOn (fun ξ : Fin d → ℝ ↦
      w r * f k * Complex.exp (2 * Real.pi * Complex.I *
        ∑ i : Fin d, ((n i - v r i - k i : ℤ) : ℂ) * (ξ i : ℂ))) (unitCube d) volume := fun r k ↦ by
    have hcont : Continuous fun ξ : Fin d → ℝ ↦
        w r * f k * Complex.exp (2 * Real.pi * Complex.I *
          ∑ i : Fin d, ((n i - v r i - k i : ℤ) : ℂ) * (ξ i : ℂ)) := by fun_prop
    exact (hcont.continuousOn.integrableOn_compact hcomp).mono_set hsub
  unfold discMult
  simp_rw [hrew]
  rw [MeasureTheory.integral_finsetSum S fun r _ ↦
    integrable_finsetSum hS fun k _ ↦ hint_term r k]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [MeasureTheory.integral_finsetSum hS fun k _ ↦ hint_term r k]
  have hterm : ∀ k ∈ hS, (∫ ξ in unitCube d, w r * f k * Complex.exp (2 * Real.pi * Complex.I *
        ∑ i : Fin d, ((n i - v r i - k i : ℤ) : ℂ) * (ξ i : ℂ))) =
      w r * f k * if n - v r - k = 0 then (1 : ℂ) else 0 := fun k _ ↦ by
    rw [integral_const_mul]
    congr 1
    simpa [Pi.sub_apply] using integral_unitCube_exp_two_pi_I (n - v r - k)
  rw [Finset.sum_congr rfl hterm]
  by_cases hmem : n - v r ∈ hS
  · rw [Finset.sum_eq_single (n - v r)]
    · simp
    · intro k _ hkne
      have hne : n - v r - k ≠ 0 := sub_ne_zero.mpr (Ne.symm hkne)
      simp [hne]
    · intro hnot; exact (hnot hmem).elim
  · have hf0 : f (n - v r) = 0 :=
      Function.notMem_support.mp fun h ↦ hmem (hf.mem_toFinset.mpr h)
    rw [hf0, mul_zero]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hne : n - v r - k ≠ 0 := sub_ne_zero.mpr fun heq ↦ hmem (heq ▸ hk)
    simp [hne]

private lemma unitCube_ae_eq_Ioc (d : ℕ) :
    (unitCube d : Set (Fin d → ℝ)) =ᵐ[volume] {x : Fin d → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1} := by
  have h1 : (unitCube d : Set (Fin d → ℝ)) =ᵐ[volume]
      Set.Icc (0 : Fin d → ℝ) (fun _ ↦ 1) := by
    rw [unitCube, volume_pi]
    exact Measure.univ_pi_Ico_ae_eq_Icc
  have h2 : {x : Fin d → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1} =
      Set.pi Set.univ fun _ : Fin d ↦ Set.Ioc (0 : ℝ) 1 := by
    ext x; simp [Set.mem_pi]
  have h3 : (Set.pi Set.univ fun _ : Fin d ↦ Set.Ioc (0 : ℝ) 1) =ᵐ[volume]
      Set.Icc (0 : Fin d → ℝ) (fun _ ↦ 1) := by
    rw [volume_pi]
    exact Measure.univ_pi_Ioc_ae_eq_Icc
  exact h1.trans (h2 ▸ h3).symm

private lemma mFourier_coe_eq_exp {d : ℕ} (n : Fin d → ℤ) (ξ : Fin d → ℝ) :
    UnitAddTorus.mFourier n (fun i ↦ (ξ i : UnitAddCircle)) =
      Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ)) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_coe_apply,
    Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  congr 1
  simp only [Complex.ofReal_one, div_one]
  ring

private lemma hasSum_sq_integral_unitCube {d : ℕ} {g : (Fin d → ℝ) → ℂ}
    (hg : MemLp g 2 (volume.restrict (unitCube d))) :
    HasSum (fun n : Fin d → ℤ ↦ ‖∫ ξ in unitCube d, g ξ *
      Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ))‖ ^ 2)
      (∫ ξ in unitCube d, ‖g ξ‖ ^ 2) := by
  let S : Set (Fin d → ℝ) := {x : Fin d → ℝ | ∀ i, x i ∈ Set.Ioc ((0 : Fin d → ℝ) i)
    ((0 : Fin d → ℝ) i + 1)}
  have hS_eq : S = {x : Fin d → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1} := by ext x; simp [S]
  have hS_ae : (unitCube d : Set (Fin d → ℝ)) =ᵐ[volume] S := hS_eq ▸ unitCube_ae_eq_Ioc d
  have hS_meas : MeasurableSet S := MeasurableSet.univ_pi' fun _ ↦ measurableSet_Ioc
  let e := UnitAddTorus.measurableEquivPiIoc (0 : Fin d → ℝ)
  have he_mp : MeasurePreserving e (volume : Measure (UnitAddTorus (Fin d)))
      (volume.comap (Subtype.val : {x // x ∈ S} → Fin d → ℝ)) := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
    exact UnitAddTorus.measurePreserving_equivPiIoc (0 : Fin d → ℝ)
  let G : UnitAddTorus (Fin d) → ℂ := fun z ↦ g (e z).1
  have hgS : MemLp g 2 (volume.restrict S) := by
    rwa [← Measure.restrict_congr_set hS_ae]
  have hsub_mp : MeasurePreserving (Subtype.val : {x // x ∈ S} → Fin d → ℝ)
      (volume.comap (Subtype.val : {x // x ∈ S} → Fin d → ℝ)) (volume.restrict S) :=
    measurePreserving_subtype_coe hS_meas
  have hG_mem : MemLp G 2 (volume : Measure (UnitAddTorus (Fin d))) :=
    (hgS.comp_measurePreserving hsub_mp).comp_measurePreserving he_mp
  have hG_mem' : MemLp G 2 (Measure.pi fun _ : Fin d ↦ AddCircle.haarAddCircle) := by
    rwa [← TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
  have hparseval := UnitAddTorus.hasSum_sq_mFourierCoeff (hG_mem'.toLp G)
  have hG_coe : ∀ x : Fin d → ℝ, x ∈ S → G (fun i ↦ (x i : UnitAddCircle)) = g x := fun x hx ↦ by
    have hEq : e (fun i ↦ (x i : UnitAddCircle)) = ⟨x, hx⟩ := by
      have : e.symm ⟨x, hx⟩ = (fun i ↦ (x i : UnitAddCircle)) := by
        ext i; rfl
      rw [← this, e.apply_symm_apply]
    simp [G, hEq]
  have hnorm_eq : ∫ t : UnitAddTorus (Fin d), ‖(hG_mem'.toLp G) t‖ ^ 2
      ∂(Measure.pi fun _ : Fin d ↦ AddCircle.haarAddCircle) =
      ∫ ξ in unitCube d, ‖g ξ‖ ^ 2 := by
    have h1 : ∫ t : UnitAddTorus (Fin d), ‖(hG_mem'.toLp G) t‖ ^ 2
        ∂(Measure.pi fun _ : Fin d ↦ AddCircle.haarAddCircle) =
        ∫ t : UnitAddTorus (Fin d), ‖G t‖ ^ 2
          ∂(Measure.pi fun _ : Fin d ↦ AddCircle.haarAddCircle) := by
      refine integral_congr_ae ?_
      filter_upwards [hG_mem'.coeFn_toLp] with t ht
      rw [ht]
    rw [h1]
    have hpre : ∫ t : UnitAddTorus (Fin d), ‖G t‖ ^ 2
        ∂(Measure.pi fun _ : Fin d ↦ AddCircle.haarAddCircle) =
        ∫ x in S, ‖G (fun i ↦ (x i : UnitAddCircle))‖ ^ 2 :=
      UnitAddTorus.integral_preimage (fun t ↦ ‖G t‖ ^ 2) 0
    rw [hpre]
    have h2 : (∫ x in S, ‖G (fun i ↦ (x i : UnitAddCircle))‖ ^ 2) =
        ∫ x in S, ‖g x‖ ^ 2 :=
      setIntegral_congr_fun hS_meas fun x hx ↦ by rw [hG_coe x hx]
    rw [h2, ← Measure.restrict_congr_set hS_ae]
  have hcoeff_eq : ∀ n : Fin d → ℤ,
      UnitAddTorus.mFourierCoeff (hG_mem'.toLp G) (-n) =
        ∫ ξ in unitCube d, g ξ *
          Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ)) := fun n ↦ by
    have h1 : UnitAddTorus.mFourierCoeff (hG_mem'.toLp G) (-n) =
        UnitAddTorus.mFourierCoeff G (-n) := by
      simp only [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
        TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
      refine integral_congr_ae ?_
      filter_upwards [hG_mem'.coeFn_toLp] with t ht
      rw [ht]
    rw [h1, UnitAddTorus.mFourierCoeff_eq_integral G (-n) 0]
    rw [← Measure.restrict_congr_set hS_ae]
    refine setIntegral_congr_ae (measurableSet_unitCube d) ?_
    have hmem : ∀ᵐ x ∂volume, x ∈ unitCube d ↔ x ∈ S := by
      filter_upwards [hS_ae] with x hx; exact hx
    filter_upwards [hmem] with x hx hxu
    have hxS : x ∈ S := hx.mp hxu
    rw [neg_neg, hG_coe x hxS, smul_eq_mul, mul_comm, mFourier_coe_eq_exp]
  have hparseval' : HasSum (fun i : Fin d → ℤ ↦ ‖UnitAddTorus.mFourierCoeff (hG_mem'.toLp G) i‖ ^ 2)
      (∫ ξ in unitCube d, ‖g ξ‖ ^ 2) := by
    convert hparseval using 1
    exact hnorm_eq.symm
  have hneg := (Equiv.neg (Fin d → ℤ)).hasSum_iff.mpr hparseval'
  refine hneg.congr_fun fun n ↦ ?_
  simp only [Function.comp_apply, Equiv.neg_apply, hcoeff_eq n]

private lemma integral_sq_norm_discFourier {d : ℕ} {f : (Fin d → ℤ) → ℂ}
    (hf : (Function.support f).Finite) :
    ∫ ξ in unitCube d, ‖discFourier f ξ‖ ^ 2 = ∑' n : Fin d → ℤ, ‖f n‖ ^ 2 := by
  let S := hf.toFinset
  have hEq : ∀ ξ, discFourier f ξ = ∑ n ∈ S,
      f n * Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ)) :=
    fun ξ ↦ discFourier_eq_sum (fun x hx ↦ hf.mem_toFinset.mpr hx) ξ
  have hcomp : IsCompact (Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : unitCube d ⊆ Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1 :=
    Set.pi_mono fun _ _ ↦ Set.Ico_subset_Icc_self
  have hsq : ∀ ξ, ((‖discFourier f ξ‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ S, ∑ n ∈ S, f m * starRingEnd ℂ (f n) *
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, ((n i - m i : ℤ) : ℂ) * (ξ i : ℂ)) :=
    fun ξ ↦ by
      rw [Complex.ofReal_pow, ← Complex.mul_conj', hEq ξ, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [map_mul, ← Complex.exp_conj]
      have hconj : starRingEnd ℂ (-2 * Real.pi * Complex.I *
          ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ)) =
          2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ) := by
        simp [map_mul, map_sum, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
      rw [hconj]
      have hexp : Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (m i : ℂ) * (ξ i : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I *
            ∑ i : Fin d, ((n i - m i : ℤ) : ℂ) * (ξ i : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        simp only [sub_mul, Finset.sum_sub_distrib, neg_mul]
        ring
      calc f m * Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (m i : ℂ) * (ξ i : ℂ)) *
              (starRingEnd ℂ (f n) *
                Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ)))
          = f m * starRingEnd ℂ (f n) *
              (Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (m i : ℂ) * (ξ i : ℂ)) *
              Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ))) := by
            ring
        _ = _ := by rw [hexp]
  have hint_term : ∀ m n : Fin d → ℤ, IntegrableOn (fun ξ : Fin d → ℝ ↦
      f m * starRingEnd ℂ (f n) * Complex.exp (2 * Real.pi * Complex.I *
        ∑ i : Fin d, ((n i - m i : ℤ) : ℂ) * (ξ i : ℂ))) (unitCube d) volume := fun m n ↦ by
    have hcont : Continuous fun ξ : Fin d → ℝ ↦
        f m * starRingEnd ℂ (f n) * Complex.exp (2 * Real.pi * Complex.I *
          ∑ i : Fin d, ((n i - m i : ℤ) : ℂ) * (ξ i : ℂ)) := by fun_prop
    exact (hcont.continuousOn.integrableOn_compact hcomp).mono_set hsub
  have hc : ((∫ ξ in unitCube d, ‖discFourier f ξ‖ ^ 2 : ℝ) : ℂ) =
      ((∑ n ∈ S, ‖f n‖ ^ 2 : ℝ) : ℂ) := by
    have hint_sq : IntegrableOn (fun ξ : Fin d → ℝ ↦ ‖discFourier f ξ‖ ^ 2)
        (unitCube d) volume := by
      have hcont : Continuous fun ξ : Fin d → ℝ ↦ ‖discFourier f ξ‖ ^ 2 := by
        have := continuous_discFourier_of_finite_support hf; fun_prop
      exact (hcont.continuousOn.integrableOn_compact hcomp).mono_set hsub
    rw [show ((∫ ξ in unitCube d, ‖discFourier f ξ‖ ^ 2 : ℝ) : ℂ) =
        ∫ ξ in unitCube d, ((‖discFourier f ξ‖ ^ 2 : ℝ) : ℂ) from
      (Complex.ofRealCLM.integral_comp_comm hint_sq).symm]
    simp_rw [hsq]
    rw [MeasureTheory.integral_finsetSum S fun m _ ↦
      integrable_finsetSum S fun n _ ↦ hint_term m n]
    have hinner : ∀ m ∈ S, (∫ ξ in unitCube d, ∑ n ∈ S, f m * starRingEnd ℂ (f n) *
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, ((n i - m i : ℤ) : ℂ) * (ξ i : ℂ))) =
        ((‖f m‖ ^ 2 : ℝ) : ℂ) := fun m hm ↦ by
      rw [MeasureTheory.integral_finsetSum S fun n _ ↦ hint_term m n]
      have hterm : ∀ n ∈ S, (∫ ξ in unitCube d, f m * starRingEnd ℂ (f n) *
          Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, ((n i - m i : ℤ) : ℂ) * (ξ i : ℂ))) =
          f m * starRingEnd ℂ (f n) * if n - m = 0 then (1 : ℂ) else 0 := fun n _ ↦ by
        rw [integral_const_mul]
        congr 1
        simpa [Pi.sub_apply] using integral_unitCube_exp_two_pi_I (n - m)
      rw [Finset.sum_congr rfl hterm, Finset.sum_eq_single m]
      · simp [Complex.mul_conj']
      · intro n _ hnm
        have hne : n - m ≠ 0 := sub_ne_zero.mpr hnm
        simp [hne]
      · intro hnot; exact (hnot hm).elim
    rw [Finset.sum_congr rfl hinner, Complex.ofReal_sum]
  have hreal : ∫ ξ in unitCube d, ‖discFourier f ξ‖ ^ 2 = ∑ n ∈ S, ‖f n‖ ^ 2 :=
    Complex.ofReal_injective hc
  rw [hreal, tsum_eq_sum fun n hn ↦ by
    have h0 : f n = 0 := Function.notMem_support.mp fun h ↦ hn (hf.mem_toFinset.mpr h)
    simp [h0]]

public theorem eLpNorm_count_eq_tsum_rpow {α E : Type*} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] [Countable α] [NormedAddCommGroup E]
    (f : α → E) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ⊤) :
    eLpNorm f p Measure.count = (∑' a : α, ‖f a‖ₑ ^ p.toReal) ^ (1 / p.toReal) := by
  have hmeas : AEStronglyMeasurable f Measure.count :=
    (StronglyMeasurable.of_discrete (f := f)).aestronglyMeasurable
  rw [eLpNorm_eq_eLpNorm' hp0 hpt hmeas, eLpNorm'_eq_lintegral_eNorm, lintegral_count]

private lemma memLp_two_unitCube_of_ae_bound {d : ℕ} {g : (Fin d → ℝ) → ℂ} (C : ℝ)
    (hg : AEStronglyMeasurable g (volume.restrict (unitCube d)))
    (hC : ∀ᵐ ξ ∂(volume.restrict (unitCube d)), ‖g ξ‖ ≤ C) :
    MemLp g 2 (volume.restrict (unitCube d)) := by
  have hle := eLpNorm_le_of_ae_bound (p := 2) hg hC
  refine hle.trans_lt ?_
  rw [Measure.restrict_apply_univ, volume_unitCube, ENNReal.one_rpow, one_mul]
  exact ENNReal.ofReal_lt_top

/-- **Plancherel bound on $\ell^2(\mathbb{Z}^d)$** for scalar discrete Fourier multipliers. -/
public theorem eLpNorm_discMult_two_le {d : ℕ} {m : (Fin d → ℝ) → ℂ} {B : ℝ≥0}
    (hm : AEStronglyMeasurable m (volume.restrict (unitCube d)))
    (hmb : ∀ᵐ ξ ∂(volume.restrict (unitCube d)), ‖m ξ‖ ≤ B)
    {f : (Fin d → ℤ) → ℂ} (hf : (Function.support f).Finite) :
    eLpNorm (discMult m f) 2 Measure.count ≤ B * eLpNorm f 2 Measure.count := by
  have hcontF : Continuous (discFourier f) := continuous_discFourier_of_finite_support hf
  have hFB : ∃ M : ℝ, ∀ ξ, ‖discFourier f ξ‖ ≤ M := by
    refine ⟨∑ k ∈ hf.toFinset, ‖f k‖, fun ξ ↦ ?_⟩
    rw [discFourier_eq_sum (fun x hx ↦ hf.mem_toFinset.mpr hx)]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [norm_mul, norm_exp_neg_two_pi_I_int k ξ, mul_one]
  obtain ⟨M, hM⟩ := hFB
  have hmeas : AEStronglyMeasurable (fun ξ ↦ m ξ * discFourier f ξ)
      (volume.restrict (unitCube d)) := hm.mul hcontF.aestronglyMeasurable
  have hmem : MemLp (fun ξ ↦ m ξ * discFourier f ξ) 2 (volume.restrict (unitCube d)) := by
    refine memLp_two_unitCube_of_ae_bound ((B : ℝ) * max M 0) hmeas ?_
    filter_upwards [hmb] with ξ hξ
    rw [norm_mul]
    exact mul_le_mul hξ ((hM ξ).trans (le_max_left _ _)) (norm_nonneg _) B.coe_nonneg
  have hP := hasSum_sq_integral_unitCube hmem
  have hsum_le : ∑' n : Fin d → ℤ, ‖discMult m f n‖ ^ 2 ≤
      (B : ℝ) ^ 2 * ∑' n : Fin d → ℤ, ‖f n‖ ^ 2 := by
    change ∑' n : Fin d → ℤ, ‖∫ ξ in unitCube d, m ξ * discFourier f ξ *
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ))‖ ^ 2 ≤ _
    rw [hP.tsum_eq, ← integral_sq_norm_discFourier hf, ← integral_const_mul]
    have hint1 : IntegrableOn (fun ξ ↦ ‖m ξ * discFourier f ξ‖ ^ 2) (unitCube d) volume :=
      hmem.norm.integrable_sq
    have hint2 : IntegrableOn (fun ξ ↦ (B : ℝ) ^ 2 * ‖discFourier f ξ‖ ^ 2)
        (unitCube d) volume := by
      have hcont : Continuous fun ξ ↦ (B : ℝ) ^ 2 * ‖discFourier f ξ‖ ^ 2 := by fun_prop
      exact (hcont.continuousOn.integrableOn_compact
        (isCompact_univ_pi fun _ ↦ isCompact_Icc)).mono_set
        (Set.pi_mono fun _ _ ↦ Set.Ico_subset_Icc_self)
    refine integral_mono_ae hint1 hint2 ?_
    filter_upwards [hmb] with ξ hξ
    rw [norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hξ 2) (sq_nonneg _)
  rw [eLpNorm_count_eq_tsum_rpow _ (by simp) (by simp),
    eLpNorm_count_eq_tsum_rpow _ (by simp) (by simp)]
  simp only [ENNReal.toReal_ofNat]
  have hsum_enn : ∑' n : Fin d → ℤ, ‖discMult m f n‖ₑ ^ (2 : ℝ) ≤
      (B : ℝ≥0∞) ^ (2 : ℝ) * ∑' n : Fin d → ℤ, ‖f n‖ₑ ^ (2 : ℝ) := by
    have hL : ∑' n : Fin d → ℤ, ‖discMult m f n‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal (∑' n : Fin d → ℤ, ‖discMult m f n‖ ^ 2) := by
      have hsumm : Summable fun n : Fin d → ℤ ↦ ‖discMult m f n‖ ^ 2 := hP.summable
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsumm]
      refine tsum_congr fun n ↦ ?_
      rw [ENNReal.ofReal_pow (norm_nonneg _), ← ofReal_norm, ENNReal.rpow_two]
    have hR : ∑' n : Fin d → ℤ, ‖f n‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal (∑' n : Fin d → ℤ, ‖f n‖ ^ 2) := by
      have hsumm : Summable fun n : Fin d → ℤ ↦ ‖f n‖ ^ 2 :=
        summable_of_ne_finset_zero (s := hf.toFinset) fun n hn ↦ by
          have h0 : f n = 0 := Function.notMem_support.mp fun h ↦ hn (hf.mem_toFinset.mpr h)
          simp [h0]
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsumm]
      refine tsum_congr fun n ↦ ?_
      rw [ENNReal.ofReal_pow (norm_nonneg _), ← ofReal_norm, ENNReal.rpow_two]
    rw [hL, hR, ENNReal.rpow_two, ← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (by positivity)]
    simpa [NNReal.coe_pow] using ENNReal.ofReal_le_ofReal hsum_le
  calc (∑' n : Fin d → ℤ, ‖discMult m f n‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))
      ≤ ((B : ℝ≥0∞) ^ (2 : ℝ) * ∑' n : Fin d → ℤ, ‖f n‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
        ENNReal.rpow_le_rpow hsum_enn (by norm_num)
    _ = (B : ℝ≥0∞) * (∑' n : Fin d → ℤ, ‖f n‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
        norm_num

/-- **Vector-valued Plancherel bound on $\ell^2(\mathbb{Z}^d; \ell^2(\mathrm{Fin}\,M))$.** -/
public theorem eLpNorm_discMult_vec_two_le {d M : ℕ} {m : Fin M → (Fin d → ℝ) → ℂ} {B : ℝ≥0}
    (hm : ∀ k : Fin M, AEStronglyMeasurable (m k) (volume.restrict (unitCube d)))
    (hmb : ∀ᵐ ξ ∂(volume.restrict (unitCube d)), ∑ k : Fin M, ‖m k ξ‖ ^ 2 ≤ (B : ℝ) ^ 2)
    {f : (Fin d → ℤ) → ℂ} (hf : (Function.support f).Finite) :
    eLpNorm (fun n : Fin d → ℤ ↦ Real.sqrt (∑ k : Fin M, ‖discMult (m k) f n‖ ^ 2)) 2
        Measure.count ≤
      B * eLpNorm f 2 Measure.count := by
  have hcontF : Continuous (discFourier f) := continuous_discFourier_of_finite_support hf
  have hFB : ∃ Mf : ℝ, ∀ ξ, ‖discFourier f ξ‖ ≤ Mf := by
    refine ⟨∑ k ∈ hf.toFinset, ‖f k‖, fun ξ ↦ ?_⟩
    rw [discFourier_eq_sum (fun x hx ↦ hf.mem_toFinset.mpr hx)]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [norm_mul, norm_exp_neg_two_pi_I_int k ξ, mul_one]
  obtain ⟨Mf, hMf⟩ := hFB
  have hmeask : ∀ k : Fin M, AEStronglyMeasurable (fun ξ ↦ m k ξ * discFourier f ξ)
      (volume.restrict (unitCube d)) := fun k ↦ (hm k).mul hcontF.aestronglyMeasurable
  have hmem : ∀ k : Fin M, MemLp (fun ξ ↦ m k ξ * discFourier f ξ) 2
      (volume.restrict (unitCube d)) := fun k ↦ by
    refine memLp_two_unitCube_of_ae_bound ((B : ℝ) * max Mf 0) (hmeask k) ?_
    filter_upwards [hmb] with ξ hξ
    have hk_le : ‖m k ξ‖ ≤ B := by
      have hsq : ‖m k ξ‖ ^ 2 ≤ (B : ℝ) ^ 2 :=
        (Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖m j ξ‖) (Finset.mem_univ k)).trans hξ
      nlinarith [norm_nonneg (m k ξ), B.coe_nonneg]
    rw [norm_mul]
    exact mul_le_mul hk_le ((hMf ξ).trans (le_max_left _ _)) (norm_nonneg _) B.coe_nonneg
  have hPk : ∀ k : Fin M, HasSum (fun n : Fin d → ℤ ↦ ‖discMult (m k) f n‖ ^ 2)
      (∫ ξ in unitCube d, ‖m k ξ * discFourier f ξ‖ ^ 2) :=
    fun k ↦ hasSum_sq_integral_unitCube (hmem k)
  have hPsum : HasSum (fun n : Fin d → ℤ ↦ ∑ k : Fin M, ‖discMult (m k) f n‖ ^ 2)
      (∑ k : Fin M, ∫ ξ in unitCube d, ‖m k ξ * discFourier f ξ‖ ^ 2) :=
    hasSum_sum fun k _ ↦ hPk k
  have hsum_le : ∑' n : Fin d → ℤ, (Real.sqrt (∑ k : Fin M, ‖discMult (m k) f n‖ ^ 2)) ^ 2 ≤
      (B : ℝ) ^ 2 * ∑' n : Fin d → ℤ, ‖f n‖ ^ 2 := by
    have hsq_eq : (fun n : Fin d → ℤ ↦
        (Real.sqrt (∑ k : Fin M, ‖discMult (m k) f n‖ ^ 2)) ^ 2) =
        fun n ↦ ∑ k : Fin M, ‖discMult (m k) f n‖ ^ 2 := by
      ext n
      exact Real.sq_sqrt (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)
    rw [hsq_eq, hPsum.tsum_eq,
      ← MeasureTheory.integral_finsetSum Finset.univ fun k _ ↦ (hmem k).norm.integrable_sq,
      ← integral_sq_norm_discFourier hf, ← integral_const_mul]
    have hint2 : IntegrableOn (fun ξ ↦ (B : ℝ) ^ 2 * ‖discFourier f ξ‖ ^ 2)
        (unitCube d) volume := by
      have hcont : Continuous fun ξ ↦ (B : ℝ) ^ 2 * ‖discFourier f ξ‖ ^ 2 := by fun_prop
      exact (hcont.continuousOn.integrableOn_compact
        (isCompact_univ_pi fun _ ↦ isCompact_Icc)).mono_set
        (Set.pi_mono fun _ _ ↦ Set.Ico_subset_Icc_self)
    refine integral_mono_ae (integrable_finsetSum Finset.univ fun k _ ↦
      (hmem k).norm.integrable_sq) hint2 ?_
    filter_upwards [hmb] with ξ hξ
    simp_rw [norm_mul, mul_pow, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hξ (sq_nonneg _)
  rw [eLpNorm_count_eq_tsum_rpow _ (by simp) (by simp),
    eLpNorm_count_eq_tsum_rpow _ (by simp) (by simp)]
  simp only [ENNReal.toReal_ofNat]
  have hsumm_lhs : Summable fun n : Fin d → ℤ ↦
      (Real.sqrt (∑ k : Fin M, ‖discMult (m k) f n‖ ^ 2)) ^ 2 := by
    refine hPsum.summable.congr fun n ↦
      (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).symm
  have hsum_enn : ∑' n : Fin d → ℤ,
      ‖Real.sqrt (∑ k : Fin M, ‖discMult (m k) f n‖ ^ 2)‖ₑ ^ (2 : ℝ) ≤
      (B : ℝ≥0∞) ^ (2 : ℝ) * ∑' n : Fin d → ℤ, ‖f n‖ₑ ^ (2 : ℝ) := by
    have hL : ∑' n : Fin d → ℤ,
        ‖Real.sqrt (∑ k : Fin M, ‖discMult (m k) f n‖ ^ 2)‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal (∑' n : Fin d → ℤ,
          (Real.sqrt (∑ k : Fin M, ‖discMult (m k) f n‖ ^ 2)) ^ 2) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsumm_lhs]
      refine tsum_congr fun n ↦ ?_
      rw [ENNReal.rpow_two, ← ofReal_norm, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        ← ENNReal.ofReal_pow (Real.sqrt_nonneg _)]
    have hR : ∑' n : Fin d → ℤ, ‖f n‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal (∑' n : Fin d → ℤ, ‖f n‖ ^ 2) := by
      have hsumm : Summable fun n : Fin d → ℤ ↦ ‖f n‖ ^ 2 :=
        summable_of_ne_finset_zero (s := hf.toFinset) fun n hn ↦ by
          have h0 : f n = 0 := Function.notMem_support.mp fun h ↦ hn (hf.mem_toFinset.mpr h)
          simp [h0]
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsumm]
      refine tsum_congr fun n ↦ ?_
      rw [ENNReal.ofReal_pow (norm_nonneg _), ← ofReal_norm, ENNReal.rpow_two]
    rw [hL, hR, ENNReal.rpow_two, ← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (by positivity)]
    simpa [NNReal.coe_pow] using ENNReal.ofReal_le_ofReal hsum_le
  calc (∑' n : Fin d → ℤ, ‖Real.sqrt (∑ k : Fin M, ‖discMult (m k) f n‖ ^ 2)‖ₑ ^ (2 : ℝ)) ^
          (1 / (2 : ℝ))
      ≤ ((B : ℝ≥0∞) ^ (2 : ℝ) * ∑' n : Fin d → ℤ, ‖f n‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
        ENNReal.rpow_le_rpow hsum_enn (by norm_num)
    _ = (B : ℝ≥0∞) * (∑' n : Fin d → ℤ, ‖f n‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
        norm_num

/-- Composition of discrete Fourier multipliers when the intermediate output is in $\ell^1$. -/
public theorem discMult_comp {d : ℕ} {m₁ m₂ : (Fin d → ℝ) → ℂ}
    (hm₂ : AEStronglyMeasurable m₂ (volume.restrict (unitCube d)))
    (hm₂b : ∃ C : ℝ, ∀ᵐ ξ ∂(volume.restrict (unitCube d)), ‖m₂ ξ‖ ≤ C)
    {f : (Fin d → ℤ) → ℂ} (hf : (Function.support f).Finite)
    (hsum : Summable fun n : Fin d → ℤ ↦ ‖discMult m₂ f n‖) (n : Fin d → ℤ) :
    discMult m₁ (discMult m₂ f) n = discMult (fun ξ ↦ m₁ ξ * m₂ ξ) f n := by
  let g := discMult m₂ f
  let S : Set (Fin d → ℝ) := {x : Fin d → ℝ | ∀ i, x i ∈ Set.Ioc ((0 : Fin d → ℝ) i)
    ((0 : Fin d → ℝ) i + 1)}
  have hS_eq : S = {x : Fin d → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1} := by ext x; simp [S]
  have hS_ae : (unitCube d : Set (Fin d → ℝ)) =ᵐ[volume] S := hS_eq ▸ unitCube_ae_eq_Ioc d
  have hS_meas : MeasurableSet S := MeasurableSet.univ_pi' fun _ ↦ measurableSet_Ioc
  let e := UnitAddTorus.measurableEquivPiIoc (0 : Fin d → ℝ)
  have he_mp : MeasurePreserving e (Measure.pi fun _ : Fin d ↦ AddCircle.haarAddCircle)
      (volume.comap (Subtype.val : {x // x ∈ S} → Fin d → ℝ)) :=
    UnitAddTorus.measurePreserving_equivPiIoc (0 : Fin d → ℝ)
  have hcontF : Continuous (discFourier f) := continuous_discFourier_of_finite_support hf
  obtain ⟨C, hC⟩ := hm₂b
  have hFB : ∃ Mf : ℝ, ∀ ξ, ‖discFourier f ξ‖ ≤ Mf := by
    refine ⟨∑ k ∈ hf.toFinset, ‖f k‖, fun ξ ↦ ?_⟩
    rw [discFourier_eq_sum (fun x hx ↦ hf.mem_toFinset.mpr hx)]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [norm_mul, norm_exp_neg_two_pi_I_int k ξ, mul_one]
  obtain ⟨Mf, hMf⟩ := hFB
  have hmeas_rhs : AEStronglyMeasurable (fun ξ ↦ m₂ ξ * discFourier f ξ)
      (volume.restrict (unitCube d)) := hm₂.mul hcontF.aestronglyMeasurable
  have hmem_rhs : MemLp (fun ξ ↦ m₂ ξ * discFourier f ξ) 2 (volume.restrict (unitCube d)) := by
    refine memLp_two_unitCube_of_ae_bound (max C 0 * max Mf 0) hmeas_rhs ?_
    filter_upwards [hC] with ξ hξ
    rw [norm_mul]
    exact mul_le_mul (hξ.trans (le_max_left _ _)) ((hMf ξ).trans (le_max_left _ _))
      (norm_nonneg _) (le_max_right _ _)
  have hcont_lhs : Continuous (discFourier g) := by
    refine continuous_tsum (f := fun (k : Fin d → ℤ) (ξ : Fin d → ℝ) ↦
        g k * Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (k i : ℂ) * (ξ i : ℂ)))
      (fun k ↦ by fun_prop) hsum fun k ξ ↦ ?_
    rw [norm_mul, norm_exp_neg_two_pi_I_int k ξ, mul_one]
  have hmem_lhs : MemLp (discFourier g) 2 (volume.restrict (unitCube d)) := by
    refine memLp_two_unitCube_of_ae_bound (∑' k : Fin d → ℤ, ‖g k‖)
      hcont_lhs.aestronglyMeasurable (ae_of_all _ fun ξ ↦ ?_)
    refine (norm_tsum_le_tsum_norm (hsum.congr fun k ↦ by
      rw [norm_mul, norm_exp_neg_two_pi_I_int k ξ, mul_one])).trans_eq ?_
    exact tsum_congr fun k ↦ by rw [norm_mul, norm_exp_neg_two_pi_I_int k ξ, mul_one]
  let G₁ : UnitAddTorus (Fin d) → ℂ := fun z ↦ discFourier g (e z).1
  let G₂ : UnitAddTorus (Fin d) → ℂ := fun z ↦ m₂ (e z).1 * discFourier f (e z).1
  have hsub_mp : MeasurePreserving (Subtype.val : {x // x ∈ S} → Fin d → ℝ)
      (volume.comap (Subtype.val : {x // x ∈ S} → Fin d → ℝ)) (volume.restrict S) :=
    measurePreserving_subtype_coe hS_meas
  have hG₁_mem : MemLp G₁ 2 (Measure.pi fun _ : Fin d ↦ AddCircle.haarAddCircle) := by
    have h1 : MemLp (discFourier g) 2 (volume.restrict S) := by
      rwa [← Measure.restrict_congr_set hS_ae]
    exact (h1.comp_measurePreserving hsub_mp).comp_measurePreserving he_mp
  have hG₂_mem : MemLp G₂ 2 (Measure.pi fun _ : Fin d ↦ AddCircle.haarAddCircle) := by
    have h2 : MemLp (fun ξ ↦ m₂ ξ * discFourier f ξ) 2 (volume.restrict S) := by
      rwa [← Measure.restrict_congr_set hS_ae]
    exact (h2.comp_measurePreserving hsub_mp).comp_measurePreserving he_mp
  have hcoe_eval : ∀ (h : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ), x ∈ S →
      h (e (fun i ↦ (x i : UnitAddCircle))).1 = h x := fun h x hx ↦ by
    have hEq : e (fun i ↦ (x i : UnitAddCircle)) = ⟨x, hx⟩ := by
      have : e.symm ⟨x, hx⟩ = (fun i ↦ (x i : UnitAddCircle)) := by
        ext i; rfl
      rw [← this, e.apply_symm_apply]
    simp [hEq]
  have hcoeff_eq : ∀ k : Fin d → ℤ,
      UnitAddTorus.mFourierCoeff (hG₁_mem.toLp G₁) k =
        UnitAddTorus.mFourierCoeff (hG₂_mem.toLp G₂) k := fun k ↦ by
    have hA : UnitAddTorus.mFourierCoeff (hG₁_mem.toLp G₁) k =
        ∫ ξ in unitCube d, discFourier g ξ *
          Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, ((-k) i : ℂ) * (ξ i : ℂ)) := by
      have h1 : UnitAddTorus.mFourierCoeff (hG₁_mem.toLp G₁) k =
          UnitAddTorus.mFourierCoeff G₁ k := by
        simp only [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
          TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
        refine integral_congr_ae ?_
        filter_upwards [hG₁_mem.coeFn_toLp] with t ht; rw [ht]
      rw [h1, UnitAddTorus.mFourierCoeff_eq_integral G₁ k 0, ← Measure.restrict_congr_set hS_ae]
      refine setIntegral_congr_ae (measurableSet_unitCube d) ?_
      filter_upwards [hS_ae] with x hx hxu
      rw [show G₁ (fun i ↦ (x i : UnitAddCircle)) = discFourier g x from
        hcoe_eval (discFourier g) x (hx.mp hxu), smul_eq_mul, mul_comm, mFourier_coe_eq_exp]
    have hB : UnitAddTorus.mFourierCoeff (hG₂_mem.toLp G₂) k =
        ∫ ξ in unitCube d, m₂ ξ * discFourier f ξ *
          Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, ((-k) i : ℂ) * (ξ i : ℂ)) := by
      have h1 : UnitAddTorus.mFourierCoeff (hG₂_mem.toLp G₂) k =
          UnitAddTorus.mFourierCoeff G₂ k := by
        simp only [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
          TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
        refine integral_congr_ae ?_
        filter_upwards [hG₂_mem.coeFn_toLp] with t ht; rw [ht]
      rw [h1, UnitAddTorus.mFourierCoeff_eq_integral G₂ k 0, ← Measure.restrict_congr_set hS_ae]
      refine setIntegral_congr_ae (measurableSet_unitCube d) ?_
      filter_upwards [hS_ae] with x hx hxu
      rw [show G₂ (fun i ↦ (x i : UnitAddCircle)) = m₂ x * discFourier f x from
        hcoe_eval (fun ξ ↦ m₂ ξ * discFourier f ξ) x (hx.mp hxu),
        smul_eq_mul, mul_comm, mFourier_coe_eq_exp]
    rw [hA, hB]
    have htsum : ∫ ξ in unitCube d, discFourier g ξ *
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, ((-k) i : ℂ) * (ξ i : ℂ)) =
        ∑' j : Fin d → ℤ, ∫ ξ in unitCube d,
          g j * Complex.exp (2 * Real.pi * Complex.I *
            ∑ i : Fin d, (((-k) i - j i : ℤ) : ℂ) * (ξ i : ℂ)) := by
      have hrew : (fun ξ : Fin d → ℝ ↦ discFourier g ξ *
          Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, ((-k) i : ℂ) * (ξ i : ℂ))) =
          fun ξ ↦ ∑' j : Fin d → ℤ, g j * Complex.exp (2 * Real.pi * Complex.I *
            ∑ i : Fin d, (((-k) i - j i : ℤ) : ℂ) * (ξ i : ℂ)) := by
        ext ξ
        unfold discFourier
        rw [← tsum_mul_right]
        refine tsum_congr fun j ↦ ?_
        rw [mul_assoc, ← Complex.exp_add]
        congr 2
        push_cast
        simp only [sub_mul, Finset.sum_sub_distrib, neg_mul]
        ring
      rw [hrew]
      refine MeasureTheory.integral_tsum (fun j ↦ ?_) ?_
      · exact (by fun_prop : Continuous fun ξ : Fin d → ℝ ↦
          g j * Complex.exp (2 * Real.pi * Complex.I *
            ∑ i : Fin d, (((-k) i - j i : ℤ) : ℂ) * (ξ i : ℂ))).aestronglyMeasurable
      · have hnorm_int : ∀ j : Fin d → ℤ,
            ∫⁻ ξ in unitCube d, ‖g j * Complex.exp (2 * Real.pi * Complex.I *
              ∑ i : Fin d, (((-k) i - j i : ℤ) : ℂ) * (ξ i : ℂ))‖ₑ = ‖g j‖ₑ := fun j ↦ by
          have hconst : ∀ ξ : Fin d → ℝ,
              ‖g j * Complex.exp (2 * Real.pi * Complex.I *
                ∑ i : Fin d, (((-k) i - j i : ℤ) : ℂ) * (ξ i : ℂ))‖ₑ = ‖g j‖ₑ := fun ξ ↦ by
            have hnorm1 : ‖Complex.exp (2 * Real.pi * Complex.I *
                ∑ i : Fin d, (((-k) i - j i : ℤ) : ℂ) * (ξ i : ℂ))‖ = 1 := by
              simpa [Pi.sub_apply] using norm_exp_two_pi_I_int (-k - j) ξ
            rw [eNorm_mul, ← ofReal_norm (Complex.exp _), hnorm1, ENNReal.ofReal_one, mul_one]
          simp_rw [hconst, lintegral_const, Measure.restrict_apply_univ, volume_unitCube, mul_one]
        simp_rw [hnorm_int]
        have hlt : ∑' j : Fin d → ℤ, ‖g j‖ₑ = ENNReal.ofReal (∑' j : Fin d → ℤ, ‖g j‖) := by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hsum]
          exact tsum_congr fun j ↦ (ofReal_norm (g j)).symm
        rw [hlt]
        exact ENNReal.ofReal_lt_top.ne
    rw [htsum]
    have heval : ∀ j : Fin d → ℤ,
        (∫ ξ in unitCube d, g j * Complex.exp (2 * Real.pi * Complex.I *
          ∑ i : Fin d, (((-k) i - j i : ℤ) : ℂ) * (ξ i : ℂ))) =
        if j = -k then g (-k) else 0 := fun j ↦ by
      rw [integral_const_mul]
      have hint := integral_unitCube_exp_two_pi_I (-k - j)
      have hsub : (∫ ξ in unitCube d, Complex.exp (2 * Real.pi * Complex.I *
          ∑ i : Fin d, (((-k) i - j i : ℤ) : ℂ) * (ξ i : ℂ))) =
          if j = -k then 1 else 0 := by
        simpa [Pi.sub_apply, sub_eq_zero, eq_comm] using hint
      rw [hsub]
      by_cases hjk : j = -k
      · subst hjk; simp
      · simp [hjk]
    simp_rw [heval]
    rw [tsum_ite_eq]
    rfl
  have hLp_eq : hG₁_mem.toLp G₁ = hG₂_mem.toLp G₂ := by
    apply UnitAddTorus.mFourierBasis.repr.injective
    ext k
    rw [UnitAddTorus.mFourierBasis_repr, UnitAddTorus.mFourierBasis_repr, hcoeff_eq k]
  have hG_ae : G₁ =ᵐ[Measure.pi fun _ : Fin d ↦ AddCircle.haarAddCircle] G₂ :=
    (hG₁_mem.coeFn_toLp.symm.trans (by rw [hLp_eq])).trans hG₂_mem.coeFn_toLp
  have hcube_ae : discFourier g =ᵐ[volume.restrict (unitCube d)]
      fun ξ ↦ m₂ ξ * discFourier f ξ := by
    have hzero : ∫⁻ ξ in unitCube d, ‖discFourier g ξ - m₂ ξ * discFourier f ξ‖ₑ = 0 := by
      rw [Measure.restrict_congr_set hS_ae]
      have h1 : ∫⁻ ξ in S, ‖discFourier g ξ - m₂ ξ * discFourier f ξ‖ₑ =
          ∫⁻ ξ in S, ‖G₁ (fun i ↦ (ξ i : UnitAddCircle)) -
            G₂ (fun i ↦ (ξ i : UnitAddCircle))‖ₑ := by
        refine setLIntegral_congr_fun hS_meas fun ξ hξ ↦ ?_
        rw [show G₁ (fun i ↦ (ξ i : UnitAddCircle)) = discFourier g ξ from
          hcoe_eval (discFourier g) ξ hξ,
          show G₂ (fun i ↦ (ξ i : UnitAddCircle)) = m₂ ξ * discFourier f ξ from
          hcoe_eval (fun x ↦ m₂ x * discFourier f x) ξ hξ]
      rw [h1, ← UnitAddTorus.lintegral_preimage (fun z ↦ ‖G₁ z - G₂ z‖ₑ) 0]
      refine lintegral_eq_zero_iff' ?_ |>.mpr ?_
      · exact (hG₁_mem.aestronglyMeasurable.sub hG₂_mem.aestronglyMeasurable).eNorm
      · filter_upwards [hG_ae] with z hz
        simp [hz]
    have hdiff_ae : (fun ξ ↦ ‖discFourier g ξ - m₂ ξ * discFourier f ξ‖ₑ) =ᵐ[
        volume.restrict (unitCube d)] 0 := by
      refine (lintegral_eq_zero_iff' ?_).mp hzero
      exact (hcont_lhs.aestronglyMeasurable.sub hmeas_rhs).eNorm
    filter_upwards [hdiff_ae] with ξ hξ
    exact sub_eq_zero.mp (eNorm_eq_zero.mp hξ)
  change ∫ ξ in unitCube d, m₁ ξ * discFourier g ξ *
      Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ)) =
    ∫ ξ in unitCube d, m₁ ξ * m₂ ξ * discFourier f ξ *
      Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ))
  refine integral_congr_ae ?_
  filter_upwards [hcube_ae] with ξ hξ
  rw [hξ]; ring

end DiscreteFourierBasics

end MeasureTheory.IonescuWainger
