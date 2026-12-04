module

public import PaperLib.Analysis.Fourier.Ingham.OneDim
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.Fourier.PaleyWienerConvex
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.Inversion
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.Probability.Distributions.Beta.Symmetric
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Scaling of Ingham Profiles and Odd-Dimensional Euclidean Uniqueness

This module proves the dilation invariance of `MeasureTheory.IsInghamDecayProfile` and the
odd-dimensional Euclidean Ingham--Levinson uniqueness theorem on
`EuclideanSpace ℝ (Fin (2 * k + 1))` (`k ≥ 1`) under standard Lean axioms, without any
monotonicity assumption on `t ↦ t * θ t`.

The proof projects the uniform probability measure on the unit sphere `S^{2k}` onto a chordal
coordinate via `TauCeti.Probability.map_inner_uniformSphereMeasure`, producing an explicit
polynomial slice kernel `(1 - (s / ‖x‖)^2)^{k - 1}` of degree `2k - 2` near the origin. Applying
a `(2k - 1)`-fold forward-difference operator annihilates this polynomial on `(-r₀ / 2, r₀ / 2)`
while preserving the Fourier decay bound, reducing to `MeasureTheory.ingham_levinson_oneDim`.
Translating `H` within the vanishing ball, analytically continuing the resulting spherical
exponential transforms, and invoking Stone--Weierstrass on `C(S^{2k}, ℂ)` yields `𝓕 H = 0`.

## Main declarations

* `MeasureTheory.IsInghamDecayProfile.scale`: closure of Ingham decay profiles under positive
  amplitude and argument dilations `t ↦ c * θ (a * t)`.
* `MeasureTheory.ingham_levinson_euclidean_odd`: `L¹` Ingham--Levinson uniqueness on
  `EuclideanSpace ℝ (Fin (2 * k + 1))` for `k ≥ 1`.
* `MeasureTheory.ingham_levinson_euclidean_odd_continuous`: pointwise continuous version on
  `EuclideanSpace ℝ (Fin (2 * k + 1))` for `k ≥ 1`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal FourierTransform InnerProductSpace Real

namespace MeasureTheory

/-! ### Section 1: Scaling Closure of Ingham Decay Profiles -/

private lemma summable_of_summable_mul_div {θ : ℝ → ℝ}
    (hθ_anti : AntitoneOn θ (Set.Ici 0)) (hθ_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ θ t)
    {K : ℕ} (hK : 1 ≤ K) (hsum : Summable (fun m : ℕ ↦ θ ((K : ℝ) * m) / m)) :
    Summable (fun k : ℕ ↦ θ k / k) := by
  have hnn : ∀ k : ℕ, 0 ≤ θ k / k := fun k ↦ by
    rcases eq_or_ne k 0 with rfl | _
    · simp
    · exact div_nonneg (hθ_nn k (Nat.cast_nonneg k)) (Nat.cast_nonneg k)
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hK)
  have hblock : ∀ n : ℕ, ∑ k ∈ Finset.range (K * n), θ k / k =
      ∑ m ∈ Finset.range n, ∑ r ∈ Finset.range K,
        θ ((K * m + r : ℕ) : ℝ) / ((K * m + r : ℕ) : ℝ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]
  have hterm : ∀ m : ℕ, 1 ≤ m →
      ∑ r ∈ Finset.range K, θ ((K * m + r : ℕ) : ℝ) / ((K * m + r : ℕ) : ℝ) ≤
        θ ((K : ℝ) * m) / m := by
    intro m hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hm)
    have hKM_pos : (0 : ℝ) < K * m := mul_pos hK_pos hm_pos
    have hr_le : ∀ r ∈ Finset.range K,
        θ ((K * m + r : ℕ) : ℝ) / ((K * m + r : ℕ) : ℝ) ≤
          (K : ℝ)⁻¹ * (θ ((K : ℝ) * m) / m) := fun r _ ↦ by
      have hge : (K : ℝ) * m ≤ ((K * m + r : ℕ) : ℝ) := by push_cast; linarith
      have hanti : θ ((K * m + r : ℕ) : ℝ) ≤ θ ((K : ℝ) * m) :=
        hθ_anti hKM_pos.le (hKM_pos.le.trans hge) hge
      calc θ ((K * m + r : ℕ) : ℝ) / ((K * m + r : ℕ) : ℝ)
          ≤ θ ((K : ℝ) * m) / ((K * m + r : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right hanti (hKM_pos.le.trans hge)
        _ ≤ θ ((K : ℝ) * m) / ((K : ℝ) * m) :=
            div_le_div_of_nonneg_left (hθ_nn _ hKM_pos.le) hKM_pos hge
        _ = (K : ℝ)⁻¹ * (θ ((K : ℝ) * m) / m) := by field_simp [hK_pos.ne']
    calc ∑ r ∈ Finset.range K, θ ((K * m + r : ℕ) : ℝ) / ((K * m + r : ℕ) : ℝ)
        ≤ ∑ _ ∈ Finset.range K, (K : ℝ)⁻¹ * (θ ((K : ℝ) * m) / m) := Finset.sum_le_sum hr_le
      _ = θ ((K : ℝ) * m) / m := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← mul_assoc, mul_inv_cancel₀ hK_pos.ne', one_mul]
  have hKm_nn : ∀ m : ℕ, 0 ≤ θ ((K : ℝ) * m) / m := fun m ↦ by
    rcases eq_or_ne m 0 with rfl | _
    · simp
    · exact div_nonneg (hθ_nn _ (by positivity)) (Nat.cast_nonneg m)
  let B : ℝ := (∑ r ∈ Finset.range K, θ r / r) + ∑' m : ℕ, θ ((K : ℝ) * m) / m
  refine summable_of_sum_le (c := B) hnn fun s ↦ ?_
  obtain ⟨N, hN⟩ := s.exists_nat_subset_range
  have hs_le : ∑ k ∈ s, θ k / k ≤ ∑ k ∈ Finset.range (K * (N + 1)), θ k / k :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (hN.trans (Finset.range_mono (by nlinarith))) (fun k _ _ ↦ hnn k)
  have hsplit : ∑ m ∈ Finset.range (N + 1), ∑ r ∈ Finset.range K,
      θ ((K * m + r : ℕ) : ℝ) / ((K * m + r : ℕ) : ℝ) =
      (∑ r ∈ Finset.range K, θ r / r) +
        ∑ m ∈ Finset.Ico 1 (N + 1), ∑ r ∈ Finset.range K,
          θ ((K * m + r : ℕ) : ℝ) / ((K * m + r : ℕ) : ℝ) := by
    rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos N)]; simp
  calc ∑ k ∈ s, θ k / k
      ≤ ∑ k ∈ Finset.range (K * (N + 1)), θ k / k := hs_le
    _ = (∑ r ∈ Finset.range K, θ r / r) +
          ∑ m ∈ Finset.Ico 1 (N + 1), ∑ r ∈ Finset.range K,
            θ ((K * m + r : ℕ) : ℝ) / ((K * m + r : ℕ) : ℝ) :=
        (hblock (N + 1)).trans hsplit
    _ ≤ (∑ r ∈ Finset.range K, θ r / r) +
          ∑ m ∈ Finset.Ico 1 (N + 1), θ ((K : ℝ) * m) / m := by
        gcongr with m hm; exact hterm m (Finset.mem_Ico.mp hm).1
    _ ≤ (∑ r ∈ Finset.range K, θ r / r) +
          ∑ m ∈ Finset.range (N + 1), θ ((K : ℝ) * m) / m :=
        add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg
          (fun m hm ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hm).2)
          (fun m _ _ ↦ hKm_nn m))
    _ ≤ B := by
        dsimp only [B]; gcongr
        exact hsum.sum_le_tsum (Finset.range (N + 1)) (fun m _ ↦ hKm_nn m)

/-- Positive amplitude and argument dilations preserve `MeasureTheory.IsInghamDecayProfile`:
if `θ` is an Ingham decay profile and `0 < c`, `0 < a`, then `t ↦ c * θ (a * t)` is also an
Ingham decay profile. -/
theorem IsInghamDecayProfile.scale {θ : ℝ → ℝ} (hθ : IsInghamDecayProfile θ)
    {c a : ℝ} (hc : 0 < c) (ha : 0 < a) :
    IsInghamDecayProfile (fun t ↦ c * θ (a * t)) := by
  refine ⟨fun x hx y hy hxy ↦ ?_, fun t ht ↦ ?_, ?_, fun hsum ↦ ?_⟩
  · exact mul_le_mul_of_nonneg_left
      (hθ.antitoneOn (mul_nonneg ha.le hx) (mul_nonneg ha.le hy)
        (mul_le_mul_of_nonneg_left hxy ha.le)) hc.le
  · exact mul_nonneg hc.le (hθ.nonneg (a * t) (mul_nonneg ha.le ht))
  · simpa [mul_zero] using (hθ.tendsto_zero.comp (tendsto_id.const_mul_atTop' ha)).const_mul c
  · let K : ℕ := max 1 (Nat.ceil a)
    have hK1 : 1 ≤ K := le_max_left _ _
    have haK : a ≤ K := (Nat.le_ceil a).trans (Nat.cast_le.mpr (le_max_right _ _))
    have hK_sum : Summable (fun m : ℕ ↦ θ ((K : ℝ) * m) / m) := by
      refine Summable.of_nonneg_of_le (fun m ↦ ?_) (fun m ↦ ?_) (hsum.mul_left c⁻¹)
      · rcases eq_or_ne m 0 with rfl | _
        · simp
        · exact div_nonneg (hθ.nonneg _ (by positivity)) (Nat.cast_nonneg m)
      · rcases eq_or_ne m 0 with rfl | _
        · simp
        · have hle : a * m ≤ (K : ℝ) * m := mul_le_mul_of_nonneg_right haK (Nat.cast_nonneg m)
          have hanti : θ ((K : ℝ) * m) ≤ θ (a * m) :=
            hθ.antitoneOn (Set.mem_Ici.mpr (mul_nonneg ha.le (Nat.cast_nonneg m)))
              (Set.mem_Ici.mpr (by positivity)) hle
          calc θ ((K : ℝ) * m) / m
              ≤ θ (a * m) / m := div_le_div_of_nonneg_right hanti (Nat.cast_nonneg m)
            _ = c⁻¹ * (c * θ (a * m) / m) := by field_simp [hc.ne']
    exact hθ.not_summable (summable_of_summable_mul_div hθ.antitoneOn hθ.nonneg hK1 hK_sum)

/-! ### Section 2: Odd-Dimensional Euclidean Ingham--Levinson Uniqueness -/

section OddEuclidean

private def fwdDiff (δ : ℝ) : ℕ → (ℝ → ℂ) → ℝ → ℂ
  | 0, g => g
  | m + 1, g => fwdDiff δ m (fun s ↦ g (s + δ) - g s)

private lemma fwdDiff_zero_fn (δ : ℝ) (m : ℕ) :
    fwdDiff δ m (0 : ℝ → ℂ) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h0 : (fun s : ℝ ↦ (0 : ℝ → ℂ) (s + δ) - (0 : ℝ → ℂ) s) = 0 := by ext; simp
    rw [fwdDiff, h0, ih]

private lemma fwdDiff_add (δ : ℝ) (m : ℕ) (g₁ g₂ : ℝ → ℂ) :
    fwdDiff δ m (fun s ↦ g₁ s + g₂ s) = fun s ↦ fwdDiff δ m g₁ s + fwdDiff δ m g₂ s := by
  induction m generalizing g₁ g₂ with
  | zero => rfl
  | succ m ih =>
    have hrew : (fun s ↦ (g₁ (s + δ) + g₂ (s + δ)) - (g₁ s + g₂ s)) =
        fun s ↦ (g₁ (s + δ) - g₁ s) + (g₂ (s + δ) - g₂ s) := by ext; ring
    rw [fwdDiff, hrew, ih]; rfl

private lemma fwdDiff_const_mul (δ : ℝ) (m : ℕ) (c : ℂ) (g : ℝ → ℂ) :
    fwdDiff δ m (fun s ↦ c * g s) = fun s ↦ c * fwdDiff δ m g s := by
  induction m generalizing g with
  | zero => rfl
  | succ m ih =>
    have hrew : (fun s ↦ c * g (s + δ) - c * g s) = fun s ↦ c * (g (s + δ) - g s) := by
      ext; ring
    rw [fwdDiff, hrew, ih]; rfl

private lemma fwdDiff_finset_sum {ι : Type*} (δ : ℝ) (m : ℕ) (S : Finset ι) (g : ι → ℝ → ℂ) :
    fwdDiff δ m (fun s ↦ ∑ i ∈ S, g i s) = fun s ↦ ∑ i ∈ S, fwdDiff δ m (g i) s := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact fwdDiff_zero_fn δ m
  | @insert a S ha ih =>
    have hrew : (fun s ↦ ∑ i ∈ insert a S, g i s) =
        fun s ↦ g a s + ∑ i ∈ S, g i s := funext fun s ↦ Finset.sum_insert ha
    rw [hrew, fwdDiff_add, ih]
    ext s; dsimp only
    exact (Finset.sum_insert (f := fun i ↦ fwdDiff δ m (g i) s) ha).symm

private lemma fwdDiff_pow_eq_zero_of_lt (δ : ℝ) :
    ∀ (m j : ℕ), j < m → fwdDiff δ m (fun s : ℝ ↦ (s : ℂ) ^ j) = 0
  | 0, _, hj => absurd hj (Nat.not_lt_zero _)
  | m + 1, j, hj => by
    have hstep : (fun s : ℝ ↦ ((s + δ : ℝ) : ℂ) ^ j - (s : ℂ) ^ j) =
        fun s : ℝ ↦ ∑ r ∈ Finset.range j,
          ((j.choose r : ℂ) * (δ : ℂ) ^ (j - r)) * (s : ℂ) ^ r := by
      ext s
      rw [Complex.ofReal_add, add_pow, Finset.sum_range_succ, Nat.sub_self, pow_zero,
        Nat.choose_self, Nat.cast_one, mul_one, mul_one, add_sub_cancel_right]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    rw [fwdDiff, hstep, fwdDiff_finset_sum]
    ext s
    simp only [Pi.zero_apply]
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hrm : r < m := lt_of_lt_of_le (Finset.mem_range.mp hr) (Nat.lt_succ_iff.mp hj)
    rw [fwdDiff_const_mul, fwdDiff_pow_eq_zero_of_lt δ m r hrm]; simp

private lemma fwdDiff_congr_on {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ {m : ℕ} {g₁ g₂ : ℝ → ℂ} {s : ℝ},
      (∀ t : ℝ, s ≤ t → t ≤ s + (m : ℝ) * δ → g₁ t = g₂ t) →
      fwdDiff δ m g₁ s = fwdDiff δ m g₂ s
  | 0, g₁, g₂, s, h => h s le_rfl (by simp)
  | m + 1, g₁, g₂, s, h => by
    rw [fwdDiff, fwdDiff]
    refine fwdDiff_congr_on hδ fun t ht1 ht2 ↦ ?_
    have hm1 : ((m + 1 : ℕ) : ℝ) * δ = (m : ℝ) * δ + δ := by push_cast; ring
    have h1 : g₁ (t + δ) = g₂ (t + δ) := h (t + δ) (by linarith) (by linarith)
    have h2 : g₁ t = g₂ t := h t ht1 (by linarith)
    rw [h1, h2]

private lemma integrable_fwdDiff (δ : ℝ) :
    ∀ (m : ℕ) {g : ℝ → ℂ}, Integrable g volume → Integrable (fwdDiff δ m g) volume
  | 0, _, hg => hg
  | m + 1, _, hg => integrable_fwdDiff δ m ((hg.comp_add_right δ).sub hg)

private lemma norm_exp_two_pi_I_mul_real (t : ℝ) :
    ‖Complex.exp (2 * π * I * (t : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  have hre : (2 * (π : ℂ) * I * (t : ℂ)).re = 0 := by
    rw [show 2 * (π : ℂ) * I * (t : ℂ) = ((2 * π * t : ℝ) : ℂ) * I by push_cast; ring]
    simp
  rw [hre, Real.exp_zero]

private lemma fourier_fwdDiff (δ : ℝ) :
    ∀ (m : ℕ) {g : ℝ → ℂ}, Integrable g volume → ∀ u : ℝ,
      𝓕 (fwdDiff δ m g) u =
        (Complex.exp (2 * π * I * (δ : ℂ) * (u : ℂ)) - 1) ^ m * 𝓕 g u
  | 0, _, _, _ => by simp [fwdDiff]
  | m + 1, g, hg, u => by
    have h1 : Integrable (fun s : ℝ ↦ g (s + δ) - g s) volume :=
      (hg.comp_add_right δ).sub hg
    rw [fwdDiff, fourier_fwdDiff δ m h1 u]
    have hnorm1 : ∀ s : ℝ, ‖Complex.exp (-2 * π * I * (s : ℂ) * (u : ℂ))‖ = 1 := fun s ↦ by
      simpa [Complex.ofReal_neg, Complex.ofReal_mul, mul_assoc] using
        norm_exp_two_pi_I_mul_real (-(s * u))
    have hint_a : Integrable (fun s : ℝ ↦
        Complex.exp (-2 * π * I * (s : ℂ) * (u : ℂ)) * g (s + δ)) volume :=
      (hg.comp_add_right δ).norm.mono'
        (((by fun_prop : Continuous fun s : ℝ ↦
          Complex.exp (-2 * π * I * (s : ℂ) * (u : ℂ))).aestronglyMeasurable).mul
          (hg.comp_add_right δ).aestronglyMeasurable)
        (.of_forall fun s ↦ by rw [norm_mul, hnorm1 s, one_mul])
    have hint_b : Integrable (fun s : ℝ ↦
        Complex.exp (-2 * π * I * (s : ℂ) * (u : ℂ)) * g s) volume :=
      hg.norm.mono'
        (((by fun_prop : Continuous fun s : ℝ ↦
          Complex.exp (-2 * π * I * (s : ℂ) * (u : ℂ))).aestronglyMeasurable).mul
          hg.aestronglyMeasurable)
        (.of_forall fun s ↦ by rw [norm_mul, hnorm1 s, one_mul])
    have heq_f : ∀ f' : ℝ → ℂ, 𝓕 f' u =
        ∫ s : ℝ, Complex.exp (-2 * π * I * (s : ℂ) * (u : ℂ)) * f' s := fun f' ↦ by
      rw [Real.fourier_eq']
      refine integral_congr_ae (.of_forall fun s ↦ ?_)
      simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
      congr 2; push_cast; ring
    have hshift : 𝓕 (fun s : ℝ ↦ g (s + δ) - g s) u =
        (Complex.exp (2 * π * I * (δ : ℂ) * (u : ℂ)) - 1) * 𝓕 g u := by
      rw [heq_f, heq_f]
      have hsub : (∫ s : ℝ, Complex.exp (-2 * π * I * (s : ℂ) * (u : ℂ)) * (g (s + δ) - g s)) =
          (∫ s : ℝ, Complex.exp (-2 * π * I * (s : ℂ) * (u : ℂ)) * g (s + δ)) -
            ∫ s : ℝ, Complex.exp (-2 * π * I * (s : ℂ) * (u : ℂ)) * g s := by
        simp_rw [mul_sub]; exact integral_sub hint_a hint_b
      rw [hsub]
      have htr := integral_add_right_eq_self (μ := volume)
        (fun t : ℝ ↦ Complex.exp (-2 * π * I * ((t - δ : ℝ) : ℂ) * (u : ℂ)) * g t) δ
      have htr' : (∫ s : ℝ, Complex.exp (-2 * π * I * (s : ℂ) * (u : ℂ)) * g (s + δ)) =
          Complex.exp (2 * π * I * (δ : ℂ) * (u : ℂ)) *
            ∫ t : ℝ, Complex.exp (-2 * π * I * (t : ℂ) * (u : ℂ)) * g t := by
        calc (∫ s : ℝ, Complex.exp (-2 * π * I * (s : ℂ) * (u : ℂ)) * g (s + δ))
            = ∫ t : ℝ, Complex.exp (-2 * π * I * ((t - δ : ℝ) : ℂ) * (u : ℂ)) * g t := by
              rw [← htr]
              exact integral_congr_ae (.of_forall fun s ↦ by dsimp only; rw [add_sub_cancel_right])
          _ = ∫ t : ℝ, Complex.exp (2 * π * I * (δ : ℂ) * (u : ℂ)) *
                (Complex.exp (-2 * π * I * (t : ℂ) * (u : ℂ)) * g t) := by
              refine integral_congr_ae (.of_forall fun t ↦ ?_)
              dsimp only; rw [← mul_assoc, ← Complex.exp_add]
              congr 2; push_cast; ring
          _ = _ := integral_const_mul _ _
      rw [htr']; ring
    rw [hshift, pow_succ]; ring

private def sliceKernel (k : ℕ) {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (s : ℝ) : ℂ :=
  if |s| < ‖x‖ then ((‖x‖⁻¹ * (1 - (s / ‖x‖) ^ 2) ^ (k - 1) : ℝ) : ℂ) else 0

private lemma norm_sliceKernel_le (k : ℕ) {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    ‖sliceKernel k x s‖ ≤ (Set.Ioo (-‖x‖) ‖x‖).indicator (fun _ ↦ ‖x‖⁻¹) s := by
  rw [sliceKernel]
  split_ifs with hs
  · have hmem : s ∈ Set.Ioo (-‖x‖) ‖x‖ := abs_lt.mp hs
    have hx_pos : 0 < ‖x‖ := (abs_nonneg s).trans_lt hs
    have hdiv : (s / ‖x‖) ^ 2 < 1 := by
      rw [div_pow, div_lt_one (by positivity), ← sq_abs]
      exact pow_lt_pow_left₀ hs (abs_nonneg s) two_ne_zero
    have h01 : 0 ≤ (1 - (s / ‖x‖) ^ 2) ^ (k - 1) ∧ (1 - (s / ‖x‖) ^ 2) ^ (k - 1) ≤ 1 :=
      ⟨pow_nonneg (by linarith) _,
        pow_le_one₀ (by linarith) (by linarith [sq_nonneg (s / ‖x‖)])⟩
    rw [Set.indicator_of_mem hmem, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hx_pos.le) h01.1)]
    exact mul_le_of_le_one_right (inv_nonneg.mpr hx_pos.le) h01.2
  · have hnmem : s ∉ Set.Ioo (-‖x‖) ‖x‖ := fun h ↦ hs (abs_lt.mpr h)
    rw [Set.indicator_of_notMem hnmem, norm_zero]

private lemma lintegral_sliceKernel_le (k : ℕ) {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ∫⁻ s : ℝ, ‖sliceKernel k x s‖ₑ ≤ 2 := by
  rcases eq_or_lt_of_le (norm_nonneg x) with hx0 | hx_pos
  · have hzero : ∀ s : ℝ, sliceKernel k x s = 0 := fun s ↦ by
      have hnot : ¬ |s| < ‖x‖ := by rw [← hx0]; exact not_lt_of_ge (abs_nonneg s)
      simp [sliceKernel, hnot]
    simp [hzero]
  · calc ∫⁻ s : ℝ, ‖sliceKernel k x s‖ₑ
        ≤ ∫⁻ s : ℝ, ENNReal.ofReal ((Set.Ioo (-‖x‖) ‖x‖).indicator (fun _ ↦ ‖x‖⁻¹) s) := by
          refine lintegral_mono fun s ↦ ?_
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (norm_sliceKernel_le k x s)
      _ = ∫⁻ _ in Set.Ioo (-‖x‖) ‖x‖, ENNReal.ofReal (‖x‖⁻¹) := by
          rw [← lintegral_indicator measurableSet_Ioo]
          refine lintegral_congr fun s ↦ ?_
          by_cases hs : s ∈ Set.Ioo (-‖x‖) ‖x‖ <;> simp [hs]
      _ = 2 := by
          have hmul : ‖x‖⁻¹ * (2 * ‖x‖) = 2 := by field_simp [hx_pos.ne']
          rw [setLIntegral_const, Real.volume_Ioo, show ‖x‖ - -‖x‖ = 2 * ‖x‖ by ring,
            ← ENNReal.ofReal_mul (inv_nonneg.mpr hx_pos.le), hmul, ENNReal.ofReal_ofNat]

private lemma integral_sphere_cexp_eq_sliceKernel {k : ℕ} (hk : 1 ≤ k)
    {x : EuclideanSpace ℝ (Fin (2 * k + 1))} (hx : x ≠ 0) (u : ℝ) :
    ∫ (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * k + 1))) 1),
        Complex.exp (-2 * π * I * (u : ℂ) *
          (⟪x, (ω : EuclideanSpace ℝ (Fin (2 * k + 1)))⟫_ℝ : ℂ))
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (2 * k + 1))) =
      ((ProbabilityTheory.beta (1 / 2) (k : ℝ))⁻¹ : ℂ) *
        ∫ s : ℝ, Complex.exp (-2 * π * I * (u : ℂ) * (s : ℂ)) * sliceKernel k x s := by
  let E := EuclideanSpace ℝ (Fin (2 * k + 1))
  have hd : 2 ≤ Module.finrank ℝ E := by rw [finrank_euclideanSpace_fin]; omega
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hk)
  have hbeta_pos : 0 < ProbabilityTheory.beta (1 / 2) (k : ℝ) :=
    ProbabilityTheory.beta_pos (by norm_num) hk_pos
  have hshape : ((Module.finrank ℝ E : ℝ) - 1) / 2 = (k : ℝ) := by
    rw [finrank_euclideanSpace_fin]; push_cast; ring
  have hmap1 := TauCeti.Probability.map_inner_uniformSphereMeasure (E := E) hd x
  rw [hshape] at hmap1
  have hlhs : ∫ (ω : Metric.sphere (0 : E) 1),
        Complex.exp (-2 * π * I * (u : ℂ) * (⟪x, (ω : E)⟫_ℝ : ℂ))
        ∂TauCeti.Probability.uniformSphereMeasure E =
      ∫ (z : ℝ), Complex.exp (-2 * π * I * (u : ℂ) * ((‖x‖ * z : ℝ) : ℂ))
        ∂((ProbabilityTheory.betaMeasure (k : ℝ) (k : ℝ)).map (fun t ↦ -1 + 2 * t)) := by
    have h1 := integral_map (μ := TauCeti.Probability.uniformSphereMeasure E)
      (φ := fun ω : Metric.sphere (0 : E) 1 ↦ ⟪x, (ω : E)⟫_ℝ) (by fun_prop)
      (f := fun s : ℝ ↦ Complex.exp (-2 * π * I * (u : ℂ) * (s : ℂ))) (by fun_prop)
    rw [← h1, hmap1, integral_map (by fun_prop) (by fun_prop),
      integral_map (by fun_prop) (by fun_prop)]
  rw [hlhs, TauCeti.Probability.betaMeasure_map_centered_eq_withDensity (k : ℝ)]
  let dens : ℝ → ℝ≥0∞ := (Set.Ioo (-1 : ℝ) 1).indicator fun z ↦
    ENNReal.ofReal ((1 - z ^ 2) ^ ((k : ℝ) - 1) / ProbabilityTheory.beta (1 / 2) (k : ℝ))
  have hdens_meas : Measurable dens :=
    (ENNReal.measurable_ofReal.comp (by fun_prop)).indicator measurableSet_Ioo
  have hdens_lt : ∀ᵐ z : ℝ ∂volume, dens z < ⊤ := .of_forall fun z ↦ by
    dsimp only [dens]; by_cases hz : z ∈ Set.Ioo (-1 : ℝ) 1 <;> simp [hz]
  rw [integral_withDensity_eq_integral_toReal_smul hdens_meas hdens_lt]
  have hcomp := Measure.integral_comp_mul_left
    (fun s : ℝ ↦ Complex.exp (-2 * π * I * (u : ℂ) * (s : ℂ)) * sliceKernel k x s)
    (a := ‖x‖)
  have hrhs : ∫ s : ℝ, Complex.exp (-2 * π * I * (u : ℂ) * (s : ℂ)) * sliceKernel k x s =
      ‖x‖ • ∫ z : ℝ, Complex.exp (-2 * π * I * (u : ℂ) * ((‖x‖ * z : ℝ) : ℂ)) *
        sliceKernel k x (‖x‖ * z) := by
    rw [hcomp, abs_of_pos (inv_pos.mpr hx_pos), smul_smul,
      mul_inv_cancel₀ hx_pos.ne', one_smul]
  rw [hrhs, Complex.real_smul, ← mul_assoc, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only [dens]
  by_cases hz : z ∈ Set.Ioo (-1 : ℝ) 1
  · have hz_abs : |z| < 1 := abs_lt.mpr hz
    have hxz : |‖x‖ * z| < ‖x‖ := by
      rw [abs_mul, abs_of_pos hx_pos]; exact mul_lt_of_lt_one_right hx_pos hz_abs
    have h1z : 0 < 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
    have hrpow : (1 - z ^ 2) ^ ((k : ℝ) - 1) = (1 - z ^ 2) ^ (k - 1) := by
      rw [show (k : ℝ) - 1 = ((k - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hk, Nat.cast_one],
        Real.rpow_natCast]
    rw [Set.indicator_of_mem hz, ENNReal.toReal_ofReal (div_nonneg
      (Real.rpow_nonneg h1z.le _) hbeta_pos.le), hrpow, Complex.real_smul]
    simp only [sliceKernel, hxz, ↓reduceIte]
    rw [mul_div_cancel_left₀ z hx_pos.ne']
    push_cast
    calc (((1 - z ^ 2) ^ (k - 1) / ProbabilityTheory.beta (1 / 2) (k : ℝ) : ℂ)) *
          Complex.exp (-2 * π * I * (u : ℂ) * ((‖x‖ : ℂ) * (z : ℂ)))
        = (ProbabilityTheory.beta (1 / 2) (k : ℝ) : ℂ)⁻¹ * (‖x‖ : ℂ) *
            (Complex.exp (-2 * π * I * (u : ℂ) * ((‖x‖ : ℂ) * (z : ℂ))) *
              ((‖x‖ : ℂ)⁻¹ * (1 - z ^ 2) ^ (k - 1))) := by
            field_simp [Complex.ofReal_ne_zero.mpr hx_pos.ne',
              Complex.ofReal_ne_zero.mpr hbeta_pos.ne']
      _ = _ := by simp
  · have hxz : ¬ |‖x‖ * z| < ‖x‖ := by
      rw [abs_mul, abs_of_pos hx_pos, not_lt]
      have hz1 : 1 ≤ |z| := le_of_not_gt fun h ↦ hz (abs_lt.mp h)
      exact le_mul_of_one_le_right hx_pos.le hz1
    rw [Set.indicator_of_notMem hz, ENNReal.toReal_zero, zero_smul]
    simp only [sliceKernel, hxz, ↓reduceIte, mul_zero]

private lemma sphere_avg_fourier_eq_zero {k : ℕ} (hk : 1 ≤ k)
    {θ₁ : ℝ → ℝ} (hθ₁ : IsInghamDecayProfile θ₁) {r₀ : ℝ} (hr₀ : 0 < r₀)
    {H : EuclideanSpace ℝ (Fin (2 * k + 1)) → ℂ} (hH : Integrable H volume)
    (hvan : ∀ᵐ x ∂volume, x ∈ Metric.ball 0 r₀ → H x = 0)
    {C : ℝ} (hdec : ∀ ξ : EuclideanSpace ℝ (Fin (2 * k + 1)),
      ‖𝓕 H ξ‖ ≤ C * Real.exp (-θ₁ ‖ξ‖ * ‖ξ‖)) (u : ℝ) (hu : u ≠ 0) :
    ∫ (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * k + 1))) 1),
        𝓕 H (u • (ω : EuclideanSpace ℝ (Fin (2 * k + 1))))
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (2 * k + 1))) = 0 := by
  let E := EuclideanSpace ℝ (Fin (2 * k + 1))
  have : Nonempty (Fin (2 * k + 1)) := Fin.pos_iff_nonempty.mp (by omega)
  have : Nontrivial E := inferInstance
  let b : ℝ := (ProbabilityTheory.beta (1 / 2) (k : ℝ))⁻¹
  have hb_pos : 0 < b := inv_pos.mpr (ProbabilityTheory.beta_pos (by norm_num) (by positivity))
  let F : E × ℝ → ℂ := fun p ↦ (b : ℂ) * H p.1 * sliceKernel k p.1 p.2
  have hK_meas : Measurable (fun p : E × ℝ ↦ sliceKernel k p.1 p.2) := by
    refine Measurable.ite (isOpen_lt (continuous_abs.comp continuous_snd)
      (continuous_norm.comp continuous_fst)).measurableSet ?_ measurable_const
    exact Complex.measurable_ofReal.comp
      (((measurable_norm.comp measurable_fst).inv).mul
        (((measurable_const.sub (((measurable_snd.div
          (measurable_norm.comp measurable_fst)).pow_const 2)))).pow_const (k - 1)))
  have hF_meas : AEStronglyMeasurable F (volume.prod volume) :=
    ((hH.aestronglyMeasurable.comp_fst.const_mul (b : ℂ)).mul hK_meas.aestronglyMeasurable)
  have hF_int : Integrable F (volume.prod volume) := by
    refine ⟨hF_meas, ?_⟩
    rw [hasFiniteIntegral_def, lintegral_prod _ hF_meas.eNorm]
    have hle : ∀ x : E, ∫⁻ s : ℝ, ‖F (x, s)‖ₑ ≤ ENNReal.ofReal (2 * b) * ‖H x‖ₑ := fun x ↦ by
      simp only [F, eNorm_mul]
      have hKx_meas : Measurable (fun s : ℝ ↦ sliceKernel k x s) :=
        hK_meas.comp (measurable_const.prodMk measurable_id)
      rw [lintegral_const_mul'' (‖(b : ℂ)‖ₑ * ‖H x‖ₑ) hKx_meas.aemeasurable.eNorm]
      have hb_en : ‖(b : ℂ)‖ₑ = ENNReal.ofReal b := by
        rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hb_pos.le]
      rw [hb_en]
      calc ENNReal.ofReal b * ‖H x‖ₑ * ∫⁻ s : ℝ, ‖sliceKernel k x s‖ₑ
          ≤ ENNReal.ofReal b * ‖H x‖ₑ * 2 := by gcongr; exact lintegral_sliceKernel_le k x
        _ = ENNReal.ofReal (2 * b) * ‖H x‖ₑ := by
            rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]; ring
    refine lt_of_le_of_lt (lintegral_mono hle) ?_
    rw [lintegral_const_mul'' _ hH.aestronglyMeasurable.aemeasurable.eNorm]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hH.hasFiniteIntegral
  let g : ℝ → ℂ := fun s ↦ ∫ x : E, F (x, s)
  have hg_int : Integrable g volume := hF_int.integral_prod_right
  have hg_fourier : ∀ ξ : ℝ, 𝓕 g ξ =
      ∫ (ω : Metric.sphere (0 : E) 1), 𝓕 H (ξ • (ω : E))
        ∂TauCeti.Probability.uniformSphereMeasure E := fun ξ ↦ by
    let G₁ : E × ℝ → ℂ := fun p ↦ Complex.exp (-2 * π * I * (ξ : ℂ) * (p.2 : ℂ)) * F p
    have hG₁_int : Integrable G₁ (volume.prod volume) := by
      refine hF_int.norm.mono' (((by fun_prop : Continuous fun p : E × ℝ ↦
        Complex.exp (-2 * π * I * (ξ : ℂ) * (p.2 : ℂ))).aestronglyMeasurable).mul hF_meas)
        (.of_forall fun p ↦ ?_)
      dsimp only [G₁]; rw [norm_mul]
      have h1 : ‖Complex.exp (-2 * π * I * (ξ : ℂ) * (p.2 : ℂ))‖ = 1 := by
        simpa [Complex.ofReal_neg, Complex.ofReal_mul, mul_assoc] using
          norm_exp_two_pi_I_mul_real (-(ξ * p.2))
      rw [h1, one_mul]
    have hfg : 𝓕 g ξ = ∫ s : ℝ, ∫ x : E, G₁ (x, s) := by
      rw [Real.fourier_eq']
      refine integral_congr_ae (hF_int.prod_left_ae.mono fun s _ ↦ ?_)
      simp only [g, G₁, smul_eq_mul, RCLike.inner_apply, conj_trivial]
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; congr 2; push_cast; ring)
    rw [hfg, ← integral_integral_swap hG₁_int]
    have hx_eq : ∀ᵐ x : E ∂volume, (∫ s : ℝ, G₁ (x, s)) =
        H x * ∫ (ω : Metric.sphere (0 : E) 1),
          Complex.exp (-2 * π * I * (ξ : ℂ) * (⟪x, (ω : E)⟫_ℝ : ℂ))
          ∂TauCeti.Probability.uniformSphereMeasure E := by
      filter_upwards [hvan] with x hx_van
      by_cases hx0 : x = 0
      · subst hx0
        have h0 : H 0 = 0 := hx_van (Metric.mem_ball_self hr₀)
        simp [G₁, F, h0]
      · have hrew : (fun s : ℝ ↦ G₁ (x, s)) = fun s : ℝ ↦
            (H x * (b : ℂ)) *
              (Complex.exp (-2 * π * I * (ξ : ℂ) * (s : ℂ)) * sliceKernel k x s) := by
          ext s; dsimp only [G₁, F]; ring
        rw [hrew, integral_const_mul, mul_assoc, integral_sphere_cexp_eq_sliceKernel hk hx0 ξ]
        simp only [b, Complex.ofReal_inv]
    rw [integral_congr_ae hx_eq]
    let σ_E := TauCeti.Probability.uniformSphereMeasure E
    let G₂ : E × Metric.sphere (0 : E) 1 → ℂ := fun q ↦
      H q.1 * Complex.exp (-2 * π * I * (ξ : ℂ) * (⟪q.1, (q.2 : E)⟫_ℝ : ℂ))
    have hG₂_meas : AEStronglyMeasurable G₂ (volume.prod σ_E) :=
      (hH.aestronglyMeasurable.comp_fst).mul (by fun_prop : Continuous fun q :
        E × Metric.sphere (0 : E) 1 ↦
        Complex.exp (-2 * π * I * (ξ : ℂ) * (⟪q.1, (q.2 : E)⟫_ℝ : ℂ))).aestronglyMeasurable
    have hG₂_int : Integrable G₂ (volume.prod σ_E) := by
      refine ⟨hG₂_meas, ?_⟩
      rw [hasFiniteIntegral_def, lintegral_prod _ hG₂_meas.eNorm]
      have hle : ∀ x : E, ∫⁻ ω : Metric.sphere (0 : E) 1, ‖G₂ (x, ω)‖ₑ ∂σ_E ≤ ‖H x‖ₑ := fun x ↦ by
        have h1 : ∀ ω : Metric.sphere (0 : E) 1, ‖G₂ (x, ω)‖ₑ = ‖H x‖ₑ := fun ω ↦ by
          rw [← ofReal_norm, ← ofReal_norm]
          congr 1; simp only [G₂, norm_mul]
          have hnm : ‖Complex.exp (-2 * π * I * (ξ : ℂ) * (⟪x, (ω : E)⟫_ℝ : ℂ))‖ = 1 := by
            simpa [Complex.ofReal_neg, Complex.ofReal_mul, mul_assoc] using
              norm_exp_two_pi_I_mul_real (-(ξ * ⟪x, (ω : E)⟫_ℝ))
          rw [hnm, mul_one]
        simp [h1, σ_E]
      exact lt_of_le_of_lt (lintegral_mono hle) hH.hasFiniteIntegral
    have hpull : (∫ x : E, H x * ∫ (ω : Metric.sphere (0 : E) 1),
          Complex.exp (-2 * π * I * (ξ : ℂ) * (⟪x, (ω : E)⟫_ℝ : ℂ))
          ∂σ_E) =
        ∫ x : E, ∫ (ω : Metric.sphere (0 : E) 1), G₂ (x, ω) ∂σ_E :=
      integral_congr_ae (.of_forall fun x ↦ (integral_const_mul _ _).symm)
    rw [hpull, integral_integral_swap hG₂_int]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only
    rw [Real.fourier_eq']
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [G₂, smul_eq_mul, inner_smul_right]
    rw [mul_comm (H x)]
    congr 2; push_cast; ring
  have hg_poly : ∃ a : ℕ → ℂ, ∀ s ∈ Set.Ioo (-r₀) r₀,
      g s = ∑ j ∈ Finset.range k, a j * (s : ℂ) ^ (2 * j) := by
    let term : ℕ → E → ℂ := fun j x ↦
      if r₀ ≤ ‖x‖ then
        (b : ℂ) * H x * (((-1 : ℂ) ^ j * ((k - 1).choose j : ℂ)) / (‖x‖ : ℂ) ^ (2 * j + 1))
      else 0
    have hterm_int : ∀ j : ℕ, Integrable (term j) volume := fun j ↦ by
      have hm : MeasurableSet {x : E | r₀ ≤ ‖x‖} :=
        (isClosed_le continuous_const continuous_norm).measurableSet
      have hmeas_fac : Measurable (fun x : E ↦
          (((-1 : ℂ) ^ j * ((k - 1).choose j : ℂ)) / (‖x‖ : ℂ) ^ (2 * j + 1))) :=
        measurable_const.div ((Complex.measurable_ofReal.comp measurable_norm).pow_const _)
      have hterm_ind : term j = ({x : E | r₀ ≤ ‖x‖}).indicator (fun x ↦
          (b : ℂ) * H x * (((-1 : ℂ) ^ j * ((k - 1).choose j : ℂ)) / (‖x‖ : ℂ) ^ (2 * j + 1))) := by
        ext x; simp [term, Set.indicator]
      have hmeas_t : AEStronglyMeasurable (term j) volume := by
        rw [hterm_ind]
        exact (((hH.aestronglyMeasurable.const_mul (b : ℂ)).mul
          hmeas_fac.aestronglyMeasurable)).indicator hm
      refine (hH.norm.const_mul (b * ((k - 1).choose j : ℝ) / r₀ ^ (2 * j + 1))).mono'
        hmeas_t (.of_forall fun x ↦ ?_)
      dsimp only [term]
      split_ifs with hx
      · simp only [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, one_mul,
          Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg x),
          Real.norm_of_nonneg hb_pos.le]
        have hr_pow : r₀ ^ (2 * j + 1) ≤ ‖x‖ ^ (2 * j + 1) :=
          pow_le_pow_left₀ hr₀.le hx _
        calc b * ‖H x‖ * (((k - 1).choose j : ℝ) / ‖x‖ ^ (2 * j + 1))
            ≤ b * ‖H x‖ * (((k - 1).choose j : ℝ) / r₀ ^ (2 * j + 1)) := by
              gcongr
          _ = b * ((k - 1).choose j : ℝ) / r₀ ^ (2 * j + 1) * ‖H x‖ := by ring
      · rw [norm_zero]; positivity
    refine ⟨fun j ↦ ∫ x : E, term j x, fun s hs ↦ ?_⟩
    have hs_abs : |s| < r₀ := abs_lt.mpr hs
    have hae : ∀ᵐ x : E ∂volume,
        F (x, s) = ∑ j ∈ Finset.range k, term j x * (s : ℂ) ^ (2 * j) := by
      filter_upwards [hvan] with x hx_van
      by_cases hx : r₀ ≤ ‖x‖
      · have hsx : |s| < ‖x‖ := hs_abs.trans_le hx
        have hx_pos : 0 < ‖x‖ := hr₀.trans_le hx
        have hxC : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
        simp only [F, sliceKernel, hsx, ↓reduceIte]; push_cast
        have hbin : (1 - ((s : ℂ) / (‖x‖ : ℂ)) ^ 2) ^ (k - 1) =
            ∑ j ∈ Finset.range k,
              ((-1 : ℂ) ^ j * ((k - 1).choose j : ℂ) / (‖x‖ : ℂ) ^ (2 * j)) *
                (s : ℂ) ^ (2 * j) := by
          rw [sub_eq_add_neg, add_comm, add_pow, Nat.sub_add_cancel hk]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, div_pow, div_pow, ← pow_mul, ← pow_mul]
          ring
        rw [hbin, ← mul_assoc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [term, hx, ↓reduceIte]
        rw [pow_add, pow_one]
        field_simp [hxC]
      · have hball : x ∈ Metric.ball (0 : E) r₀ := by
          rw [Metric.mem_ball, dist_zero_right]; exact lt_of_not_ge hx
        simp [F, term, hx, hx_van hball]
    have hsum_int : ∀ n : ℕ,
        Integrable (fun x : E ↦ ∑ j ∈ Finset.range n, term j x * (s : ℂ) ^ (2 * j)) volume ∧
        (∫ x : E, ∑ j ∈ Finset.range n, term j x * (s : ℂ) ^ (2 * j)) =
          ∑ j ∈ Finset.range n, (∫ x : E, term j x) * (s : ℂ) ^ (2 * j) := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        simp_rw [Finset.sum_range_succ]
        exact ⟨ih.1.add ((hterm_int n).mul_const _), by
          rw [integral_add ih.1 ((hterm_int n).mul_const _), ih.2, integral_mul_const]⟩
    exact (integral_congr_ae hae).trans (hsum_int k).2
  obtain ⟨a, ha_poly⟩ := hg_poly
  let C' : ℝ := max C 0
  have hC' : 0 ≤ C' := le_max_right _ _
  have hg_dec : ∀ ξ : ℝ, ‖𝓕 g ξ‖ ≤ C' * Real.exp (-θ₁ |ξ| * |ξ|) := fun ξ ↦ by
    rw [hg_fourier ξ]
    refine (norm_integral_le_of_norm_le_const (.of_forall fun ω ↦ ?_)).trans_eq
      (by rw [probReal_univ, mul_one])
    have hnorm_ξω : ‖ξ • (ω : E)‖ = |ξ| := by
      rw [norm_smul, norm_eq_of_mem_sphere ω, mul_one, Real.norm_eq_abs]
    calc ‖𝓕 H (ξ • (ω : E))‖
        ≤ C * Real.exp (-θ₁ ‖ξ • (ω : E)‖ * ‖ξ • (ω : E)‖) := hdec _
      _ ≤ C' * Real.exp (-θ₁ |ξ| * |ξ|) := by
          rw [hnorm_ξω]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  let δ : ℝ := min (r₀ / (8 * (k : ℝ))) (1 / (4 * |u|))
  have hu_abs : 0 < |u| := abs_pos.mpr hu
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hm_δ : ((2 * k - 1 : ℕ) : ℝ) * δ < r₀ / 2 := by
    have h1 : δ ≤ r₀ / (8 * (k : ℝ)) := min_le_left _ _
    have h2 : ((2 * k - 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; linarith
    calc ((2 * k - 1 : ℕ) : ℝ) * δ ≤ (2 * (k : ℝ)) * (r₀ / (8 * (k : ℝ))) :=
          mul_le_mul h2 h1 hδ_pos.le (by positivity)
      _ = r₀ / 4 := by
          have hk0 : (k : ℝ) ≠ 0 := by positivity
          field_simp [hk0]; ring
      _ < r₀ / 2 := by linarith
  let h : ℝ → ℂ := fwdDiff δ (2 * k - 1) g
  have hh_int : Integrable h volume := integrable_fwdDiff δ (2 * k - 1) hg_int
  have hh_van : ∀ s ∈ Set.Ioo (-(r₀ / 2)) (r₀ / 2), h s = 0 := fun s hs ↦ by
    let P : ℝ → ℂ := fun t ↦ ∑ j ∈ Finset.range k, a j * (t : ℂ) ^ (2 * j)
    have heq : h s = fwdDiff δ (2 * k - 1) P s :=
      fwdDiff_congr_on hδ_pos.le fun t ht1 ht2 ↦ ha_poly t
        ⟨by linarith [hs.1], by linarith [hs.2, hm_δ]⟩
    have hP0 : fwdDiff δ (2 * k - 1) P = 0 := by
      dsimp only [P]
      rw [fwdDiff_finset_sum]
      ext t; simp only [Pi.zero_apply]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hlt : 2 * j < 2 * k - 1 := by
        have := Finset.mem_range.mp hj; omega
      rw [fwdDiff_const_mul, fwdDiff_pow_eq_zero_of_lt δ (2 * k - 1) (2 * j) hlt]; simp
    rw [heq, hP0, Pi.zero_apply]
  have hh_dec : ∃ C₂ : ℝ, ∀ ξ : ℝ, ‖𝓕 h ξ‖ ≤ C₂ * Real.exp (-θ₁ |ξ| * |ξ|) := by
    refine ⟨(2 : ℝ) ^ (2 * k - 1) * C', fun ξ ↦ ?_⟩
    rw [fourier_fwdDiff δ (2 * k - 1) hg_int ξ, norm_mul, norm_pow]
    have hfac : ‖Complex.exp (2 * π * I * (δ : ℂ) * (ξ : ℂ)) - 1‖ ≤ 2 := calc
      ‖Complex.exp (2 * π * I * (δ : ℂ) * (ξ : ℂ)) - 1‖
          ≤ ‖Complex.exp (2 * π * I * (δ : ℂ) * (ξ : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by
          have h1 : ‖Complex.exp (2 * π * I * (δ : ℂ) * (ξ : ℂ))‖ = 1 := by
            simpa [Complex.ofReal_mul, mul_assoc] using norm_exp_two_pi_I_mul_real (δ * ξ)
          rw [h1, norm_one]; norm_num
    calc ‖Complex.exp (2 * π * I * (δ : ℂ) * (ξ : ℂ)) - 1‖ ^ (2 * k - 1) * ‖𝓕 g ξ‖
        ≤ (2 : ℝ) ^ (2 * k - 1) * (C' * Real.exp (-θ₁ |ξ| * |ξ|)) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hfac _) (hg_dec ξ)
            (norm_nonneg _) (by positivity)
      _ = (2 : ℝ) ^ (2 * k - 1) * C' * Real.exp (-θ₁ |ξ| * |ξ|) := by ring
  have hh_ae : h =ᵐ[volume] 0 :=
    ingham_levinson_oneDim hθ₁ (half_pos hr₀) hh_int (.of_forall hh_van) hh_dec
  have hFh_u : 𝓕 h u = 0 := by
    rw [Real.fourier_eq']
    exact integral_eq_zero_of_ae (hh_ae.mono fun s hs ↦ by simp [hs])
  rw [fourier_fwdDiff δ (2 * k - 1) hg_int u, hg_fourier u] at hFh_u
  have hexp_ne : Complex.exp (2 * π * I * (δ : ℂ) * (u : ℂ)) - 1 ≠ 0 := by
    intro heq
    have him := congrArg Complex.im (sub_eq_zero.mp heq)
    rw [show 2 * (π : ℂ) * I * (δ : ℂ) * (u : ℂ) = ((2 * π * δ * u : ℝ) : ℂ) * I by
      push_cast; ring, Complex.exp_ofReal_mul_I_im, Complex.one_im] at him
    have hδu : |2 * π * δ * u| ≤ π / 2 := by
      have h1 : δ ≤ 1 / (4 * |u|) := min_le_right _ _
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos,
        abs_of_pos hδ_pos]
      calc 2 * π * δ * |u| ≤ 2 * π * (1 / (4 * |u|)) * |u| := by gcongr
        _ = π / 2 := by field_simp [hu_abs.ne']; ring
    have hpos : 0 < |2 * π * δ * u| :=
      abs_pos.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
        hδ_pos.ne') hu)
    have hsin_pos : 0 < Real.sin |2 * π * δ * u| :=
      Real.sin_pos_of_pos_of_lt_pi hpos (hδu.trans_lt (by linarith [Real.pi_pos]))
    have hsin_zero : Real.sin |2 * π * δ * u| = 0 := by
      rcases le_or_gt 0 (2 * π * δ * u) with hnn | hneg
      · rw [abs_of_nonneg hnn, him]
      · rw [abs_of_neg hneg, Real.sin_neg, him, neg_zero]
    linarith [hsin_pos, hsin_zero]
  exact (mul_eq_zero.mp hFh_u).resolve_left (pow_ne_zero _ hexp_ne)

private lemma eq_zero_of_forall_sphere_fourier_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] (ψ : C(Metric.sphere (0 : E) 1, ℂ))
    (horth : ∀ w : E, ∫ (ω : Metric.sphere (0 : E) 1),
      Complex.exp (2 * π * I * (⟪w, (ω : E)⟫_ℝ : ℂ)) * ψ ω
      ∂TauCeti.Probability.uniformSphereMeasure E = 0) :
    ∀ ω : Metric.sphere (0 : E) 1, ψ ω = 0 := by
  let X := Metric.sphere (0 : E) 1
  let σ := TauCeti.Probability.uniformSphereMeasure E
  let charMap : E → C(X, ℂ) := fun w ↦
    ⟨fun ω ↦ Complex.exp (2 * π * I * (⟪w, (ω : E)⟫_ℝ : ℂ)), by fun_prop⟩
  have hchar_zero : charMap 0 = 1 := by ext ω; simp [charMap]
  have hchar_mul : ∀ w₁ w₂ : E, charMap w₁ * charMap w₂ = charMap (w₁ + w₂) := fun w₁ w₂ ↦ by
    ext ω; simp only [ContinuousMap.mul_apply, charMap, ContinuousMap.coe_mk, ← Complex.exp_add,
      inner_add_left, Complex.ofReal_add]
    congr 1; ring
  have hchar_star : ∀ w : E, star (charMap w) = charMap (-w) := fun w ↦ by
    ext ω
    change starRingEnd ℂ (Complex.exp (2 * π * I * (⟪w, (ω : E)⟫_ℝ : ℂ))) = _
    rw [← Complex.exp_conj]
    simp only [charMap, ContinuousMap.coe_mk, map_mul, conj_ofNat, conj_ofReal, conj_I,
      inner_neg_left, Complex.ofReal_neg]
    congr 1; ring
  let S : Submodule ℂ C(X, ℂ) := Submodule.span ℂ (Set.range charMap)
  have hS_mul_char : ∀ g ∈ S, ∀ w : E, g * charMap w ∈ S := fun g hg ↦ by
    refine Submodule.span_induction (p := fun g _ ↦ ∀ w : E, g * charMap w ∈ S)
      (fun f hf w ↦ ?_) (fun w ↦ by simp) (fun f₁ f₂ _ _ ih₁ ih₂ w ↦ ?_)
      (fun c f _ ih w ↦ ?_) hg
    · obtain ⟨v, rfl⟩ := hf
      rw [hchar_mul]; exact Submodule.subset_span ⟨v + w, rfl⟩
    · rw [add_mul]; exact S.add_mem (ih₁ w) (ih₂ w)
    · rw [smul_mul_assoc]; exact S.smul_mem c (ih w)
  let A : StarSubalgebra ℂ C(X, ℂ) := StarAlgebra.adjoin ℂ (Set.range charMap)
  have hA_sub_S : ∀ g ∈ A, g ∈ S := fun g hg ↦ by
    refine StarAlgebra.adjoin_induction (p := fun g _ ↦ g ∈ S)
      (fun f hf ↦ Submodule.subset_span hf)
      (fun c ↦ ?_)
      (fun f₁ f₂ _ _ ih₁ ih₂ ↦ S.add_mem ih₁ ih₂)
      (fun f₁ f₂ _ _ ih₁ ih₂ ↦ ?_)
      (fun f _ ih ↦ ?_) hg
    · rw [Algebra.algebraMap_eq_smul_one, ← hchar_zero]
      exact S.smul_mem c (Submodule.subset_span ⟨0, rfl⟩)
    · refine Submodule.span_induction (p := fun h _ ↦ f₁ * h ∈ S)
        (fun h hh ↦ by obtain ⟨w, rfl⟩ := hh; exact hS_mul_char f₁ ih₁ w)
        (by simp)
        (fun h₁ h₂ _ _ jh₁ jh₂ ↦ by rw [mul_add]; exact S.add_mem jh₁ jh₂)
        (fun c h _ jh ↦ by rw [mul_smul_comm]; exact S.smul_mem c jh) ih₂
    · refine Submodule.span_induction (p := fun h _ ↦ star h ∈ S)
        (fun h hh ↦ by
          obtain ⟨w, rfl⟩ := hh; rw [hchar_star]; exact Submodule.subset_span ⟨-w, rfl⟩)
        (by simp)
        (fun h₁ h₂ _ _ jh₁ jh₂ ↦ by rw [star_add]; exact S.add_mem jh₁ jh₂)
        (fun c h _ jh ↦ by rw [star_smul]; exact S.smul_mem (star c) jh) ih
  have hsep : A.SeparatesPoints := fun ω₁ ω₂ hne ↦ by
    have hv_ne : (ω₁ : E) - (ω₂ : E) ≠ 0 :=
      sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hne)
    have hv_pos : 0 < ‖(ω₁ : E) - (ω₂ : E)‖ := norm_pos_iff.mpr hv_ne
    let w : E := (1 / (2 * ‖(ω₁ : E) - (ω₂ : E)‖ ^ 2)) • ((ω₁ : E) - (ω₂ : E))
    refine ⟨charMap w, ⟨charMap w, StarAlgebra.subset_adjoin ℂ _ ⟨w, rfl⟩, rfl⟩, ?_⟩
    intro heq
    have hdiff : ⟪w, (ω₁ : E)⟫_ℝ - ⟪w, (ω₂ : E)⟫_ℝ = 1 / 2 := by
      rw [← inner_sub_right]
      simp only [w, inner_smul_left, real_inner_self_eq_norm_sq, conj_trivial]
      field_simp [hv_pos.ne']
    have hquot : Complex.exp (2 * π * I * (⟪w, (ω₁ : E)⟫_ℝ : ℂ)) /
        Complex.exp (2 * π * I * (⟪w, (ω₂ : E)⟫_ℝ : ℂ)) = -1 := by
      rw [← Complex.exp_sub, show 2 * (π : ℂ) * I * (⟪w, (ω₁ : E)⟫_ℝ : ℂ) -
        2 * (π : ℂ) * I * (⟪w, (ω₂ : E)⟫_ℝ : ℂ) =
        2 * (π : ℂ) * I * ((⟪w, (ω₁ : E)⟫_ℝ - ⟪w, (ω₂ : E)⟫_ℝ : ℝ) : ℂ) by push_cast; ring,
        hdiff]
      rw [show 2 * (π : ℂ) * I * ((1 / 2 : ℝ) : ℂ) = (π : ℂ) * I by push_cast; ring,
        Complex.exp_pi_mul_I]
    change charMap w ω₁ = charMap w ω₂ at heq
    simp only [charMap, ContinuousMap.coe_mk] at heq
    rw [heq, div_self (Complex.exp_ne_zero _)] at hquot
    norm_num at hquot
  have hdense : A.topologicalClosure = ⊤ :=
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  let L : C(X, ℂ) → ℂ := fun g ↦ ∫ (ω : X), g ω * ψ ω ∂σ
  have hL_cont : Continuous L := by
    refine continuous_iff_continuousAt.mpr fun g₀ ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
    refine ⟨ε / (‖ψ‖ + 1), div_pos hε (by positivity), fun g hg ↦ ?_⟩
    rw [dist_eq_norm] at hg ⊢
    have hsub : L g - L g₀ = ∫ (ω : X), (g ω - g₀ ω) * ψ ω ∂σ := by
      dsimp only [L]
      rw [← integral_sub (f := fun ω ↦ g ω * ψ ω) (g := fun ω ↦ g₀ ω * ψ ω)
        ((g.continuous.mul ψ.continuous).integrable_of_hasCompactSupport (.of_compactSpace _))
        ((g₀.continuous.mul ψ.continuous).integrable_of_hasCompactSupport (.of_compactSpace _))]
      exact integral_congr_ae (.of_forall fun ω ↦ by dsimp only; ring)
    rw [hsub]
    have hbd : ‖∫ (ω : X), (g ω - g₀ ω) * ψ ω ∂σ‖ ≤ ‖g - g₀‖ * ‖ψ‖ := by
      refine (norm_integral_le_of_norm_le_const (.of_forall fun ω ↦ ?_)).trans_eq
        (by rw [probReal_univ, mul_one])
      rw [norm_mul]
      exact mul_le_mul (ContinuousMap.norm_coe_le_norm (g - g₀) ω)
        (ContinuousMap.norm_coe_le_norm ψ ω) (norm_nonneg _) (norm_nonneg _)
    calc ‖∫ (ω : X), (g ω - g₀ ω) * ψ ω ∂σ‖
        ≤ ‖g - g₀‖ * ‖ψ‖ := hbd
      _ ≤ ‖g - g₀‖ * (‖ψ‖ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
      _ < (ε / (‖ψ‖ + 1)) * (‖ψ‖ + 1) :=
          mul_lt_mul_of_pos_right hg (by positivity)
      _ = ε := div_mul_cancel₀ ε (by positivity)
  have hL_S : ∀ g ∈ S, L g = 0 := fun g hg ↦ by
    refine Submodule.span_induction (p := fun g _ ↦ L g = 0)
      (fun f hf ↦ by obtain ⟨w, rfl⟩ := hf; exact horth w)
      (integral_eq_zero_of_ae (.of_forall fun _ ↦ by simp))
      (fun f₁ f₂ _ _ ih₁ ih₂ ↦ by
        dsimp only [L] at ih₁ ih₂ ⊢
        have hrew : (fun ω : X ↦ (f₁ + f₂) ω * ψ ω) =
            fun ω ↦ f₁ ω * ψ ω + f₂ ω * ψ ω := by ext ω; simp [add_mul]
        rw [hrew, integral_add (f := fun ω ↦ f₁ ω * ψ ω) (g := fun ω ↦ f₂ ω * ψ ω)
          ((f₁.continuous.mul ψ.continuous).integrable_of_hasCompactSupport (.of_compactSpace _))
          ((f₂.continuous.mul ψ.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)),
          ih₁, ih₂, add_zero])
      (fun c f _ ih ↦ by
        dsimp only [L] at ih ⊢
        have hrew : (fun ω : X ↦ (c • f) ω * ψ ω) = fun ω ↦ c * (f ω * ψ ω) := by
          ext ω; simp [mul_assoc]
        rw [hrew, integral_const_mul, ih, mul_zero]) hg
  have hL_clos : ∀ g ∈ A.topologicalClosure, L g = 0 := fun g hg ↦ by
    have hsub_ker : (A : Set C(X, ℂ)) ⊆ {f : C(X, ℂ) | L f = 0} :=
      fun f hf ↦ hL_S f (hA_sub_S f hf)
    exact closure_minimal hsub_ker (isClosed_eq hL_cont continuous_const) hg
  have hstar_zero : L (star ψ) = 0 := hL_clos (star ψ) (by rw [hdense]; trivial)
  have hnorm_sq : ∫ (ω : X), ‖ψ ω‖ ^ 2 ∂σ = 0 := by
    have h1 : L (star ψ) = ((∫ (ω : X), ‖ψ ω‖ ^ 2 ∂σ : ℝ) : ℂ) :=
      (integral_congr_ae (.of_forall fun ω ↦ by
        change starRingEnd ℂ (ψ ω) * ψ ω = ((‖ψ ω‖ ^ 2 : ℝ) : ℂ)
        exact (Complex.conj_mul' (ψ ω)).trans (by push_cast; rfl))).trans integral_ofReal
    exact Complex.ofReal_eq_zero.mp (h1.symm.trans hstar_zero)
  have hae : (fun ω : X ↦ ‖ψ ω‖ ^ 2) =ᵐ[σ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
      ((ψ.continuous.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))).mp hnorm_sq
  intro ω₀
  by_contra hne
  have hpos : 0 < ‖ψ ω₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  let V : Set X := {ω : X | 0 < ‖ψ ω‖ ^ 2}
  have hV_open : IsOpen V := isOpen_lt continuous_const (ψ.continuous.norm.pow 2)
  have hω₀_supp : ω₀ ∈ σ.support := by
    rw [TauCeti.Probability.support_uniformSphereMeasure]; exact Set.mem_univ ω₀
  have hfreq := Measure.mem_support_iff.mp hω₀_supp
  have hσV_zero : σ V = 0 :=
    measure_mono_null (fun ω (hω : 0 < ‖ψ ω‖ ^ 2) ↦ ne_of_gt hω) (ae_iff.mp hae)
  obtain ⟨W, ⟨hW_pos, hWV⟩⟩ := hfreq.and_eventually
    (Filter.eventually_smallSets_subset.mpr (hV_open.mem_nhds hpos)) |>.exists
  exact (hW_pos.trans_le (measure_mono hWV)).ne' hσV_zero

/-- **Odd-dimensional Euclidean Ingham--Levinson uniqueness theorem (`L¹` version).**
For every `k ≥ 1`, if `H ∈ L¹(ℝ^{2k + 1}; ℂ)` vanishes almost everywhere on `Metric.ball 0 R`
(`R > 0`) and its Fourier transform satisfies `‖𝓕 H ξ‖ ≤ C * Real.exp (-θ ‖ξ‖ * ‖ξ‖)` for an
Ingham decay profile `θ`, then `H =ᵐ[volume] 0`. -/
theorem ingham_levinson_euclidean_odd {k : ℕ} (hk : 1 ≤ k)
    {θ : ℝ → ℝ} (hθ : IsInghamDecayProfile θ) {R : ℝ} (hR : 0 < R)
    {H : EuclideanSpace ℝ (Fin (2 * k + 1)) → ℂ} (hH : Integrable H volume)
    (hvan : ∀ᵐ x ∂volume, x ∈ Metric.ball 0 R → H x = 0)
    (hdec : ∃ C : ℝ, ∀ ξ : EuclideanSpace ℝ (Fin (2 * k + 1)),
      ‖𝓕 H ξ‖ ≤ C * Real.exp (-θ ‖ξ‖ * ‖ξ‖)) :
    H =ᵐ[volume] 0 := by
  let E := EuclideanSpace ℝ (Fin (2 * k + 1))
  have : Nonempty (Fin (2 * k + 1)) := Fin.pos_iff_nonempty.mp (by omega)
  have : Nontrivial E := inferInstance
  obtain ⟨C, hC⟩ := hdec
  let r₀ : ℝ := R / 2
  have hr₀ : 0 < r₀ := half_pos hR
  have hFH_cont : Continuous (𝓕 H) := hH.continuous_fourier
  have htrans : ∀ y ∈ Metric.ball (0 : E) r₀, ∀ u : ℝ, 0 < u →
      ∫ (ω : Metric.sphere (0 : E) 1),
        Complex.exp (2 * π * I * (u : ℂ) * (⟪y, (ω : E)⟫_ℝ : ℂ)) * 𝓕 H (u • (ω : E))
        ∂TauCeti.Probability.uniformSphereMeasure E = 0 := fun y hy u hu ↦ by
    let H_y : E → ℂ := fun x ↦ H (x + y)
    have hHy_int : Integrable H_y volume := hH.comp_add_right y
    have hHy_van : ∀ᵐ x : E ∂volume, x ∈ Metric.ball 0 r₀ → H_y x = 0 := by
      filter_upwards [(measurePreserving_add_right volume y).quasiMeasurePreserving.ae
        hvan] with x hx hmem
      refine hx ?_
      rw [Metric.mem_ball, dist_zero_right] at hy hmem ⊢
      calc ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le _ _
        _ < r₀ + r₀ := add_lt_add hmem hy
        _ = R := add_halves R
    have hHy_fourier : ∀ ξ : E,
        𝓕 H_y ξ = Complex.exp (2 * π * I * (⟪y, ξ⟫_ℝ : ℂ)) * 𝓕 H ξ := fun ξ ↦ by
      rw [Real.fourier_eq', Real.fourier_eq']
      have htr := integral_add_right_eq_self (μ := volume)
        (fun t : E ↦ Complex.exp (-2 * π * I * (⟪t - y, ξ⟫_ℝ : ℂ)) * H t) y
      calc (∫ x : E, Complex.exp (↑(-2 * π * ⟪x, ξ⟫_ℝ) * I) • H (x + y))
          = ∫ t : E, Complex.exp (-2 * π * I * (⟪t - y, ξ⟫_ℝ : ℂ)) * H t := by
            rw [← htr]
            refine integral_congr_ae (.of_forall fun x ↦ ?_)
            dsimp only; rw [smul_eq_mul, add_sub_cancel_right]
            congr 2; push_cast; ring
        _ = ∫ t : E, Complex.exp (2 * π * I * (⟪y, ξ⟫_ℝ : ℂ)) *
              (Complex.exp (↑(-2 * π * ⟪t, ξ⟫_ℝ) * I) • H t) := by
            refine integral_congr_ae (.of_forall fun t ↦ ?_)
            simp only [smul_eq_mul, inner_sub_left, Complex.ofReal_sub]
            rw [← mul_assoc, ← Complex.exp_add]
            congr 2; push_cast; ring
        _ = _ := integral_const_mul _ _
    have hHy_dec : ∀ ξ : E, ‖𝓕 H_y ξ‖ ≤ C * Real.exp (-θ ‖ξ‖ * ‖ξ‖) := fun ξ ↦ by
      rw [hHy_fourier ξ, norm_mul, norm_exp_two_pi_I_mul_real, one_mul]
      exact hC ξ
    have h0 := sphere_avg_fourier_eq_zero hk hθ hr₀ hHy_int hHy_van hHy_dec u hu.ne'
    refine Eq.trans ?_ h0
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only; rw [hHy_fourier (u • (ω : E)), inner_smul_right, Complex.ofReal_mul]
    congr 2; ring
  have hray : ∀ u : ℝ, 0 < u → ∀ z : E,
      ∫ (ω : Metric.sphere (0 : E) 1),
        Complex.exp (2 * π * I * (u : ℂ) * (⟪z, (ω : E)⟫_ℝ : ℂ)) * 𝓕 H (u • (ω : E))
        ∂TauCeti.Probability.uniformSphereMeasure E = 0 := fun u hu z ↦ by
    let X := Metric.sphere (0 : E) 1
    let σ := TauCeti.Probability.uniformSphereMeasure E
    let ψ : C(X, ℂ) := ⟨fun ω ↦ 𝓕 H (u • (ω : E)), by fun_prop⟩
    let K : ℂ → X → ℂ := fun w ω ↦
      Complex.exp (2 * π * I * (u : ℂ) * w * (⟪z, (ω : E)⟫_ℝ : ℂ)) * ψ ω
    let K' : ℂ → X → ℂ := fun w ω ↦
      (2 * π * I * (u : ℂ) * (⟪z, (ω : E)⟫_ℝ : ℂ)) * K w ω
    let fz : ℂ → ℂ := fun w ↦ ∫ (ω : X), K w ω ∂σ
    have hfz_diff : Differentiable ℂ fz := fun w₀ ↦ by
      let B : ℝ := 2 * π * u * ‖z‖ * Real.exp (2 * π * u * (‖w₀‖ + 1) * ‖z‖) * ‖ψ‖
      have hmeas_w : ∀ᶠ w in 𝓝 w₀, AEStronglyMeasurable (K w) σ :=
        Eventually.of_forall fun w ↦ (by fun_prop : Continuous (K w)).aestronglyMeasurable
      have hint_w₀ : Integrable (K w₀) σ :=
        (by fun_prop : Continuous (K w₀)).integrable_of_hasCompactSupport (.of_compactSpace _)
      have hmeas_K' : AEStronglyMeasurable (K' w₀) σ :=
        (by fun_prop : Continuous (K' w₀)).aestronglyMeasurable
      have hbd : ∀ᵐ ω : X ∂σ, ∀ w ∈ Metric.ball w₀ 1, ‖K' w ω‖ ≤ B := .of_forall fun ω w hw ↦ by
        rw [Metric.mem_ball, dist_eq_norm] at hw
        have hw_le : ‖w‖ ≤ ‖w₀‖ + 1 := by linarith [norm_sub_norm_le w w₀]
        have hin_le : |⟪z, (ω : E)⟫_ℝ| ≤ ‖z‖ := by
          simpa [norm_eq_of_mem_sphere ω] using abs_real_inner_le_norm z (ω : E)
        dsimp only [K', K]
        rw [norm_mul, norm_mul (Complex.exp _) (ψ ω), Complex.norm_exp]
        have hfac : ‖2 * (π : ℂ) * I * (u : ℂ) * (⟪z, (ω : E)⟫_ℝ : ℂ)‖ ≤ 2 * π * u * ‖z‖ := by
          rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
            Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real,
            Real.norm_of_nonneg hu.le, Complex.norm_real, Real.norm_eq_abs]
          gcongr
        have hre_le : (2 * (π : ℂ) * I * (u : ℂ) * w * (⟪z, (ω : E)⟫_ℝ : ℂ)).re ≤
            2 * π * u * (‖w₀‖ + 1) * ‖z‖ := by
          calc (2 * (π : ℂ) * I * (u : ℂ) * w * (⟪z, (ω : E)⟫_ℝ : ℂ)).re
              ≤ ‖2 * (π : ℂ) * I * (u : ℂ) * w * (⟪z, (ω : E)⟫_ℝ : ℂ)‖ := Complex.re_le_norm _
            _ = 2 * π * u * ‖w‖ * |⟪z, (ω : E)⟫_ℝ| := by
                rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
                  Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
                  Complex.norm_real, Real.norm_of_nonneg hu.le, Complex.norm_real,
                  Real.norm_eq_abs]
            _ ≤ 2 * π * u * (‖w₀‖ + 1) * ‖z‖ := by gcongr
        calc ‖2 * (π : ℂ) * I * (u : ℂ) * (⟪z, (ω : E)⟫_ℝ : ℂ)‖ *
              (Real.exp (2 * (π : ℂ) * I * (u : ℂ) * w * (⟪z, (ω : E)⟫_ℝ : ℂ)).re * ‖ψ ω‖)
            ≤ (2 * π * u * ‖z‖) *
                (Real.exp (2 * π * u * (‖w₀‖ + 1) * ‖z‖) * ‖ψ‖) :=
              mul_le_mul hfac (mul_le_mul (Real.exp_le_exp.mpr hre_le)
                (ContinuousMap.norm_coe_le_norm ψ ω) (norm_nonneg _) (Real.exp_pos _).le)
                (by positivity) (by positivity)
          _ = B := by dsimp only [B]; ring
      have hderiv : ∀ᵐ ω : X ∂σ, ∀ w ∈ Metric.ball w₀ 1,
          HasDerivAt (fun ζ : ℂ ↦ K ζ ω) (K' w ω) w := .of_forall fun ω w _ ↦ by
        have hd1 : HasDerivAt (fun ζ : ℂ ↦
            2 * (π : ℂ) * I * (u : ℂ) * ζ * (⟪z, (ω : E)⟫_ℝ : ℂ))
            (2 * (π : ℂ) * I * (u : ℂ) * (⟪z, (ω : E)⟫_ℝ : ℂ)) w := by
          simpa [mul_one] using (((hasDerivAt_id w).const_mul
            (2 * (π : ℂ) * I * (u : ℂ))).mul_const (⟪z, (ω : E)⟫_ℝ : ℂ))
        exact (hd1.cexp.mul_const (ψ ω)).congr_deriv (by dsimp only [K', K]; ring)
      exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (Metric.ball_mem_nhds w₀ one_pos) hmeas_w hint_w₀ hmeas_K' hbd
        (integrable_const B) hderiv).2.differentiableAt
    have hfz_anal : AnalyticOnNhd ℂ fz Set.univ :=
      (Complex.analyticOnNhd_iff_differentiableOn isOpen_univ).mpr hfz_diff.differentiableOn
    have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), fz w = 0 := by
      rw [Filter.frequently_iff]
      intro V hV
      rw [mem_nhdsWithin] at hV
      obtain ⟨U', hU'_open, h0U', hU'sub⟩ := hV
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU'_open 0 h0U'
      let t₀ : ℝ := min (ε / 2) (r₀ / (2 * (‖z‖ + 1)))
      have ht₀_pos : 0 < t₀ := lt_min (half_pos hε) (by positivity)
      have ht₀_mem : (t₀ : ℂ) ∈ V := hU'sub ⟨hball (by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ht₀_pos.le]
        exact (min_le_left _ _).trans_lt (half_lt_self hε)),
        Set.mem_compl_singleton_iff.mpr (Complex.ofReal_ne_zero.mpr ht₀_pos.ne')⟩
      have htz_ball : t₀ • z ∈ Metric.ball (0 : E) r₀ := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht₀_pos.le]
        have hle : t₀ ≤ r₀ / (2 * (‖z‖ + 1)) := min_le_right _ _
        calc t₀ * ‖z‖ ≤ (r₀ / (2 * (‖z‖ + 1))) * (‖z‖ + 1) :=
              mul_le_mul hle (by linarith) (norm_nonneg _) (by positivity)
          _ = r₀ / 2 := by field_simp [show ‖z‖ + 1 ≠ 0 by positivity]
          _ < r₀ := half_lt_self hr₀
      refine ⟨(t₀ : ℂ), ht₀_mem, ?_⟩
      refine Eq.trans ?_ (htrans (t₀ • z) htz_ball u hu)
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      simp only [K, ψ, ContinuousMap.coe_mk, inner_smul_left, conj_trivial, Complex.ofReal_mul]
      congr 2; ring
    have hzero_all := hfz_anal.eqOn_zero_of_preconnected_of_frequently_eq_zero
      isPreconnected_univ (Set.mem_univ 0) hfreq (Set.mem_univ 1)
    simpa [fz, K, ψ] using hzero_all
  have hFH_zero_ne : ∀ ξ : E, ξ ≠ 0 → 𝓕 H ξ = 0 := fun ξ hξ ↦ by
    let u : ℝ := ‖ξ‖
    have hu : 0 < u := norm_pos_iff.mpr hξ
    let ω₀ : Metric.sphere (0 : E) 1 := ⟨u⁻¹ • ξ, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu.le),
        inv_mul_cancel₀ hu.ne']⟩
    let ψ : C(Metric.sphere (0 : E) 1, ℂ) := ⟨fun ω ↦ 𝓕 H (u • (ω : E)), by fun_prop⟩
    have horth : ∀ w : E, ∫ (ω : Metric.sphere (0 : E) 1),
        Complex.exp (2 * π * I * (⟪w, (ω : E)⟫_ℝ : ℂ)) * ψ ω
        ∂TauCeti.Probability.uniformSphereMeasure E = 0 := fun w ↦ by
      have h1 := hray u hu (u⁻¹ • w)
      refine Eq.trans ?_ h1
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      simp only [ψ, ContinuousMap.coe_mk, inner_smul_left, conj_trivial, Complex.ofReal_mul,
        Complex.ofReal_inv]
      congr 2
      have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
      field_simp [huC]
    have hψ0 := eq_zero_of_forall_sphere_fourier_eq_zero ψ horth ω₀
    simpa [ψ, ω₀, smul_smul, mul_inv_cancel₀ hu.ne', one_smul] using hψ0
  have hFH_zero : 𝓕 H = 0 := by
    ext ξ
    by_cases hξ : ξ = 0
    · subst hξ
      let e₀ : E := EuclideanSpace.single ⟨0, by omega⟩ 1
      have he₀ : e₀ ≠ 0 := by
        intro h0
        have := congrArg (fun v : E ↦ v ⟨0, by omega⟩) h0
        simp [e₀] at this
      have hlim1 : Tendsto (fun m : ℕ ↦ 𝓕 H (((m : ℝ) + 1)⁻¹ • e₀)) atTop (𝓝 (𝓕 H 0)) := by
        have hseq : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹ • e₀) atTop (𝓝 0) := by
          simpa [zero_smul] using (tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add
              (tendsto_const_nhds (x := (1 : ℝ))))).smul_const e₀
        exact (hFH_cont.tendsto 0).comp hseq
      have hlim2 : Tendsto (fun m : ℕ ↦ 𝓕 H (((m : ℝ) + 1)⁻¹ • e₀)) atTop (𝓝 0) :=
        tendsto_const_nhds.congr' (.of_forall fun m ↦
          (hFH_zero_ne _ (smul_ne_zero (inv_ne_zero (by positivity)) he₀)).symm)
      exact tendsto_nhds_unique hlim1 hlim2
    · exact hFH_zero_ne ξ hξ
  exact hH.ae_eq_zero_of_fourier_ae_eq_zero (by rw [hFH_zero])

/-- **Odd-dimensional Euclidean Ingham--Levinson uniqueness theorem (continuous version).**
For every `k ≥ 1`, if `H ∈ L¹(ℝ^{2k + 1}; ℂ)` is continuous, vanishes on `Metric.ball 0 R`
(`R > 0`), and its Fourier transform satisfies `‖𝓕 H ξ‖ ≤ C * Real.exp (-θ ‖ξ‖ * ‖ξ‖)` for an
Ingham decay profile `θ`, then `H x = 0` for every `x`. -/
theorem ingham_levinson_euclidean_odd_continuous {k : ℕ} (hk : 1 ≤ k)
    {θ : ℝ → ℝ} (hθ : IsInghamDecayProfile θ) {R : ℝ} (hR : 0 < R)
    {H : EuclideanSpace ℝ (Fin (2 * k + 1)) → ℂ} (hH : Integrable H volume) (hc : Continuous H)
    (hvan : ∀ x ∈ Metric.ball 0 R, H x = 0)
    (hdec : ∃ C : ℝ, ∀ ξ : EuclideanSpace ℝ (Fin (2 * k + 1)),
      ‖𝓕 H ξ‖ ≤ C * Real.exp (-θ ‖ξ‖ * ‖ξ‖)) :
    ∀ x : EuclideanSpace ℝ (Fin (2 * k + 1)), H x = 0 :=
  congrFun ((Continuous.ae_eq_iff_eq volume hc continuous_zero).mp
    (ingham_levinson_euclidean_odd hk hθ hR hH (.of_forall hvan) hdec))

end OddEuclidean

end MeasureTheory
