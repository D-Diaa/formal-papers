/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BanachLocalTheory.Kahane
public import PaperLib.Analysis.Fourier.TrigonometricApproximation

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Nonlinear $m$-Term Trigonometric Approximation Bounds

This module establishes the two-sided DeVore--Temlyakov nonlinear $m$-term trigonometric
approximation bounds on $\ell^q$-coefficient unit balls $B_q^n \subset \mathcal{T}_n(\mathbb{T}^d)$
together with a concrete non-vacuity witness:

1. **DeVore--Temlyakov $L^p$ lower bound** (`MeasureTheory.bestNTermTrigBall_lower_Lp`): for
   $1 \le p \le \infty$, $0 < q \le \infty$, $m \ge 1$, and $2m \le (2n + 1)^d$, there exists
   an absolute constant $c > 0$ (proved with $c = \frac{1}{256}$) such that
   $\sup_{T \in B_q^n} E_m(T)_{L^p(\mathbb{T}^d)} \ge c \, m^{-1/2} (2n + 1)^{d(1/2 - 1/q)}$,
   via Rademacher fourth-moment bounds and $L^1$--$L^2$--$L^4$ log-convexity interpolation.
2. **DeVore--Temlyakov $L^\infty$ upper bound** (`MeasureTheory.bestNTermTrigBall_upper_Linfty`,
   `MeasureTheory.bestNTermTrigError_top_le_of_mem_trigPolyLpBall`): for $1 \le q \le 2$ and
   $m \ge 1$, $\sup_{T \in B_q^n} E_m(T)_{L^\infty(\mathbb{T}^d)} \le 2 \cdot 3^{d+1}
   \sqrt{1 + d \log(2n + 1)} \, m^{-1/2} (2n + 1)^{d(1 - 1/q)}$, proved via Maurey's empirical
   sampling method, Rademacher symmetrization, Khintchine--Kahane, and Nikol'skii's inequality.
3. **Non-vacuity witness** (`MeasureTheory.exists_trigPoly_bestNTerm_witness`): for
   $d = 1, n = 1, m = 1, p = 2, q = 2$, exhibits $T \in B_2^1$ with
   $E_1(T)_{L^2(\mathbb{T}^1)} = 2^{-1/2} > 0$.

## Main declarations

* `MeasureTheory.bestNTermTrigBall_lower_Lp`
* `MeasureTheory.bestNTermTrigError_top_le_of_mem_trigPolyLpBall`
* `MeasureTheory.bestNTermTrigBall_upper_Linfty`
* `MeasureTheory.exists_trigPoly_bestNTerm_witness`
-/

public section

noncomputable section

open MeasureTheory Filter Topology Set Module Finset
open scoped ENNReal NNReal BigOperators ComplexConjugate

namespace MeasureTheory

/-! ### Shared Trigonometric Polynomial Helpers -/

section SharedHelpers

private theorem trigPolySpace_mono {d n m : ℕ} (hnm : n ≤ m)
    {T : EuclideanSpace ℝ (Fin d) → ℂ} (hT : T ∈ trigPolySpace d n) : T ∈ trigPolySpace d m := by
  refine ⟨stdFourierCoeff T, ?_⟩
  conv_lhs => rw [trigPolySpace_eq_fourier_sum hT]
  refine Finset.sum_subset (fun k hk ↦ ?_) (fun k _ hk ↦ ?_)
  · rw [mem_trigPolyCube_iff]; intro i
    exact (mem_trigPolyCube_iff.mp hk i).trans (by exact_mod_cast hnm)
  · rw [stdFourierCoeff_eq_zero_of_notMem_cube hT hk, zero_smul]

private theorem trigPolySpace_sub {d n : ℕ} {T₁ T₂ : EuclideanSpace ℝ (Fin d) → ℂ}
    (h₁ : T₁ ∈ trigPolySpace d n) (h₂ : T₂ ∈ trigPolySpace d n) :
    T₁ - T₂ ∈ trigPolySpace d n := by
  refine ⟨fun k ↦ stdFourierCoeff T₁ k - stdFourierCoeff T₂ k, ?_⟩
  ext x
  conv_lhs =>
    rw [Pi.sub_apply, trigPolySpace_eq_fourier_sum h₁, trigPolySpace_eq_fourier_sum h₂]
  simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_smul, Finset.sum_sub_distrib]

private theorem sparseTrigSum_mem_trigPolySpace_of_subset {d n : ℕ} {γ : Finset (Fin d → ℤ)}
    (hγ : γ ⊆ trigPolyCube d n) (c : ↥γ → ℂ) :
    (fun x ↦ ∑ k : ↥γ, c k * stdTrigMonomial k.1 x) ∈ trigPolySpace d n := by
  classical
  refine ⟨fun k ↦ if h : k ∈ γ then c ⟨k, h⟩ else 0, ?_⟩; ext x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.sum_subset hγ fun k _ hk ↦ by simp [hk]]
  rw [← Finset.sum_attach γ (fun k ↦ (if h : k ∈ γ then c ⟨k, h⟩ else 0) * stdTrigMonomial k x)]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [k.2]

private theorem exists_sparseTrigSum_mem_trigPolySpace {d : ℕ}
    (γ : Finset (Fin d → ℤ)) (c : ↥γ → ℂ) :
    ∃ N, (fun x ↦ ∑ k : ↥γ, c k * stdTrigMonomial k.1 x) ∈ trigPolySpace d N := by
  let N := γ.sup fun k ↦ Finset.univ.sup fun i : Fin d ↦ (k i).natAbs
  refine ⟨N, sparseTrigSum_mem_trigPolySpace_of_subset (fun k hk ↦ ?_) c⟩
  rw [mem_trigPolyCube_iff]; intro i
  have hle : (k i).natAbs ≤ N :=
    (Finset.le_sup (f := fun i : Fin d ↦ (k i).natAbs) (Finset.mem_univ i)).trans
      (Finset.le_sup (f := fun k ↦ Finset.univ.sup fun i : Fin d ↦ (k i).natAbs) hk)
  rw [Int.abs_eq_natAbs]; exact_mod_cast hle

private theorem stdFourierCoeff_sparseTrigSum {d : ℕ} (γ : Finset (Fin d → ℤ))
    (c : ↥γ → ℂ) (j : Fin d → ℤ) : stdFourierCoeff
    (fun x ↦ ∑ k : ↥γ, c k * stdTrigMonomial k.1 x) j = if h : j ∈ γ then c ⟨j, h⟩ else 0 := by
  classical
  have heq : (fun x ↦ ∑ k : ↥γ, c k * stdTrigMonomial k.1 x) =
      ∑ k ∈ γ, (if h : k ∈ γ then c ⟨k, h⟩ else 0) • stdTrigMonomial k := by
    ext x; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.sum_attach γ (fun k ↦ (if h : k ∈ γ then c ⟨k, h⟩ else 0) * stdTrigMonomial k x)]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [k.2]
  rw [heq, stdFourierCoeff_sum_trigMonomial]; by_cases hj : j ∈ γ <;> simp [hj]

private theorem stdFourierCoeff_sub_of_mem_trigPolySpace {d n : ℕ}
    {T₁ T₂ : EuclideanSpace ℝ (Fin d) → ℂ} (h₁ : T₁ ∈ trigPolySpace d n)
    (h₂ : T₂ ∈ trigPolySpace d n) (k : Fin d → ℤ) :
    stdFourierCoeff (fun x ↦ T₁ x - T₂ x) k = stdFourierCoeff T₁ k - stdFourierCoeff T₂ k := by
  rw [stdFourierCoeff_def, stdFourierCoeff_def, stdFourierCoeff_def]
  exact PaperLib.MeasureTheory.fourierCoeffFD_sub
    ((memLp_of_mem_trigPolySpace h₁ 1).integrable le_rfl)
    ((memLp_of_mem_trigPolySpace h₂ 1).integrable le_rfl) _

private theorem continuous_trig_sum {d : ℕ} {ι : Type*} (s : Finset ι) (a : ι → ℂ)
    (κ : ι → (Fin d → ℤ)) : Continuous (fun x ↦ ∑ i ∈ s, a i * stdTrigMonomial (κ i) x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert i s hi ih =>
    have hstep : (fun x ↦ ∑ j ∈ insert i s, a j * stdTrigMonomial (κ j) x) =
        fun x ↦ a i * stdTrigMonomial (κ i) x + ∑ j ∈ s, a j * stdTrigMonomial (κ j) x := by
      ext x; simp only [Finset.sum_insert hi]
    rw [hstep]; exact (continuous_const.mul (continuous_stdTrigMonomial (κ i))).add ih

end SharedHelpers

/-! ### DeVore--Temlyakov $L^p$ Lower Bound -/

section DeVoreTemlyakovLower

private def rademacherTrigPoly {d : ℕ} (Q : Finset (Fin d → ℤ))
    (ε : ↥Q → ℤˣ) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∑ k : ↥Q, (((ε k : ℤ) : ℝ) : ℂ) * stdTrigMonomial k.1 x

private theorem rademacher_fourth_moment_sum_le {d : ℕ} (Q : Finset (Fin d → ℤ))
    (x : EuclideanSpace ℝ (Fin d)) :
    ∑ ε : ↥Q → ℤˣ, ‖rademacherTrigPoly Q ε x‖ ^ 4 ≤
      (Fintype.card (↥Q → ℤˣ) : ℝ) * (3 * (Q.card : ℝ) ^ 2) := by
  classical
  have hexp : ∀ ε : ↥Q → ℤˣ, ‖rademacherTrigPoly Q ε x‖ ^ 4 =
      ∑ k₁ : ↥Q, ∑ k₂ : ↥Q, ∑ k₃ : ↥Q, ∑ k₄ : ↥Q,
        (((ε k₁ : ℤ) * (ε k₂ : ℤ) * (ε k₃ : ℤ) * (ε k₄ : ℤ) : ℤ) : ℝ) *
          (stdTrigMonomial k₄.1 x * starRingEnd ℂ (stdTrigMonomial k₃.1 x) *
            stdTrigMonomial k₂.1 x * starRingEnd ℂ (stdTrigMonomial k₁.1 x)).re := by
    intro ε
    have h4 : ‖rademacherTrigPoly Q ε x‖ ^ 4 =
        ((rademacherTrigPoly Q ε x * starRingEnd ℂ (rademacherTrigPoly Q ε x)) *
          (rademacherTrigPoly Q ε x * starRingEnd ℂ (rademacherTrigPoly Q ε x))).re := by
      rw [Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      ring
    rw [h4]
    unfold rademacherTrigPoly
    simp only [map_sum, map_mul, Complex.conj_ofReal, Finset.sum_mul, Finset.mul_sum,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦
      Finset.sum_congr rfl fun k₃ _ ↦ Finset.sum_congr rfl fun k₄ _ ↦ ?_
    have hprod :
        ((((ε k₄ : ℤ) : ℝ) : ℂ) * stdTrigMonomial k₄.1 x *
            ((((ε k₃ : ℤ) : ℝ) : ℂ) * starRingEnd ℂ (stdTrigMonomial k₃.1 x))) *
          ((((ε k₂ : ℤ) : ℝ) : ℂ) * stdTrigMonomial k₂.1 x *
            ((((ε k₁ : ℤ) : ℝ) : ℂ) * starRingEnd ℂ (stdTrigMonomial k₁.1 x))) =
        (((((ε k₁ : ℤ) : ℝ) : ℂ)) * (((ε k₂ : ℤ) : ℝ) : ℂ) *
            (((ε k₃ : ℤ) : ℝ) : ℂ) * (((ε k₄ : ℤ) : ℝ) : ℂ)) *
          (stdTrigMonomial k₄.1 x * starRingEnd ℂ (stdTrigMonomial k₃.1 x) *
            stdTrigMonomial k₂.1 x * starRingEnd ℂ (stdTrigMonomial k₁.1 x)) := by
      ring
    rw [hprod, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Int.cast_mul, ← Int.cast_mul, ← Int.cast_mul, Complex.re_ofReal_mul]
  simp_rw [hexp]
  have hswap_sum :
      ∑ ε : ↥Q → ℤˣ, ∑ k₁ : ↥Q, ∑ k₂ : ↥Q, ∑ k₃ : ↥Q, ∑ k₄ : ↥Q,
        (((ε k₁ : ℤ) * (ε k₂ : ℤ) * (ε k₃ : ℤ) * (ε k₄ : ℤ) : ℤ) : ℝ) *
          (stdTrigMonomial k₄.1 x * starRingEnd ℂ (stdTrigMonomial k₃.1 x) *
            stdTrigMonomial k₂.1 x * starRingEnd ℂ (stdTrigMonomial k₁.1 x)).re =
      ∑ k₁ : ↥Q, ∑ k₂ : ↥Q, ∑ k₃ : ↥Q, ∑ k₄ : ↥Q, ∑ ε : ↥Q → ℤˣ,
        (((ε k₁ : ℤ) * (ε k₂ : ℤ) * (ε k₃ : ℤ) * (ε k₄ : ℤ) : ℤ) : ℝ) *
          (stdTrigMonomial k₄.1 x * starRingEnd ℂ (stdTrigMonomial k₃.1 x) *
            stdTrigMonomial k₂.1 x * starRingEnd ℂ (stdTrigMonomial k₁.1 x)).re := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hswap_sum]
  let paired : ↥Q × ↥Q × ↥Q × ↥Q → Prop := fun p ↦
    (p.1 = p.2.1 ∧ p.2.2.1 = p.2.2.2) ∨
    (p.1 = p.2.2.1 ∧ p.2.1 = p.2.2.2) ∨
    (p.1 = p.2.2.2 ∧ p.2.1 = p.2.2.1)
  have hzero : ∀ k₁ k₂ k₃ k₄ : ↥Q, ¬paired (k₁, k₂, k₃, k₄) →
      ∑ ε : ↥Q → ℤˣ,
        (((ε k₁ : ℤ) * (ε k₂ : ℤ) * (ε k₃ : ℤ) * (ε k₄ : ℤ) : ℤ) : ℝ) *
          (stdTrigMonomial k₄.1 x * starRingEnd ℂ (stdTrigMonomial k₃.1 x) *
            stdTrigMonomial k₂.1 x * starRingEnd ℂ (stdTrigMonomial k₁.1 x)).re = 0 := by
    intro k₁ k₂ k₃ k₄ hnp
    have hflip_one : ∀ (k₀ : ↥Q), k₀ ≠ k₁ → k₀ ≠ k₂ → k₀ ≠ k₃ →
        ∀ ε : ↥Q → ℤˣ, let ε' := Function.update ε k₀ (-ε k₀)
        ((ε' k₁ : ℤ) * (ε' k₂ : ℤ) * (ε' k₃ : ℤ) * (ε' k₀ : ℤ) : ℤ) =
          -((ε k₁ : ℤ) * (ε k₂ : ℤ) * (ε k₃ : ℤ) * (ε k₀ : ℤ)) := by
      intro k₀ h01 h02 h03 ε
      simp [Function.update_of_ne h01.symm, Function.update_of_ne h02.symm,
        Function.update_of_ne h03.symm]
    have hodd : ∃ k₀ : ↥Q, ∀ ε : ↥Q → ℤˣ,
        let ε' := Function.update ε k₀ (-ε k₀)
        ((ε' k₁ : ℤ) * (ε' k₂ : ℤ) * (ε' k₃ : ℤ) * (ε' k₄ : ℤ) : ℤ) =
          -((ε k₁ : ℤ) * (ε k₂ : ℤ) * (ε k₃ : ℤ) * (ε k₄ : ℤ)) := by
      by_cases h12 : k₁ = k₂
      · have h34 : k₃ ≠ k₄ := fun h ↦ hnp (Or.inl ⟨h12, h⟩)
        by_cases h31 : k₃ = k₁
        · refine ⟨k₄, fun ε ↦ ?_⟩
          have h41 : k₄ ≠ k₁ := h31 ▸ h34.symm
          have h42 : k₄ ≠ k₂ := h12 ▸ h41
          have h43 : k₄ ≠ k₃ := h34.symm
          have hf := hflip_one k₄ h41 h42 h43 ε
          have hupd : Function.update ε k₄ (-ε k₄) k₄ = -ε k₄ := Function.update_self ..
          simp only [hupd, Units.val_neg] at hf ⊢
          linarith
        · refine ⟨k₃, fun ε ↦ ?_⟩
          have h32 : k₃ ≠ k₂ := h12 ▸ h31
          simp only [Function.update_of_ne (Ne.symm h31), Function.update_of_ne (Ne.symm h32),
            Function.update_self, Function.update_of_ne (Ne.symm h34), Units.val_neg]
          ring
      · by_cases h13 : k₁ = k₃
        · have h24 : k₂ ≠ k₄ := fun h ↦ hnp (Or.inr (Or.inl ⟨h13, h⟩))
          refine ⟨k₂, fun ε ↦ ?_⟩
          simp only [Function.update_of_ne (Ne.symm h12).symm, Function.update_self,
            Function.update_of_ne (h13 ▸ Ne.symm h12).symm, Function.update_of_ne h24.symm,
            Units.val_neg]
          ring
        · by_cases h14 : k₁ = k₄
          · have h23 : k₂ ≠ k₃ := fun h ↦ hnp (Or.inr (Or.inr ⟨h14, h⟩))
            refine ⟨k₂, fun ε ↦ ?_⟩
            simp only [Function.update_of_ne (Ne.symm h12).symm, Function.update_self,
              Function.update_of_ne h23.symm, Function.update_of_ne (h14 ▸ Ne.symm h12).symm,
              Units.val_neg]
            ring
          · refine ⟨k₁, fun ε ↦ ?_⟩
            simp only [Function.update_self, Function.update_of_ne (Ne.symm h12),
              Function.update_of_ne (Ne.symm h13), Function.update_of_ne (Ne.symm h14),
              Units.val_neg]
            ring
    obtain ⟨k₀, hflip⟩ := hodd
    let f : (↥Q → ℤˣ) → (↥Q → ℤˣ) := fun ε ↦ Function.update ε k₀ (-ε k₀)
    have hf_inv : ∀ ε, f (f ε) = ε := fun ε ↦ by ext j; by_cases hj : j = k₀ <;> simp [f, hj]
    have hsum_eq : ∑ ε : ↥Q → ℤˣ,
        (((ε k₁ : ℤ) * (ε k₂ : ℤ) * (ε k₃ : ℤ) * (ε k₄ : ℤ) : ℤ) : ℝ) =
        ∑ ε : ↥Q → ℤˣ,
        ((((f ε) k₁ : ℤ) * ((f ε) k₂ : ℤ) * ((f ε) k₃ : ℤ) * ((f ε) k₄ : ℤ) : ℤ) : ℝ) :=
      (Fintype.sum_bijective f ⟨fun a b h ↦ by rw [← hf_inv a, ← hf_inv b, h],
        fun b ↦ ⟨f b, hf_inv b⟩⟩ _ _ fun _ ↦ rfl).symm
    have hneg : ∑ ε : ↥Q → ℤˣ,
        (((ε k₁ : ℤ) * (ε k₂ : ℤ) * (ε k₃ : ℤ) * (ε k₄ : ℤ) : ℤ) : ℝ) = 0 := by
      have h2 : ∑ ε : ↥Q → ℤˣ,
          ((((f ε) k₁ : ℤ) * ((f ε) k₂ : ℤ) * ((f ε) k₃ : ℤ) * ((f ε) k₄ : ℤ) : ℤ) : ℝ) =
          -∑ ε : ↥Q → ℤˣ,
            (((ε k₁ : ℤ) * (ε k₂ : ℤ) * (ε k₃ : ℤ) * (ε k₄ : ℤ) : ℤ) : ℝ) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun ε _ ↦ by exact_mod_cast hflip ε
      linarith
    rw [← Finset.sum_mul, hneg, zero_mul]
  have hterm_le : ∀ k₁ k₂ k₃ k₄ : ↥Q,
      ∑ ε : ↥Q → ℤˣ,
        (((ε k₁ : ℤ) * (ε k₂ : ℤ) * (ε k₃ : ℤ) * (ε k₄ : ℤ) : ℤ) : ℝ) *
          (stdTrigMonomial k₄.1 x * starRingEnd ℂ (stdTrigMonomial k₃.1 x) *
            stdTrigMonomial k₂.1 x * starRingEnd ℂ (stdTrigMonomial k₁.1 x)).re ≤
        (Fintype.card (↥Q → ℤˣ) : ℝ) := by
    intro k₁ k₂ k₃ k₄
    calc _ ≤ ∑ _ε : ↥Q → ℤˣ, (1 : ℝ) := by
          refine Finset.sum_le_sum fun ε _ ↦ ?_
          have hu : ∀ u : ℤˣ, |((u : ℤ) : ℝ)| = 1 := fun u ↦ by
            rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num
          have h1 : |(((ε k₁ : ℤ) * (ε k₂ : ℤ) * (ε k₃ : ℤ) * (ε k₄ : ℤ) : ℤ) : ℝ)| ≤ 1 := by
            push_cast; simp only [abs_mul, hu, mul_one, le_refl]
          have h2 : |(stdTrigMonomial k₄.1 x * starRingEnd ℂ (stdTrigMonomial k₃.1 x) *
              stdTrigMonomial k₂.1 x * starRingEnd ℂ (stdTrigMonomial k₁.1 x)).re| ≤ 1 :=
            (Complex.abs_re_le_norm _).trans_eq (by simp)
          calc _ ≤ |_ * _| := le_abs_self _
            _ = _ := abs_mul _ _
            _ ≤ 1 * 1 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
            _ = 1 := one_mul 1
      _ = (Fintype.card (↥Q → ℤˣ) : ℝ) := by simp
  let U : Finset (↥Q × ↥Q × ↥Q × ↥Q) := Finset.univ
  have hcollapse : ∑ k₁ : ↥Q, ∑ k₂ : ↥Q, ∑ k₃ : ↥Q, ∑ k₄ : ↥Q,
      ∑ ε : ↥Q → ℤˣ,
        (((ε k₁ : ℤ) * (ε k₂ : ℤ) * (ε k₃ : ℤ) * (ε k₄ : ℤ) : ℤ) : ℝ) *
          (stdTrigMonomial k₄.1 x * starRingEnd ℂ (stdTrigMonomial k₃.1 x) *
            stdTrigMonomial k₂.1 x * starRingEnd ℂ (stdTrigMonomial k₁.1 x)).re =
      ∑ p ∈ U with paired p,
        ∑ ε : ↥Q → ℤˣ,
          (((ε p.1 : ℤ) * (ε p.2.1 : ℤ) * (ε p.2.2.1 : ℤ) * (ε p.2.2.2 : ℤ) : ℤ) : ℝ) *
            (stdTrigMonomial p.2.2.2.1 x * starRingEnd ℂ (stdTrigMonomial p.2.2.1.1 x) *
              stdTrigMonomial p.2.1.1 x *
                starRingEnd ℂ (stdTrigMonomial p.1.1 x)).re := by
    let g4 : ↥Q × ↥Q × ↥Q × ↥Q → ℝ := fun p ↦ ∑ ε : ↥Q → ℤˣ,
      (((ε p.1 : ℤ) * (ε p.2.1 : ℤ) * (ε p.2.2.1 : ℤ) * (ε p.2.2.2 : ℤ) : ℤ) : ℝ) *
        (stdTrigMonomial p.2.2.2.1 x * starRingEnd ℂ (stdTrigMonomial p.2.2.1.1 x) *
          stdTrigMonomial p.2.1.1 x * starRingEnd ℂ (stdTrigMonomial p.1.1 x)).re
    have hprod4 : (∑ k₁ : ↥Q, ∑ k₂ : ↥Q, ∑ k₃ : ↥Q, ∑ k₄ : ↥Q, g4 (k₁, k₂, k₃, k₄)) =
        ∑ p ∈ U, g4 p := by
      simp_rw [← Fintype.sum_prod_type']; rfl
    rw [hprod4]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp ↦ ?_
    exact hzero p.1 p.2.1 p.2.2.1 p.2.2.2
      (fun h ↦ hp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  rw [hcollapse]
  let embed : Fin 3 × ↥Q × ↥Q → ↥Q × ↥Q × ↥Q × ↥Q := fun t ↦
    match t.1 with
    | ⟨0, _⟩ => (t.2.1, t.2.1, t.2.2, t.2.2)
    | ⟨1, _⟩ => (t.2.1, t.2.2, t.2.1, t.2.2)
    | ⟨2, _⟩ => (t.2.1, t.2.2, t.2.2, t.2.1)
  have hsub_pair : (U.filter paired) ⊆ Finset.univ.image embed := by
    intro ⟨k₁, k₂, k₃, k₄⟩ hp
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, paired] at hp
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨(⟨0, by omega⟩, k₁, k₃), rfl⟩
    · exact ⟨(⟨1, by omega⟩, k₁, k₂), rfl⟩
    · exact ⟨(⟨2, by omega⟩, k₁, k₂), rfl⟩
  have hcard_pair : ((U.filter paired).card : ℝ) ≤ 3 * (Q.card : ℝ) ^ 2 := by
    have hc : (U.filter paired).card ≤ 3 * Q.card ^ 2 :=
      (Finset.card_le_card hsub_pair).trans (Finset.card_image_le.trans (by
        simp [Fintype.card_prod, sq]))
    exact_mod_cast hc
  calc _ ≤ ∑ _p ∈ U with paired _p, (Fintype.card (↥Q → ℤˣ) : ℝ) :=
        Finset.sum_le_sum fun t _ ↦ hterm_le t.1 t.2.1 t.2.2.1 t.2.2.2
    _ = ((U.filter paired).card : ℝ) * (Fintype.card (↥Q → ℤˣ) : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (3 * (Q.card : ℝ) ^ 2) * (Fintype.card (↥Q → ℤˣ) : ℝ) :=
        mul_le_mul_of_nonneg_right hcard_pair (Nat.cast_nonneg _)
    _ = (Fintype.card (↥Q → ℤˣ) : ℝ) * (3 * (Q.card : ℝ) ^ 2) := mul_comm _ _

private theorem integral_norm_pow_eq_eLpNorm_pow {d : ℕ} (k : ℕ) {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hptop : p ≠ ∞) (hp_eq : p.toReal = (k : ℝ))
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : MemLp f p (stdTorusMeasure d)) :
    ∫ x, ‖f x‖ ^ k ∂(stdTorusMeasure d) = ((eLpNorm f p (stdTorusMeasure d)).toReal) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by have := ENNReal.toReal_pos hp0 hptop; linarith
  have hI_nn : 0 ≤ ∫ x, ‖f x‖ ^ k ∂(stdTorusMeasure d) :=
    integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) k
  have h_eLp : (eLpNorm f p (stdTorusMeasure d)).toReal =
      (∫ x, ‖f x‖ ^ k ∂(stdTorusMeasure d)) ^ (1 / (k : ℝ)) := by
    rw [hf.eLpNorm_eq_integral_rpow_norm hp0 hptop, hp_eq, one_div]
    simp_rw [Real.rpow_natCast]
    exact ENNReal.toReal_ofReal (Real.rpow_nonneg hI_nn _)
  rw [h_eLp, ← Real.rpow_natCast _ k, ← Real.rpow_mul hI_nn, one_div_mul_cancel hk_pos.ne',
    Real.rpow_one]

private theorem eLpNorm_two_cube_le_one_mul_four_sq {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf4 : MemLp f 4 (stdTorusMeasure d)) :
    ((eLpNorm f 2 (stdTorusMeasure d)).toReal) ^ 3 ≤
      (eLpNorm f 1 (stdTorusMeasure d)).toReal *
        ((eLpNorm f 4 (stdTorusMeasure d)).toReal) ^ 2 := by
  have hf2 : MemLp f 2 (stdTorusMeasure d) := hf4.mono_exponent (by norm_num)
  have hf1 : MemLp f 1 (stdTorusMeasure d) := hf4.mono_exponent (by norm_num)
  have hpq3 : (3 / 2 : ℝ).HolderConjugate 3 := by constructor <;> norm_num
  have hmem1' :
      MemLp (fun x ↦ ‖f x‖ ^ (2 / 3 : ℝ)) (ENNReal.ofReal (3 / 2)) (stdTorusMeasure d) := by
    have h := hf1.norm_rpow_div (ENNReal.ofReal (2 / 3 : ℝ))
    have hq1 : (ENNReal.ofReal (2 / 3 : ℝ)).toReal = 2 / 3 := ENNReal.toReal_ofReal (by norm_num)
    have hp1 : (1 : ℝ≥0∞) / ENNReal.ofReal (2 / 3 : ℝ) = ENNReal.ofReal (3 / 2) := by
      rw [one_div, ← ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
    simpa only [hq1, hp1] using h
  have hmem4' : MemLp (fun x ↦ ‖f x‖ ^ (4 / 3 : ℝ)) (ENNReal.ofReal 3) (stdTorusMeasure d) := by
    have h := hf4.norm_rpow_div (ENNReal.ofReal (4 / 3 : ℝ))
    have hq4 : (ENNReal.ofReal (4 / 3 : ℝ)).toReal = 4 / 3 := ENNReal.toReal_ofReal (by norm_num)
    have hp4 : (4 : ℝ≥0∞) / ENNReal.ofReal (4 / 3 : ℝ) = ENNReal.ofReal 3 := by
      rw [div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos (by norm_num),
        show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num)]; norm_num
    simpa only [hq4, hp4] using h
  have hhol := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hpq3
    (ae_of_all _ fun x ↦ Real.rpow_nonneg (norm_nonneg (f x)) _)
    (ae_of_all _ fun x ↦ Real.rpow_nonneg (norm_nonneg (f x)) _) hmem1' hmem4'
  have hsplit : ∀ x, ‖f x‖ ^ (2 / 3 : ℝ) * ‖f x‖ ^ (4 / 3 : ℝ) = ‖f x‖ ^ 2 := fun x ↦ by
    rw [← Real.rpow_add_of_nonneg (norm_nonneg _) (by norm_num) (by norm_num)]; norm_num
  have hr1 : ∀ x, (‖f x‖ ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) = ‖f x‖ := fun x ↦ by
    rw [← Real.rpow_mul (norm_nonneg _)]; norm_num
  have hr4 : ∀ x, (‖f x‖ ^ (4 / 3 : ℝ)) ^ (3 : ℝ) = ‖f x‖ ^ 4 := fun x ↦ by
    rw [← Real.rpow_mul (norm_nonneg _)]; norm_num
  simp_rw [hsplit, hr1, hr4] at hhol
  have hI1 : ∫ x, ‖f x‖ ∂(stdTorusMeasure d) = (eLpNorm f 1 (stdTorusMeasure d)).toReal := by
    simpa only [pow_one] using
      integral_norm_pow_eq_eLpNorm_pow 1 (by norm_num) (by norm_num) (by norm_num) hf1
  rw [integral_norm_pow_eq_eLpNorm_pow 2 (by norm_num) (by norm_num) (by norm_num) hf2, hI1,
    integral_norm_pow_eq_eLpNorm_pow 4 (by norm_num) (by norm_num) (by norm_num) hf4] at hhol
  have hpow := Real.rpow_le_rpow (sq_nonneg _) hhol (by norm_num : (0 : ℝ) ≤ 3 / 2)
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ENNReal.toReal_nonneg,
    Real.mul_rpow (Real.rpow_nonneg ENNReal.toReal_nonneg _)
      (Real.rpow_nonneg (pow_nonneg ENNReal.toReal_nonneg 4) _),
    ← Real.rpow_mul ENNReal.toReal_nonneg,
    ← Real.rpow_mul (pow_nonneg ENNReal.toReal_nonneg 4),
    ← Real.rpow_natCast _ 4, ← Real.rpow_mul ENNReal.toReal_nonneg] at hpow
  norm_num at hpow
  exact hpow

private theorem trig_L1_lower_of_L2_L4 {m : ℕ} (hm₁ : 1 ≤ m) {M₀ L₁ L₂ L₄ P₂ : ℝ}
    (hM₀ : 0 < M₀) (hL₁ : 0 ≤ L₁) (hL₄ : 0 ≤ L₄) (hP₂ : 0 ≤ P₂)
    (hdiff_L2 : M₀ / Real.sqrt 2 ≤ L₂) (hP_tri : P₂ ≤ 2 * M₀ + L₂)
    (hL4_tri : L₄ ≤ 2 * M₀ + (m : ℝ) ^ (1 / 4 : ℝ) * P₂) (hcube : L₂ ^ 3 ≤ L₁ * L₄ ^ 2) :
    (1 / 256 : ℝ) * (m : ℝ) ^ (-(1 / 2 : ℝ)) * M₀ ≤ L₁ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm₁
  have hm14_ge1 : (1 : ℝ) ≤ (m : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hm_ge1 (by norm_num)
  have hm14_nn : 0 ≤ (m : ℝ) ^ (1 / 4 : ℝ) := by positivity
  have hm12_nn : 0 ≤ (m : ℝ) ^ (1 / 2 : ℝ) := by positivity
  have hm_factor : (1 + (m : ℝ) ^ (1 / 4 : ℝ)) ^ 2 ≤ 4 * (m : ℝ) ^ (1 / 2 : ℝ) := by
    calc (1 + (m : ℝ) ^ (1 / 4 : ℝ)) ^ 2 ≤ (2 * (m : ℝ) ^ (1 / 4 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 2
      _ = 4 * ((m : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by ring
      _ = 4 * (m : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hm_pos.le]; norm_num
  have h_inv : (m : ℝ) ^ (-(1 / 2 : ℝ)) * (m : ℝ) ^ (1 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add hm_pos, neg_add_cancel, Real.rpow_zero]
  by_cases hcase : P₂ ≤ 4 * M₀
  · have h4_le : L₄ ≤ 4 * (1 + (m : ℝ) ^ (1 / 4 : ℝ)) * M₀ := by nlinarith
    have hnum : (M₀ / Real.sqrt 2) ^ 3 ≤ L₁ * (64 * (m : ℝ) ^ (1 / 2 : ℝ) * M₀ ^ 2) := by
      calc (M₀ / Real.sqrt 2) ^ 3 ≤ L₂ ^ 3 := pow_le_pow_left₀ (by positivity) hdiff_L2 3
        _ ≤ L₁ * L₄ ^ 2 := hcube
        _ ≤ L₁ * (4 * (1 + (m : ℝ) ^ (1 / 4 : ℝ)) * M₀) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL₄ h4_le 2) hL₁
        _ ≤ L₁ * (64 * (m : ℝ) ^ (1 / 2 : ℝ) * M₀ ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ hL₁
            calc _ = 16 * (1 + (m : ℝ) ^ (1 / 4 : ℝ)) ^ 2 * M₀ ^ 2 := by ring
              _ ≤ 16 * (4 * (m : ℝ) ^ (1 / 2 : ℝ)) * M₀ ^ 2 := by nlinarith [sq_nonneg M₀]
              _ = _ := by ring
    have hsq2_le : 2 * Real.sqrt 2 ≤ 4 := by
      have hsq : Real.sqrt 2 ≤ 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
      linarith
    have hM3 : M₀ ^ 3 ≤ 4 * (M₀ / Real.sqrt 2) ^ 3 := by
      rw [div_pow, show Real.sqrt 2 ^ 3 = Real.sqrt 2 ^ 2 * Real.sqrt 2 by ring,
        Real.sq_sqrt (by norm_num), mul_div_assoc', le_div_iff₀ (by positivity)]
      nlinarith [pow_pos hM₀ 3]
    have hmul : M₀ ^ 3 ≤ 256 * (m : ℝ) ^ (1 / 2 : ℝ) * L₁ * M₀ ^ 2 := by linarith
    have hstep : M₀ ≤ 256 * (m : ℝ) ^ (1 / 2 : ℝ) * L₁ := by nlinarith [pow_pos hM₀ 2]
    calc (1 / 256 : ℝ) * (m : ℝ) ^ (-(1 / 2 : ℝ)) * M₀
        ≤ (1 / 256 : ℝ) * (m : ℝ) ^ (-(1 / 2 : ℝ)) * (256 * (m : ℝ) ^ (1 / 2 : ℝ) * L₁) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = ((m : ℝ) ^ (-(1 / 2 : ℝ)) * (m : ℝ) ^ (1 / 2 : ℝ)) * L₁ := by ring
      _ = L₁ := by rw [h_inv, one_mul]
  · push Not at hcase
    have hdiff_ge : P₂ / 2 ≤ L₂ := by linarith
    have h4_le : L₄ ≤ (1 + (m : ℝ) ^ (1 / 4 : ℝ)) * P₂ := by nlinarith
    have hnum : (P₂ / 2) ^ 3 ≤ L₁ * (4 * (m : ℝ) ^ (1 / 2 : ℝ) * P₂ ^ 2) := by
      calc (P₂ / 2) ^ 3 ≤ L₂ ^ 3 := pow_le_pow_left₀ (by positivity) hdiff_ge 3
        _ ≤ L₁ * L₄ ^ 2 := hcube
        _ ≤ L₁ * ((1 + (m : ℝ) ^ (1 / 4 : ℝ)) * P₂) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL₄ h4_le 2) hL₁
        _ ≤ L₁ * (4 * (m : ℝ) ^ (1 / 2 : ℝ) * P₂ ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ hL₁
            calc _ = (1 + (m : ℝ) ^ (1 / 4 : ℝ)) ^ 2 * P₂ ^ 2 := by ring
              _ ≤ (4 * (m : ℝ) ^ (1 / 2 : ℝ)) * P₂ ^ 2 :=
                  mul_le_mul_of_nonneg_right hm_factor (sq_nonneg P₂)
    have hP_pos : 0 < P₂ := by linarith
    have hstep : P₂ ≤ 32 * (m : ℝ) ^ (1 / 2 : ℝ) * L₁ := by
      have h8 : P₂ ^ 3 ≤ 32 * (m : ℝ) ^ (1 / 2 : ℝ) * L₁ * P₂ ^ 2 := by linarith
      nlinarith [pow_pos hP_pos 2]
    have hstep' : M₀ ≤ 256 * (m : ℝ) ^ (1 / 2 : ℝ) * L₁ := by nlinarith [mul_nonneg hm12_nn hL₁]
    calc (1 / 256 : ℝ) * (m : ℝ) ^ (-(1 / 2 : ℝ)) * M₀
        ≤ (1 / 256 : ℝ) * (m : ℝ) ^ (-(1 / 2 : ℝ)) * (256 * (m : ℝ) ^ (1 / 2 : ℝ) * L₁) :=
          mul_le_mul_of_nonneg_left hstep' (by positivity)
      _ = ((m : ℝ) ^ (-(1 / 2 : ℝ)) * (m : ℝ) ^ (1 / 2 : ℝ)) * L₁ := by ring
      _ = L₁ := by rw [h_inv, one_mul]

/-- **DeVore--Temlyakov $L^p$ lower bound.** For $1 \le p \le \infty$, $0 < q \le \infty$,
$m \ge 1$, and $2m \le (2n + 1)^d$, there exists an absolute constant $c > 0$ such that
$$\sup_{T \in B_q^n} E_m(T)_{L^p(\mathbb{T}^d)} \ge c \, m^{-1/2} (2n + 1)^{d(1/2 - 1/q)}.$$ -/
theorem bestNTermTrigBall_lower_Lp {d n m : ℕ} {p q : ℝ≥0∞}
    (hp₁ : 1 ≤ p) (hq₀ : 0 < q) (hm₁ : 1 ≤ m) (hmN : 2 * m ≤ (2 * n + 1) ^ d) :
    ∃ c > 0,
      ENNReal.ofReal (c * (m : ℝ) ^ (-(1 / 2 : ℝ)) *
        ((2 * (n : ℝ) + 1) ^ (d : ℝ)) ^ (1 / 2 - (1 / q).toReal)) ≤
        ⨆ T ∈ trigPolyLpBall d n q, bestNTermTrigError p m T := by
  classical
  refine ⟨1 / 256, by norm_num, ?_⟩
  set Q := trigPolyCube d n
  have hQ_card : Q.card = (2 * n + 1) ^ d := card_trigPolyCube d n
  have hQ_ge2 : 2 ≤ Q.card := by omega
  set N : ℝ := (2 * (n : ℝ) + 1) ^ (d : ℝ)
  have hN_eq : (Q.card : ℝ) = N := by
    rw [hQ_card, Nat.cast_pow]; dsimp [N]; rw [← Real.rpow_natCast]; push_cast; rfl
  have hN_pos : 0 < N := by rw [← hN_eq]; exact Nat.cast_pos.mpr (by omega)
  set α : ℝ := N ^ (-(1 / q).toReal)
  set M₀ : ℝ := N ^ (1 / 2 - (1 / q).toReal)
  have hα_pos : 0 < α := Real.rpow_pos_of_pos hN_pos _
  have hM₀_pos : 0 < M₀ := Real.rpow_pos_of_pos hN_pos _
  have hM₀_sq : M₀ ^ 2 = N * α ^ 2 := by
    have heq : M₀ = N ^ (1 / 2 : ℝ) * α := by
      dsimp [M₀, α]; rw [← Real.rpow_add hN_pos, sub_eq_add_neg]
    rw [heq, mul_pow, ← Real.rpow_natCast (N ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hN_pos.le]; norm_num
  have hM₀_four : M₀ ^ 4 = N ^ 2 * α ^ 4 := by
    calc M₀ ^ 4 = (M₀ ^ 2) ^ 2 := by ring
      _ = (N * α ^ 2) ^ 2 := by rw [hM₀_sq]
      _ = N ^ 2 * α ^ 4 := by ring
  have hint_rad : ∀ ε : ↥Q → ℤˣ,
      Integrable (fun x ↦ ‖rademacherTrigPoly Q ε x‖ ^ 4) (stdTorusMeasure d) := by
    intro ε
    have hc : Continuous fun x ↦ ‖rademacherTrigPoly Q ε x‖ ^ 4 :=
      (continuous_trig_sum Finset.univ (fun k ↦ (((ε k : ℤ) : ℝ) : ℂ)) (fun k ↦ k.1)).norm.pow 4
    exact Integrable.of_bound hc.aestronglyMeasurable ((Q.card : ℝ) ^ 4)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 4)]
        refine pow_le_pow_left₀ (norm_nonneg _) ?_ 4
        have hu : ∀ k : ↥Q, ‖(((ε k : ℤ) : ℝ) : ℂ) * stdTrigMonomial k.1 x‖ = 1 := fun k ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_stdTrigMonomial, mul_one]
          rcases Int.units_eq_one_or (ε k) with h | h <;> simp [h]
        calc ‖rademacherTrigPoly Q ε x‖
            ≤ ∑ k : ↥Q, ‖(((ε k : ℤ) : ℝ) : ℂ) * stdTrigMonomial k.1 x‖ := norm_sum_le _ _
          _ = ∑ _k : ↥Q, (1 : ℝ) := Finset.sum_congr rfl fun k _ ↦ hu k
          _ = (Q.card : ℝ) := by simp)
  have hsum_int_le : ∑ ε : ↥Q → ℤˣ,
      ∫ x, ‖rademacherTrigPoly Q ε x‖ ^ 4 ∂(stdTorusMeasure d) ≤
      ∑ _ε : ↥Q → ℤˣ, (3 * (Q.card : ℝ) ^ 2) := by
    rw [← integral_finsetSum _ fun ε _ ↦ hint_rad ε, Finset.sum_const, nsmul_eq_mul]
    have hint_all : Integrable (fun x ↦ ∑ ε : ↥Q → ℤˣ, ‖rademacherTrigPoly Q ε x‖ ^ 4)
        (stdTorusMeasure d) := by
      have haux : ∀ s : Finset (↥Q → ℤˣ),
          Integrable (fun x ↦ ∑ ε ∈ s, ‖rademacherTrigPoly Q ε x‖ ^ 4) (stdTorusMeasure d) := by
        intro s; induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          exact ((hint_rad a).add ih).congr (ae_of_all _ fun x ↦ by simp [Finset.sum_insert ha])
      exact haux Finset.univ
    calc _ ≤ ∫ _x : EuclideanSpace ℝ (Fin d),
            (Fintype.card (↥Q → ℤˣ) : ℝ) * (3 * (Q.card : ℝ) ^ 2) ∂(stdTorusMeasure d) :=
          integral_mono hint_all (integrable_const _) fun x ↦ rademacher_fourth_moment_sum_le Q x
      _ = _ := by simp
  obtain ⟨ε₀, _, hε₀⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum_int_le
  let c₀ : (Fin d → ℤ) → ℂ := fun j ↦
    if h : j ∈ Q then ((α * ((ε₀ ⟨j, h⟩ : ℤ) : ℝ) : ℝ) : ℂ) else 0
  let T₀ : EuclideanSpace ℝ (Fin d) → ℂ := ((α : ℝ) : ℂ) • rademacherTrigPoly Q ε₀
  have hT₀_sum : T₀ = ∑ k ∈ Q, c₀ k • stdTrigMonomial k := by
    ext x; simp only [T₀, rademacherTrigPoly, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      Finset.sum_apply]; rw [← Finset.sum_coe_sort Q]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [c₀, k.2, mul_assoc]
  have hT₀_mem_space : T₀ ∈ trigPolySpace d n := ⟨_, hT₀_sum⟩
  have hT₀_coeff : ∀ j : Fin d → ℤ, stdFourierCoeff T₀ j = c₀ j := fun j ↦ by
    rw [hT₀_sum, stdFourierCoeff_sum_trigMonomial]; by_cases hj : j ∈ Q <;> simp [c₀, hj]
  have hT₀_coeff_norm : ∀ j : Fin d → ℤ, ‖stdFourierCoeff T₀ j‖ = if j ∈ Q then α else 0 := by
    intro j; rw [hT₀_coeff]; by_cases hj : j ∈ Q
    · have hu : |((ε₀ ⟨j, hj⟩ : ℤ) : ℝ)| = 1 := by
        rcases Int.units_eq_one_or (ε₀ ⟨j, hj⟩) with h | h <;> simp [h]
      simp [c₀, hj, abs_of_pos hα_pos, hu]
    · simp [c₀, hj]
  have hT₀_ball : T₀ ∈ trigPolyLpBall d n q := by
    by_cases hq_top : q = ∞
    · subst hq_top; rw [mem_trigPolyLpBall_top_iff]
      refine ⟨hT₀_mem_space, iSup_le fun j ↦ ?_⟩
      have hα1 : α = 1 := by simp [α]
      rw [← ofReal_norm, hT₀_coeff_norm, hα1]; split_ifs <;> simp
    · rw [mem_trigPolyLpBall_of_pos_of_ne_top hq₀ hq_top]
      refine ⟨hT₀_mem_space, ?_⟩
      have hqr : 0 < q.toReal := ENNReal.toReal_pos hq₀.ne' hq_top
      have hqinv : (1 / q).toReal = 1 / q.toReal := by simp
      have hsum_q : (∑ k ∈ Q, ‖stdFourierCoeff T₀ k‖ₑ ^ q.toReal) = 1 := by
        have hterm : ∀ k ∈ Q, ‖stdFourierCoeff T₀ k‖ₑ ^ q.toReal = ENNReal.ofReal (N⁻¹) := by
          intro k hk
          rw [← ofReal_norm, hT₀_coeff_norm, ite_eq_left_iff.mpr (fun h ↦ absurd hk h),
            ENNReal.ofReal_rpow_of_nonneg hα_pos.le hqr.le]
          congr 1; dsimp [α]
          rw [hqinv, ← Real.rpow_mul hN_pos.le, neg_mul, one_div_mul_cancel hqr.ne',
            Real.rpow_neg_one]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), hN_eq,
          mul_inv_cancel₀ hN_pos.ne', ENNReal.ofReal_one]
      rw [hsum_q, ENNReal.one_rpow]
  refine le_iSup_of_le T₀ (le_iSup_of_le hT₀_ball ?_)
  have hT₀_L4 : (eLpNorm T₀ 4 (stdTorusMeasure d)).toReal ≤ 2 * M₀ := by
    have h4eq := integral_norm_pow_eq_eLpNorm_pow 4 (by norm_num) (by norm_num) (by norm_num)
      (memLp_of_mem_trigPolySpace hT₀_mem_space 4)
    have hint_le : ((eLpNorm T₀ 4 (stdTorusMeasure d)).toReal) ^ 4 ≤ (2 * M₀) ^ 4 := by
      rw [← h4eq]
      have hpt : ∀ x, ‖T₀ x‖ ^ 4 = α ^ 4 * ‖rademacherTrigPoly Q ε₀ x‖ ^ 4 := fun x ↦ by
        simp only [T₀, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hα_pos.le]; ring
      simp_rw [hpt, integral_const_mul]
      calc _ ≤ α ^ 4 * (3 * (Q.card : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hε₀ (pow_nonneg hα_pos.le 4)
        _ = 3 * (N ^ 2 * α ^ 4) := by rw [hN_eq]; ring
        _ = 3 * M₀ ^ 4 := by rw [hM₀_four]
        _ ≤ (2 * M₀) ^ 4 := by nlinarith [pow_nonneg hM₀_pos.le 4]
    exact (pow_le_pow_iff_left₀ ENNReal.toReal_nonneg (by positivity)
      (by norm_num : 4 ≠ 0)).mp hint_le
  rw [bestNTermTrigError_def]
  refine le_iInf fun γ ↦ le_iInf fun hγ ↦ le_iInf fun c ↦ ?_
  let P : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ ∑ k : ↥γ, c k * stdTrigMonomial k.1 x
  let cP : (Fin d → ℤ) → ℂ := fun j ↦ if h : j ∈ γ then c ⟨j, h⟩ else 0
  have hP_coeff : ∀ j : Fin d → ℤ, stdFourierCoeff P j = cP j := stdFourierCoeff_sparseTrigSum γ c
  obtain ⟨N_P, hP_space⟩ := exists_sparseTrigSum_mem_trigPolySpace γ c
  have hsub_space : T₀ - P ∈ trigPolySpace d (max n N_P) :=
    trigPolySpace_sub (trigPolySpace_mono (le_max_left n N_P) hT₀_mem_space)
      (trigPolySpace_mono (le_max_right n N_P) hP_space)
  have hdiff_mem2 := memLp_of_mem_trigPolySpace hsub_space 2
  have hdiff_mem4 := memLp_of_mem_trigPolySpace hsub_space 4
  have hP_mem2 := memLp_of_mem_trigPolySpace hP_space 2
  have hP_mem4 := memLp_of_mem_trigPolySpace hP_space 4
  have hsub_coeff : ∀ k, stdFourierCoeff (T₀ - P) k = c₀ k - cP k := fun k ↦ by
    change stdFourierCoeff (fun x ↦ T₀ x - P x) k = _
    rw [stdFourierCoeff_sub_of_mem_trigPolySpace
      (trigPolySpace_mono (le_max_left n N_P) hT₀_mem_space)
      (trigPolySpace_mono (le_max_right n N_P) hP_space), hT₀_coeff, hP_coeff]
  have hdiff_L2 : M₀ / Real.sqrt 2 ≤ (eLpNorm (T₀ - P) 2 (stdTorusMeasure d)).toReal := by
    have hL2_sq : ∑ k ∈ Q \ γ, α ^ 2 ≤
        ((eLpNorm (T₀ - P) 2 (stdTorusMeasure d)).toReal) ^ 2 := by
      have hpars_sq : ((eLpNorm (T₀ - P) 2 (stdTorusMeasure d)).toReal) ^ 2 =
          ((eLpNorm (stdFourierCoeff (T₀ - P)) 2 Measure.count).toReal) ^ 2 := by
        rw [eLpNorm_stdFourierCoeff_two_eq hdiff_mem2]
      rw [hpars_sq, eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num)
          (measurable_of_countable _).aestronglyMeasurable, eLpNorm', lintegral_count,
        ← ENNReal.toReal_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      have htsum : ∑' k : Fin d → ℤ, ‖stdFourierCoeff (T₀ - P) k‖ₑ ^ (2 : ℝ≥0∞).toReal =
          ∑ k ∈ Q ∪ γ, ‖stdFourierCoeff (T₀ - P) k‖ₑ ^ (2 : ℝ) := by
        refine tsum_eq_sum fun k hk ↦ ?_
        simp only [Finset.mem_union, not_or] at hk
        simp [hsub_coeff, c₀, cP, hk.1, hk.2]
      rw [htsum]; norm_num
      have hsub_le : ∑ k ∈ Q \ γ, ENNReal.ofReal (α ^ 2) ≤
          ∑ k ∈ Q ∪ γ, ‖stdFourierCoeff (T₀ - P) k‖ₑ ^ (2 : ℝ) := by
        calc _ ≤ ∑ k ∈ Q \ γ, ‖stdFourierCoeff (T₀ - P) k‖ₑ ^ (2 : ℝ) := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              simp only [Finset.mem_sdiff] at hk
              have hn : ‖stdFourierCoeff (T₀ - P) k‖ = α := by
                rw [hsub_coeff]
                have hu : |((ε₀ ⟨k, hk.1⟩ : ℤ) : ℝ)| = 1 := by
                  rcases Int.units_eq_one_or (ε₀ ⟨k, hk.1⟩) with h | h <;> simp [h]
                simp [c₀, cP, hk.1, hk.2, abs_of_pos hα_pos, hu]
              rw [← ofReal_norm, hn, ENNReal.ofReal_pow hα_pos.le]; norm_num
          _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.sdiff_subset.trans Finset.subset_union_left)
      have hfin_ne_top : (∑ k ∈ Q ∪ γ, ‖stdFourierCoeff (T₀ - P) k‖ₑ ^ (2 : ℝ)) ≠ ⊤ :=
        ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.rpow_ne_top_of_nonneg (by norm_num) eNorm_ne_top
      simpa [Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_sum,
        ENNReal.toReal_ofReal (sq_nonneg α)] using ENNReal.toReal_mono hfin_ne_top hsub_le
    have hcard_sdiff : N / 2 ≤ ((Q \ γ).card : ℝ) := by
      have hs1 : Q.card ≤ (Q \ γ).card + m := by
        have hpart := Finset.card_sdiff_add_card_inter Q γ
        have hinter : (Q ∩ γ).card ≤ γ.card := Finset.card_le_card Finset.inter_subset_right
        omega
      have hs2 : (2 * m : ℝ) ≤ N := by rw [← hN_eq]; exact_mod_cast (hQ_card ▸ hmN)
      have hs3 : (Q.card : ℝ) ≤ ((Q \ γ).card : ℝ) + (m : ℝ) := by exact_mod_cast hs1
      linarith
    have hsq_ge :
        (M₀ / Real.sqrt 2) ^ 2 ≤ ((eLpNorm (T₀ - P) 2 (stdTorusMeasure d)).toReal) ^ 2 := by
      calc _ = M₀ ^ 2 / 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]
        _ = (N / 2) * α ^ 2 := by rw [hM₀_sq]; ring
        _ ≤ ((Q \ γ).card : ℝ) * α ^ 2 := mul_le_mul_of_nonneg_right hcard_sdiff (sq_nonneg α)
        _ = ∑ k ∈ Q \ γ, α ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := hL2_sq
    nlinarith [Real.sqrt_nonneg 2, div_nonneg hM₀_pos.le (Real.sqrt_nonneg 2),
      ENNReal.toReal_nonneg (a := eLpNorm (T₀ - P) 2 (stdTorusMeasure d))]
  have hP_L4 : (eLpNorm P 4 (stdTorusMeasure d)).toReal ≤
      (m : ℝ) ^ (1 / 4 : ℝ) * (eLpNorm P 2 (stdTorusMeasure d)).toReal := by
    have hpars_P : ∑ k : ↥γ, ‖c k‖ ^ 2 ≤ ((eLpNorm P 2 (stdTorusMeasure d)).toReal) ^ 2 := by
      have hpars_sq : ((eLpNorm P 2 (stdTorusMeasure d)).toReal) ^ 2 =
          ((eLpNorm (stdFourierCoeff P) 2 Measure.count).toReal) ^ 2 := by
        rw [eLpNorm_stdFourierCoeff_two_eq hP_mem2]
      rw [hpars_sq, eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num)
          (measurable_of_countable _).aestronglyMeasurable, eLpNorm', lintegral_count,
        ← ENNReal.toReal_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      have htsum : ∑' k : Fin d → ℤ, ‖stdFourierCoeff P k‖ₑ ^ (2 : ℝ≥0∞).toReal =
          ∑ k ∈ γ, ‖stdFourierCoeff P k‖ₑ ^ (2 : ℝ) :=
        tsum_eq_sum fun k hk ↦ by simp [hP_coeff, cP, hk]
      rw [htsum]; norm_num
      have hfin_P : ∀ k ∈ γ, ‖stdFourierCoeff P k‖ₑ ^ (2 : ℕ) ≠ ⊤ :=
        fun _ _ ↦ ENNReal.pow_ne_top eNorm_ne_top
      rw [ENNReal.toReal_sum hfin_P,
        ← Finset.sum_coe_sort γ (fun k ↦ (‖stdFourierCoeff P k‖ₑ ^ (2 : ℕ)).toReal)]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [← ofReal_norm, hP_coeff, ENNReal.toReal_pow, ENNReal.toReal_ofReal (norm_nonneg _)]
      simp [cP, k.2]
    have hpt_sq : ∀ x, ‖P x‖ ^ 2 ≤ (m : ℝ) * ((eLpNorm P 2 (stdTorusMeasure d)).toReal) ^ 2 := by
      intro x
      have hsum_le : ‖P x‖ ≤ ∑ k : ↥γ, ‖c k‖ := by
        calc ‖P x‖ ≤ ∑ k : ↥γ, ‖c k * stdTrigMonomial k.1 x‖ := norm_sum_le _ _
          _ = ∑ k : ↥γ, ‖c k‖ := by simp
      have hcs : (∑ k : ↥γ, ‖c k‖) ^ 2 ≤ (∑ k : ↥γ, ‖c k‖ ^ 2) * (m : ℝ) := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun k : ↥γ ↦ ‖c k‖) (fun _ : ↥γ ↦ (1 : ℝ))
        have h1 : (∑ _k : ↥γ, (1 : ℝ) ^ 2) ≤ (m : ℝ) := by
          simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
            mul_one]
          exact_mod_cast hγ
        simpa using h.trans (mul_le_mul_of_nonneg_left h1 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      calc ‖P x‖ ^ 2 ≤ (∑ k : ↥γ, ‖c k‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hsum_le 2
        _ ≤ (∑ k : ↥γ, ‖c k‖ ^ 2) * (m : ℝ) := hcs
        _ ≤ ((eLpNorm P 2 (stdTorusMeasure d)).toReal) ^ 2 * (m : ℝ) :=
            mul_le_mul_of_nonneg_right hpars_P (Nat.cast_nonneg _)
        _ = (m : ℝ) * ((eLpNorm P 2 (stdTorusMeasure d)).toReal) ^ 2 := mul_comm _ _
    have hint_P4 : ∫ x, ‖P x‖ ^ 4 ∂(stdTorusMeasure d) ≤
        (m : ℝ) * ((eLpNorm P 2 (stdTorusMeasure d)).toReal) ^ 4 := by
      have hi4 : Integrable (fun x ↦ ‖P x‖ ^ 4) (stdTorusMeasure d) := by
        simpa [P] using hP_mem4.integrable_norm_rpow (by norm_num) (by norm_num)
      have hi2 : Integrable (fun x ↦ ‖P x‖ ^ 2) (stdTorusMeasure d) := by
        simpa [P] using hP_mem2.integrable_norm_rpow (by norm_num) (by norm_num)
      calc _ ≤ ∫ x, ((m : ℝ) * ((eLpNorm P 2 (stdTorusMeasure d)).toReal) ^ 2) * ‖P x‖ ^ 2
              ∂(stdTorusMeasure d) :=
            integral_mono hi4 (hi2.const_mul _) fun x ↦ by
              have h4 : ‖P x‖ ^ 4 = ‖P x‖ ^ 2 * ‖P x‖ ^ 2 := by ring
              rw [h4]; exact mul_le_mul_of_nonneg_right (hpt_sq x) (sq_nonneg _)
        _ = ((m : ℝ) * ((eLpNorm P 2 (stdTorusMeasure d)).toReal) ^ 2) *
              ∫ x, ‖P x‖ ^ 2 ∂(stdTorusMeasure d) := integral_const_mul _ _
        _ = (m : ℝ) * ((eLpNorm P 2 (stdTorusMeasure d)).toReal) ^ 4 := by
            rw [integral_norm_pow_eq_eLpNorm_pow 2
              (by norm_num) (by norm_num) (by norm_num) hP_mem2]
            ring
    rw [integral_norm_pow_eq_eLpNorm_pow 4 (by norm_num) (by norm_num) (by norm_num) hP_mem4]
      at hint_P4
    have hpow := Real.rpow_le_rpow (pow_nonneg ENNReal.toReal_nonneg 4) hint_P4
      (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [Real.mul_rpow (Nat.cast_nonneg _) (pow_nonneg ENNReal.toReal_nonneg 4),
      ← Real.rpow_natCast _ 4, ← Real.rpow_mul ENNReal.toReal_nonneg,
      ← Real.rpow_natCast _ 4, ← Real.rpow_mul ENNReal.toReal_nonneg] at hpow
    norm_num at hpow
    exact hpow
  have hdiff_L4_tri : (eLpNorm (T₀ - P) 4 (stdTorusMeasure d)).toReal ≤
      2 * M₀ + (m : ℝ) ^ (1 / 4 : ℝ) * (eLpNorm P 2 (stdTorusMeasure d)).toReal := by
    have htri := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
        ⟨(memLp_of_mem_trigPolySpace hT₀_mem_space 4).eLpNorm_ne_top, hP_mem4.eLpNorm_ne_top⟩)
      (eLpNorm_sub_le (by norm_num : (1 : ℝ≥0∞) ≤ 4))
    rw [ENNReal.toReal_add (memLp_of_mem_trigPolySpace hT₀_mem_space 4).eLpNorm_ne_top
      hP_mem4.eLpNorm_ne_top] at htri
    linarith
  have hP_tri : (eLpNorm P 2 (stdTorusMeasure d)).toReal ≤
      2 * M₀ + (eLpNorm (T₀ - P) 2 (stdTorusMeasure d)).toReal := by
    have hT₀_L2 : (eLpNorm T₀ 2 (stdTorusMeasure d)).toReal ≤ 2 * M₀ :=
      (ENNReal.toReal_mono (memLp_of_mem_trigPolySpace hT₀_mem_space 4).eLpNorm_ne_top
        (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))).trans hT₀_L4
    have htri := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
        ⟨(memLp_of_mem_trigPolySpace hT₀_mem_space 2).eLpNorm_ne_top, hdiff_mem2.eLpNorm_ne_top⟩)
      (eLpNorm_sub_le (by norm_num : (1 : ℝ≥0∞) ≤ 2))
    rw [sub_sub_cancel, ENNReal.toReal_add
      (memLp_of_mem_trigPolySpace hT₀_mem_space 2).eLpNorm_ne_top
      hdiff_mem2.eLpNorm_ne_top] at htri
    linarith
  have hL1_ge := trig_L1_lower_of_L2_L4 hm₁ hM₀_pos ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg hdiff_L2 hP_tri hdiff_L4_tri
    (eLpNorm_two_cube_le_one_mul_four_sq hdiff_mem4)
  have hdiff_ne_top : eLpNorm (T₀ - P) p (stdTorusMeasure d) ≠ ⊤ :=
    (memLp_of_mem_trigPolySpace hsub_space p).eLpNorm_ne_top
  have hp_ge1' : (eLpNorm (T₀ - P) 1 (stdTorusMeasure d)).toReal ≤
      (eLpNorm (T₀ - P) p (stdTorusMeasure d)).toReal :=
    ENNReal.toReal_mono hdiff_ne_top (eLpNorm_le_eLpNorm_of_exponent_le hp₁)
  calc ENNReal.ofReal ((1 / 256 : ℝ) * (m : ℝ) ^ (-(1 / 2 : ℝ)) * M₀)
      ≤ ENNReal.ofReal ((eLpNorm (T₀ - P) 1 (stdTorusMeasure d)).toReal) :=
        ENNReal.ofReal_le_ofReal hL1_ge
    _ ≤ ENNReal.ofReal ((eLpNorm (T₀ - P) p (stdTorusMeasure d)).toReal) :=
        ENNReal.ofReal_le_ofReal hp_ge1'
    _ = eLpNorm (T₀ - P) p (stdTorusMeasure d) := ENNReal.ofReal_toReal hdiff_ne_top

end DeVoreTemlyakovLower

/-! ### DeVore--Temlyakov $L^\infty$ Upper Bound via Maurey Empirical Sampling -/

section DeVoreTemlyakovUpper

private theorem sum_norm_stdFourierCoeff_le_of_mem_trigPolyLpBall {d n : ℕ} {q : ℝ≥0∞}
    (hq₁ : 1 ≤ q) (hq₂ : q ≤ 2) {T : EuclideanSpace ℝ (Fin d) → ℂ}
    (hT : T ∈ trigPolyLpBall d n q) :
    ∑ k ∈ trigPolyCube d n, ‖stdFourierCoeff T k‖ ≤
      ((2 * (n : ℝ) + 1) ^ (d : ℝ)) ^ (1 - (1 / q).toReal) := by
  set Q := trigPolyCube d n
  have hQ_card : Q.card = (2 * n + 1) ^ d := card_trigPolyCube d n
  set N : ℝ := (2 * (n : ℝ) + 1) ^ (d : ℝ)
  have hN_eq : (Q.card : ℝ) = N := by
    rw [hQ_card, Nat.cast_pow]; dsimp [N]; rw [← Real.rpow_natCast]; push_cast; rfl
  have hN_pos : 0 < N := by dsimp [N]; positivity
  by_cases hq1_eq : q = 1
  · subst hq1_eq
    have hball := (mem_trigPolyLpBall_of_pos_of_ne_top zero_lt_one ENNReal.one_ne_top).mp hT
    have hsum_e : ∑ k ∈ Q, ‖stdFourierCoeff T k‖ₑ ≤ 1 := by simpa using hball.2
    have hsum_r : ∑ k ∈ Q, ‖stdFourierCoeff T k‖ ≤ 1 := by
      have hne_top : ∀ k ∈ Q, ‖stdFourierCoeff T k‖ₑ ≠ ⊤ := fun _ _ ↦ eNorm_ne_top
      have htoReal := ENNReal.toReal_mono ENNReal.one_ne_top hsum_e
      rw [ENNReal.toReal_sum hne_top, ENNReal.toReal_one] at htoReal
      exact htoReal
    have hexp0 : (1 : ℝ) - (1 / (1 : ℝ≥0∞)).toReal = 0 := by simp
    rw [hexp0, Real.rpow_zero]
    exact hsum_r
  · have hq_gt1 : 1 < q := lt_of_le_of_ne hq₁ (Ne.symm hq1_eq)
    have hq_top : q ≠ ∞ := ne_of_lt (lt_of_le_of_lt hq₂ (by norm_num))
    have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans hq_gt1).ne' hq_top
    have hq_real_gt1 : 1 < q.toReal := by simpa using ENNReal.toReal_strict_mono hq_top hq_gt1
    have hball := (mem_trigPolyLpBall_of_pos_of_ne_top (zero_lt_one.trans hq_gt1) hq_top).mp hT
    have hsum_q_le1 : ∑ k ∈ Q, ‖stdFourierCoeff T k‖ ^ q.toReal ≤ 1 := by
      have hpow_le : ∑ k ∈ Q, ‖stdFourierCoeff T k‖ₑ ^ q.toReal ≤ 1 := by
        have h1 := ENNReal.rpow_le_rpow hball.2 hq_pos.le
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one,
          ENNReal.one_rpow] at h1
        exact h1
      have hne_top : ∀ k ∈ Q, ‖stdFourierCoeff T k‖ₑ ^ q.toReal ≠ ⊤ := fun _ _ ↦
        ENNReal.rpow_ne_top_of_nonneg hq_pos.le eNorm_ne_top
      have htoReal := ENNReal.toReal_mono ENNReal.one_ne_top hpow_le
      rw [ENNReal.toReal_sum hne_top, ENNReal.toReal_one] at htoReal
      refine le_trans (Finset.sum_le_sum fun k _ ↦ ?_) htoReal
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le,
        ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)]
    set q' : ℝ := q.toReal / (q.toReal - 1)
    have hconj : q.toReal.HolderConjugate q' := by
      rw [Real.holderConjugate_iff]
      refine ⟨hq_real_gt1, ?_⟩
      dsimp [q']
      have hne : q.toReal - 1 ≠ 0 := sub_ne_zero.mpr hq_real_gt1.ne'
      field_simp [hq_pos.ne', hne]
      ring
    have hhol := Real.inner_le_Lp_mul_Lq Q (fun k ↦ ‖stdFourierCoeff T k‖) (fun _ ↦ (1 : ℝ)) hconj
    simp only [mul_one, abs_of_nonneg (norm_nonneg _), abs_of_nonneg zero_le_one,
      Real.one_rpow, Finset.sum_const, nsmul_eq_mul] at hhol
    have hfirst_le1 : (∑ k ∈ Q, ‖stdFourierCoeff T k‖ ^ q.toReal) ^ (1 / q.toReal) ≤ 1 :=
      Real.rpow_le_one (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        hsum_q_le1 (by positivity)
    have hsecond_eq : (Q.card : ℝ) ^ (1 / q') = N ^ (1 - (1 / q).toReal) := by
      rw [hN_eq]
      congr 1
      have hinv := hconj.inv_add_inv_eq_one
      have hqinv : (1 / q).toReal = q.toReal⁻¹ := by
        rw [ENNReal.toReal_div, ENNReal.toReal_one, one_div]
      rw [one_div, hqinv]
      linarith
    calc ∑ k ∈ Q, ‖stdFourierCoeff T k‖
        ≤ (∑ k ∈ Q, ‖stdFourierCoeff T k‖ ^ q.toReal) ^ (1 / q.toReal) *
            (Q.card : ℝ) ^ (1 / q') := hhol
      _ ≤ 1 * N ^ (1 - (1 / q).toReal) := by
          rw [hsecond_eq]
          exact mul_le_mul_of_nonneg_right hfirst_le1 (Real.rpow_nonneg hN_pos.le _)
      _ = N ^ (1 - (1 / q).toReal) := one_mul _

private theorem convexOn_norm_pow_two_mul (r : ℕ) :
    ConvexOn ℝ Set.univ (fun z : ℂ ↦ ‖z‖ ^ (2 * r)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h1 : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
    calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = a * ‖x‖ + b * ‖y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have h2 : (a * ‖x‖ + b * ‖y‖) ^ (2 * r) ≤ a * ‖x‖ ^ (2 * r) + b * ‖y‖ ^ (2 * r) :=
    (convexOn_pow (2 * r) (𝕜 := ℝ)).2 (norm_nonneg x) (norm_nonneg y) ha hb hab
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 (2 * r)).trans h2

private theorem weighted_prod_symm_rademacher_moment_le {ι : Type*} [Fintype ι]
    (p : ι → ℝ) (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : ι, p i = 1)
    (g : ι → ℂ) {B : ℝ} (_hB : 0 ≤ B) (hg_bound : ∀ i, ‖g i‖ ≤ B)
    (μ : ℂ) (hμ : ∑ i : ι, (p i : ℂ) * g i = μ) (m r : ℕ) (hr : 1 ≤ r) :
    ∑ ω : Fin m → ι, (∏ j : Fin m, p (ω j)) * ‖∑ j : Fin m, (g (ω j) - μ)‖ ^ (2 * r) ≤
      (4 * (2 * (r : ℝ) - 1) * (m : ℝ) * B ^ 2) ^ r := by
  classical
  let W : (Fin m → ι) → ℝ := fun ω ↦ ∏ j : Fin m, p (ω j)
  have hW_nn : ∀ ω, 0 ≤ W ω := fun ω ↦ Finset.prod_nonneg fun j _ ↦ hp_nn (ω j)
  have hW_sum : ∑ ω : Fin m → ι, W ω = 1 := by
    dsimp [W]; rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun _ _ ↦ hp_sum
  have hW_eval : ∀ (j : Fin m) (i : ι), (∑ ω : Fin m → ι with ω j = i, W ω) = p i := by
    intro j i
    have hprod_split : ∀ ω : Fin m → ι, ω j = i →
        W ω = p i * ∏ l : {l : Fin m // l ≠ j}, p (ω l.1) := by
      intro ω hω; dsimp [W]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), hω]; congr 1
      refine Finset.prod_bij (fun l hl ↦ (⟨l, (Finset.mem_erase.mp hl).1⟩ : {l : Fin m // l ≠ j}))
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun ⟨l, hlj⟩ _ ↦ ⟨l, Finset.mem_erase.mpr ⟨hlj, Finset.mem_univ l⟩, rfl⟩) (fun _ _ ↦ rfl)
    calc ∑ ω : Fin m → ι with ω j = i, W ω
        = ∑ ω : Fin m → ι with ω j = i, p i * ∏ l : {l : Fin m // l ≠ j}, p (ω l.1) :=
          Finset.sum_congr rfl fun ω hω ↦ hprod_split ω (Finset.mem_filter.mp hω).2
      _ = p i * ∑ ω : Fin m → ι with ω j = i, ∏ l : {l : Fin m // l ≠ j}, p (ω l.1) := by
          rw [← Finset.mul_sum]
      _ = p i * ∑ ψ : {l : Fin m // l ≠ j} → ι, ∏ l : {l : Fin m // l ≠ j}, p (ψ l) := by
          congr 1
          refine Finset.sum_bij (fun ω _ ↦ fun l ↦ ω l.1) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
          · intro ω₁ hω₁ ω₂ hω₂ heq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω₁ hω₂
            ext l; by_cases hlj : l = j
            · subst hlj; exact hω₁.trans hω₂.symm
            · exact congrFun heq ⟨l, hlj⟩
          · intro ψ _
            refine ⟨fun l ↦ if h : l = j then i else ψ ⟨l, h⟩, ?_, ?_⟩
            · simp
            · ext ⟨l, hlj⟩; simp [hlj]
          · intro _ _; rfl
      _ = p i * 1 := by
          congr 1; rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun _ _ ↦ hp_sum
      _ = p i := mul_one _
  have havg_g : ∀ j : Fin m, ∑ ω' : Fin m → ι, (W ω' : ℂ) * g (ω' j) = μ := by
    intro j
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun ω' : Fin m → ι ↦ ω' j)
      (t := (Finset.univ : Finset ι)) (fun _ _ ↦ Finset.mem_univ _), ← hμ]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hterm : ∑ x ∈ Finset.univ with x j = i, (W x : ℂ) * g (x j) =
        (∑ x ∈ Finset.univ with x j = i, (W x : ℂ)) * g i := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
    rw [hterm, ← Complex.ofReal_sum]; congr 1; exact_mod_cast hW_eval j i
  have havg_diff : ∀ ω : Fin m → ι,
      ∑ ω' : Fin m → ι, W ω' • (∑ j : Fin m, (g (ω j) - g (ω' j))) =
        ∑ j : Fin m, (g (ω j) - μ) := by
    intro ω
    simp_rw [Complex.real_smul, Finset.mul_sum, mul_sub]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum, hW_sum,
      Complex.ofReal_one, one_mul, havg_g j]
  have hjensen : ∀ ω : Fin m → ι, ‖∑ j : Fin m, (g (ω j) - μ)‖ ^ (2 * r) ≤
        ∑ ω' : Fin m → ι, W ω' * ‖∑ j : Fin m, (g (ω j) - g (ω' j))‖ ^ (2 * r) := by
    intro ω
    have hconv := (convexOn_norm_pow_two_mul r).map_sum_le
      (t := (Finset.univ : Finset (Fin m → ι))) (w := W)
      (p := fun ω' ↦ ∑ j : Fin m, (g (ω j) - g (ω' j)))
      (fun ω' _ ↦ hW_nn ω') hW_sum (fun _ _ ↦ Set.mem_univ _)
    rw [havg_diff ω] at hconv; simpa [smul_eq_mul] using hconv
  have hsymm : ∀ ε : Fin m → ℤˣ,
      ∑ q : (Fin m → ι) × (Fin m → ι),
        W q.1 * W q.2 * ‖∑ j : Fin m, (g (q.1 j) - g (q.2 j))‖ ^ (2 * r) =
      ∑ q : (Fin m → ι) × (Fin m → ι),
        W q.1 * W q.2 * ‖∑ j : Fin m, ε j • (g (q.1 j) - g (q.2 j))‖ ^ (2 * r) := by
    intro ε
    let swap : (Fin m → ι) × (Fin m → ι) → (Fin m → ι) × (Fin m → ι) := fun q ↦
      (fun j ↦ if ε j = 1 then q.1 j else q.2 j, fun j ↦ if ε j = 1 then q.2 j else q.1 j)
    have hswap_inv : ∀ q, swap (swap q) = q := by
      intro ⟨ω₁, ω₂⟩
      ext j <;> dsimp [swap] <;> split_ifs <;> rfl
    refine Fintype.sum_bijective swap ⟨fun a b h ↦ by rw [← hswap_inv a, ← hswap_inv b, h],
      fun b ↦ ⟨swap b, hswap_inv b⟩⟩ _ _ fun ⟨ω₁, ω₂⟩ ↦ ?_
    have hW_swap : W (swap (ω₁, ω₂)).1 * W (swap (ω₁, ω₂)).2 = W ω₁ * W ω₂ := by
      dsimp [swap, W]; rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ by split_ifs <;> ring
    have hterm_swap : ∑ j : Fin m, (g (ω₁ j) - g (ω₂ j)) =
        ∑ j : Fin m, ε j • (g ((swap (ω₁, ω₂)).1 j) - g ((swap (ω₁, ω₂)).2 j)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp [swap]
      rcases Int.units_eq_one_or (ε j) with h | h
      · simp [h]
      · simp [h, Units.smul_def, neg_sub]
    dsimp only; rw [hW_swap, hterm_swap]
  have hrad_bound : ∀ q : (Fin m → ι) × (Fin m → ι),
      (𝔼 ε : Fin m → ℤˣ, ‖∑ j : Fin m, ε j • (g (q.1 j) - g (q.2 j))‖ ^ (2 * r)) ≤
        (4 * (2 * (r : ℝ) - 1) * (m : ℝ) * B ^ 2) ^ r := by
    intro ⟨ω₁, ω₂⟩
    let y : Fin m → ℂ := fun j ↦ g (ω₁ j) - g (ω₂ j)
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2r_pos : (0 : ℝ) < (2 * r : ℕ) := Nat.cast_pos.mpr (by omega)
    have hkh := PaperLib.BanachLocalTheory.rademacherMoment_two_mul_le hr y
    have hexp_sq : ∀ (n : ℕ) (z : Fin n → ℂ),
        (𝔼 ε : Fin n → ℤˣ, ‖∑ j : Fin n, ε j • z j‖ ^ 2) = ∑ j : Fin n, ‖z j‖ ^ 2 := by
      intro n
      induction n with
      | zero => intro z; simp
      | succ n ih =>
        intro z
        rw [TauCeti.expect_fin_succ_units z (fun w : ℂ ↦ ‖w‖ ^ 2)]
        have hpar : ∀ ε : Fin n → ℤˣ,
            (‖(∑ j : Fin n, ε j • z j.succ) + z 0‖ ^ 2 +
              ‖(∑ j : Fin n, ε j • z j.succ) - z 0‖ ^ 2) / 2 =
            ‖∑ j : Fin n, ε j • z j.succ‖ ^ 2 + ‖z 0‖ ^ 2 := fun ε ↦ by
          have h1 := norm_add_sq_real (∑ j : Fin n, ε j • z j.succ) (z 0)
          have h2 := norm_sub_sq_real (∑ j : Fin n, ε j • z j.succ) (z 0)
          linarith
        rw [Finset.expect_congr rfl fun ε _ ↦ hpar ε, Finset.expect_add_distrib]
        have hconst : (𝔼 _ε : Fin n → ℤˣ, ‖z 0‖ ^ 2) = ‖z 0‖ ^ 2 := by simp
        rw [hconst, ih (fun j ↦ z j.succ), Fin.sum_univ_succ]; ring
    have hsec : TauCeti.rademacherSecondMoment y ^ 2 ≤ 4 * (m : ℝ) * B ^ 2 := by
      rw [TauCeti.rademacherSecondMoment_def,
        Real.sq_sqrt (Finset.expect_nonneg fun _ _ ↦ sq_nonneg _), hexp_sq m y]
      calc ∑ j : Fin m, ‖y j‖ ^ 2
          ≤ ∑ _j : Fin m, (2 * B) ^ 2 := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hnorm_y : ‖y j‖ ≤ 2 * B := by
              calc ‖g (ω₁ j) - g (ω₂ j)‖ ≤ ‖g (ω₁ j)‖ + ‖g (ω₂ j)‖ := norm_sub_le _ _
                _ ≤ B + B := add_le_add (hg_bound _) (hg_bound _)
                _ = 2 * B := by ring
            exact pow_le_pow_left₀ (norm_nonneg _) hnorm_y 2
        _ = (m : ℝ) * (2 * B) ^ 2 := by simp
        _ = 4 * (m : ℝ) * B ^ 2 := by ring
    have h2r1_nn : (0 : ℝ) ≤ 2 * (r : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      linarith
    have hr_def : TauCeti.rademacherMomentKhintchine (2 * (r : ℝ)) y =
        (𝔼 ε : Fin m → ℤˣ, ‖∑ j : Fin m, ε j • y j‖ ^ (2 * r)) ^ (1 / ((2 * r : ℕ) : ℝ)) := by
      rw [TauCeti.rademacherMoment_def_khintchine, one_div, Nat.cast_mul, Nat.cast_ofNat]
      simp_rw [← Real.rpow_natCast, Nat.cast_mul, Nat.cast_ofNat]
    have hkh' : ((𝔼 ε : Fin m → ℤˣ, ‖∑ j : Fin m, ε j • y j‖ ^ (2 * r)) ^
        (1 / ((2 * r : ℕ) : ℝ))) ^ (2 * r) ≤
        ((2 * (r : ℝ) - 1) * TauCeti.rademacherSecondMoment y ^ 2) ^ r := by
      rw [← hr_def]
      calc TauCeti.rademacherMomentKhintchine (2 * (r : ℝ)) y ^ (2 * r)
          ≤ (Real.sqrt (2 * (r : ℝ) - 1) * TauCeti.rademacherSecondMoment y) ^ (2 * r) :=
            pow_le_pow_left₀ (TauCeti.rademacherMoment_nonneg_khintchine _ _) hkh (2 * r)
        _ = (Real.sqrt (2 * (r : ℝ) - 1) ^ 2) ^ r * (TauCeti.rademacherSecondMoment y ^ 2) ^ r := by
            rw [mul_pow, pow_mul, pow_mul]
        _ = ((2 * (r : ℝ) - 1) * TauCeti.rademacherSecondMoment y ^ 2) ^ r := by
            rw [Real.sq_sqrt h2r1_nn, ← mul_pow]
    have hleft : ((𝔼 ε : Fin m → ℤˣ, ‖∑ j : Fin m, ε j • y j‖ ^ (2 * r)) ^
        (1 / ((2 * r : ℕ) : ℝ))) ^ (2 * r) =
        𝔼 ε : Fin m → ℤˣ, ‖∑ j : Fin m, ε j • y j‖ ^ (2 * r) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Finset.expect_nonneg fun _ _ ↦
        pow_nonneg (norm_nonneg _) _), one_div_mul_cancel h2r_pos.ne', Real.rpow_one]
    rw [hleft] at hkh'
    refine hkh'.trans (pow_le_pow_left₀ (mul_nonneg h2r1_nn (sq_nonneg _)) ?_ r)
    calc (2 * (r : ℝ) - 1) * TauCeti.rademacherSecondMoment y ^ 2
        ≤ (2 * (r : ℝ) - 1) * (4 * (m : ℝ) * B ^ 2) :=
          mul_le_mul_of_nonneg_left hsec h2r1_nn
      _ = 4 * (2 * (r : ℝ) - 1) * (m : ℝ) * B ^ 2 := by ring
  calc ∑ ω : Fin m → ι, W ω * ‖∑ j : Fin m, (g (ω j) - μ)‖ ^ (2 * r)
      ≤ ∑ ω : Fin m → ι, W ω *
          ∑ ω' : Fin m → ι, W ω' * ‖∑ j : Fin m, (g (ω j) - g (ω' j))‖ ^ (2 * r) :=
        Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (hjensen ω) (hW_nn ω)
    _ = ∑ q : (Fin m → ι) × (Fin m → ι),
          W q.1 * W q.2 * ‖∑ j : Fin m, (g (q.1 j) - g (q.2 j))‖ ^ (2 * r) := by
        simp_rw [Finset.mul_sum, ← mul_assoc]
        exact (Fintype.sum_prod_type (fun q : (Fin m → ι) × (Fin m → ι) ↦
          W q.1 * W q.2 * ‖∑ j : Fin m, (g (q.1 j) - g (q.2 j))‖ ^ (2 * r))).symm
    _ = 𝔼 ε : Fin m → ℤˣ, ∑ q : (Fin m → ι) × (Fin m → ι),
          W q.1 * W q.2 * ‖∑ j : Fin m, ε j • (g (q.1 j) - g (q.2 j))‖ ^ (2 * r) := by
        rw [Finset.expect_congr rfl fun ε _ ↦ (hsymm ε).symm, Finset.expect_const]
        simp
    _ = ∑ q : (Fin m → ι) × (Fin m → ι), W q.1 * W q.2 *
          𝔼 ε : Fin m → ℤˣ, ‖∑ j : Fin m, ε j • (g (q.1 j) - g (q.2 j))‖ ^ (2 * r) := by
        rw [Finset.expect_sum_comm]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [Finset.mul_expect]
    _ ≤ ∑ q : (Fin m → ι) × (Fin m → ι),
          W q.1 * W q.2 * (4 * (2 * (r : ℝ) - 1) * (m : ℝ) * B ^ 2) ^ r :=
        Finset.sum_le_sum fun q _ ↦
          mul_le_mul_of_nonneg_left (hrad_bound q) (mul_nonneg (hW_nn q.1) (hW_nn q.2))
    _ = (4 * (2 * (r : ℝ) - 1) * (m : ℝ) * B ^ 2) ^ r := by
        rw [← Finset.sum_mul, Fintype.sum_prod_type]
        simp_rw [← Finset.mul_sum]
        have hW1 : ∑ ω : Fin m → ι, W ω = 1 := hW_sum
        rw [← Finset.sum_mul, hW1, one_mul, one_mul]

private theorem exists_empirical_trigPoly_eLpNorm_even_le {d n m r : ℕ}
    (hm₁ : 1 ≤ m) (hr : 1 ≤ r) {T : EuclideanSpace ℝ (Fin d) → ℂ}
    (hT : T ∈ trigPolySpace d n) :
    ∃ (γ : Finset (Fin d → ℤ)) (c : ↥γ → ℂ),
      γ.card ≤ m ∧
      (fun x ↦ ∑ k : ↥γ, c k * stdTrigMonomial k.1 x) ∈ trigPolySpace d n ∧
      eLpNorm (fun x ↦ T x - ∑ k : ↥γ, c k * stdTrigMonomial k.1 x) (2 * r : ℕ)
          (stdTorusMeasure d) ≤
        ENNReal.ofReal (2 * Real.sqrt (2 * (r : ℝ) - 1) * (m : ℝ) ^ (-(1 / 2 : ℝ)) *
          ∑ k ∈ trigPolyCube d n, ‖stdFourierCoeff T k‖) := by
  classical
  set Q := trigPolyCube d n
  set S₁ : ℝ := ∑ k ∈ Q, ‖stdFourierCoeff T k‖
  have hS₁_nn : 0 ≤ S₁ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2r_pos : (0 : ℝ) < (2 * r : ℕ) := Nat.cast_pos.mpr (by omega)
  rcases eq_or_lt_of_le hS₁_nn with hS₁_zero | hS₁_pos
  · have hc0 : ∀ k ∈ Q, stdFourierCoeff T k = 0 := by
      have h := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ norm_nonneg _).mp hS₁_zero.symm
      exact fun k hk ↦ norm_eq_zero.mp (h k hk)
    have hT0 : T = 0 := by
      rw [trigPolySpace_eq_fourier_sum hT]
      ext x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      exact Finset.sum_eq_zero fun k hk ↦ by simp [hc0 k hk]
    refine ⟨∅, fun _ ↦ 0, Nat.zero_le m, ⟨fun _ ↦ 0, by ext; simp⟩, by simp [hT0]⟩
  · let p : ↥Q → ℝ := fun k ↦ ‖stdFourierCoeff T k.1‖ / S₁
    let u : ↥Q → ℂ := fun k ↦
      if stdFourierCoeff T k.1 = 0 then 0
      else ((S₁ : ℂ) / (‖stdFourierCoeff T k.1‖ : ℂ)) * stdFourierCoeff T k.1
    have hp_nn : ∀ k : ↥Q, 0 ≤ p k := fun k ↦ div_nonneg (norm_nonneg _) hS₁_pos.le
    have hp_sum : ∑ k : ↥Q, p k = 1 := by
      dsimp only [p]
      rw [← Finset.sum_div, Finset.sum_coe_sort Q (fun k ↦ ‖stdFourierCoeff T k‖)]
      exact div_self hS₁_pos.ne'
    have hu_bound : ∀ k : ↥Q, ‖u k‖ ≤ S₁ := by
      intro k; dsimp only [u]
      split_ifs with hc
      · simp [hS₁_pos.le]
      · have hnorm_ne : ‖stdFourierCoeff T k.1‖ ≠ 0 := norm_ne_zero_iff.mpr hc
        rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg hS₁_pos.le, Real.norm_of_nonneg (norm_nonneg _),
          div_mul_cancel₀ _ hnorm_ne]
    have hpu : ∀ k : ↥Q, (p k : ℂ) * u k = stdFourierCoeff T k.1 := by
      intro k; dsimp only [p, u]
      split_ifs with hc
      · simp [hc]
      · have hnorm_ne : (‖stdFourierCoeff T k.1‖ : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc)
        have hS₁_ne : (S₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hS₁_pos.ne'
        push_cast; field_simp [hnorm_ne, hS₁_ne]
    let W : (Fin m → ↥Q) → ℝ := fun ω ↦ ∏ j : Fin m, p (ω j)
    have hW_nn : ∀ ω, 0 ≤ W ω := fun ω ↦ Finset.prod_nonneg fun j _ ↦ hp_nn (ω j)
    have hW_sum : ∑ ω : Fin m → ↥Q, W ω = 1 := by
      dsimp only [W]; rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun _ _ ↦ hp_sum
    let Pω : (Fin m → ↥Q) → EuclideanSpace ℝ (Fin d) → ℂ := fun ω x ↦
      ((m : ℂ)⁻¹) * ∑ j : Fin m, u (ω j) * stdTrigMonomial (ω j).1 x
    have hpt_moment : ∀ x : EuclideanSpace ℝ (Fin d),
        ∑ ω : Fin m → ↥Q, W ω * ‖T x - Pω ω x‖ ^ (2 * r) ≤
          (4 * (2 * (r : ℝ) - 1) * S₁ ^ 2 / (m : ℝ)) ^ r := by
      intro x
      let g : ↥Q → ℂ := fun k ↦ u k * stdTrigMonomial k.1 x
      have hg_bound : ∀ k : ↥Q, ‖g k‖ ≤ S₁ := fun k ↦ by
        dsimp only [g]; rw [norm_mul, norm_stdTrigMonomial, mul_one]; exact hu_bound k
      have hμ : ∑ k : ↥Q, (p k : ℂ) * g k = T x := by
        have h1 : ∑ k : ↥Q, (p k : ℂ) * g k =
            ∑ k : ↥Q, stdFourierCoeff T k.1 * stdTrigMonomial k.1 x :=
          Finset.sum_congr rfl fun k _ ↦ by dsimp only [g]; rw [← mul_assoc, hpu k]
        rw [h1, Finset.sum_coe_sort Q (fun k ↦ stdFourierCoeff T k * stdTrigMonomial k x)]
        conv_rhs => rw [trigPolySpace_eq_fourier_sum hT]
        simp [Q, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have hmom := weighted_prod_symm_rademacher_moment_le p hp_nn hp_sum g hS₁_pos.le
        hg_bound (T x) hμ m r hr
      have hm_c_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hdiff_eq : ∀ ω : Fin m → ↥Q,
          ‖T x - Pω ω x‖ ^ (2 * r) =
            ((m : ℝ)⁻¹) ^ (2 * r) * ‖∑ j : Fin m, (g (ω j) - T x)‖ ^ (2 * r) := by
        intro ω
        have hsub : T x - Pω ω x = -((m : ℂ)⁻¹ * ∑ j : Fin m, (g (ω j) - T x)) := by
          dsimp only [Pω, g]
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_sub]
          field_simp [hm_c_ne]; ring
        rw [hsub, norm_neg, norm_mul, norm_inv, Complex.norm_natCast, mul_pow]
      simp_rw [hdiff_eq, ← mul_assoc, mul_comm (W _) (((m : ℝ)⁻¹) ^ (2 * r)), mul_assoc,
        ← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left hmom (by positivity)).trans_eq ?_
      rw [pow_mul, ← mul_pow]; congr 1
      rw [inv_pow]
      have hm0 : (m : ℝ) ≠ 0 := hm_pos.ne'
      field_simp [hm0]
    let M : ℝ := (4 * (2 * (r : ℝ) - 1) * S₁ ^ 2 / (m : ℝ)) ^ r
    have hcont_diff : ∀ ω : Fin m → ↥Q, Continuous fun x ↦ T x - Pω ω x := by
      intro ω
      have hT_cont : Continuous T := by
        rw [trigPolySpace_eq_fourier_sum hT]
        have h1 : (∑ k ∈ trigPolyCube d n, stdFourierCoeff T k • stdTrigMonomial k) =
            fun x ↦ ∑ k ∈ trigPolyCube d n, stdFourierCoeff T k * stdTrigMonomial k x := by
          ext x; simp [Finset.sum_apply, smul_eq_mul]
        rw [h1]
        exact continuous_trig_sum (trigPolyCube d n) (stdFourierCoeff T) (fun k ↦ k)
      exact hT_cont.sub (continuous_const.mul
        (continuous_trig_sum Finset.univ (fun j ↦ u (ω j)) (fun j ↦ (ω j).1)))
    have hint_ω : ∀ ω : Fin m → ↥Q,
        Integrable (fun x ↦ ‖T x - Pω ω x‖ ^ (2 * r)) (stdTorusMeasure d) := by
      intro ω
      refine Integrable.of_bound ((hcont_diff ω).norm.pow (2 * r)).aestronglyMeasurable
        ((2 * S₁) ^ (2 * r)) (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ (2 * r)
      have hT_le : ‖T x‖ ≤ S₁ := by
        rw [trigPolySpace_eq_fourier_sum hT, Finset.sum_apply]
        calc ‖∑ k ∈ Q, (stdFourierCoeff T k • stdTrigMonomial k) x‖
            ≤ ∑ k ∈ Q, ‖(stdFourierCoeff T k • stdTrigMonomial k) x‖ := norm_sum_le _ _
          _ = S₁ := by simp [S₁]
      have hP_le : ‖Pω ω x‖ ≤ S₁ := by
        dsimp only [Pω]; rw [norm_mul, norm_inv, Complex.norm_natCast]
        calc (m : ℝ)⁻¹ * ‖∑ j : Fin m, u (ω j) * stdTrigMonomial (ω j).1 x‖
            ≤ (m : ℝ)⁻¹ * ∑ j : Fin m, ‖u (ω j) * stdTrigMonomial (ω j).1 x‖ :=
              mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
          _ ≤ (m : ℝ)⁻¹ * ∑ _j : Fin m, S₁ :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ by
                rw [norm_mul, norm_stdTrigMonomial, mul_one]; exact hu_bound (ω j)) (by positivity)
          _ = S₁ := by simp; field_simp [hm_pos.ne']
      calc ‖T x - Pω ω x‖ ≤ ‖T x‖ + ‖Pω ω x‖ := norm_sub_le _ _
        _ ≤ S₁ + S₁ := add_le_add hT_le hP_le
        _ = 2 * S₁ := by ring
    have hsum_int_le : ∑ ω : Fin m → ↥Q,
        W ω * ∫ x, ‖T x - Pω ω x‖ ^ (2 * r) ∂(stdTorusMeasure d) ≤ M := by
      have hint_sum : ∀ s : Finset (Fin m → ↥Q),
          Integrable (fun x ↦ ∑ ω ∈ s, W ω * ‖T x - Pω ω x‖ ^ (2 * r))
            (stdTorusMeasure d) := by
        intro s; induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          exact (((hint_ω a).const_mul (W a)).add ih).congr
            (ae_of_all _ fun x ↦ by simp [Finset.sum_insert ha])
      have hlin : ∑ ω : Fin m → ↥Q,
          W ω * ∫ x, ‖T x - Pω ω x‖ ^ (2 * r) ∂(stdTorusMeasure d) =
          ∫ x, (∑ ω : Fin m → ↥Q, W ω * ‖T x - Pω ω x‖ ^ (2 * r)) ∂(stdTorusMeasure d) := by
        rw [integral_finsetSum _ fun ω _ ↦ (hint_ω ω).const_mul (W ω)]
        exact Finset.sum_congr rfl fun ω _ ↦ (integral_const_mul _ _).symm
      rw [hlin]
      calc ∫ x, (∑ ω : Fin m → ↥Q, W ω * ‖T x - Pω ω x‖ ^ (2 * r)) ∂(stdTorusMeasure d)
          ≤ ∫ _x : EuclideanSpace ℝ (Fin d), M ∂(stdTorusMeasure d) :=
            integral_mono (hint_sum Finset.univ) (integrable_const M) hpt_moment
        _ = M := by simp
    let Ω_pos : Finset (Fin m → ↥Q) := Finset.univ.filter fun ω ↦ 0 < W ω
    have hΩ_sum : ∑ ω ∈ Ω_pos, W ω = 1 := by
      rw [Finset.sum_filter_of_ne fun ω _ hne ↦ lt_of_le_of_ne (hW_nn ω) (Ne.symm hne), hW_sum]
    have hΩ_ne : Ω_pos.Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty; simp [hempty] at hΩ_sum
    have hex_ω₀ : ∃ ω₀ ∈ Ω_pos,
        ∫ x, ‖T x - Pω ω₀ x‖ ^ (2 * r) ∂(stdTorusMeasure d) ≤ M := by
      by_contra hno; push Not at hno
      have hstrict : ∑ ω ∈ Ω_pos, W ω * M <
          ∑ ω ∈ Ω_pos, W ω * ∫ x, ‖T x - Pω ω x‖ ^ (2 * r) ∂(stdTorusMeasure d) :=
        Finset.sum_lt_sum_of_nonempty hΩ_ne fun ω hω ↦
          mul_lt_mul_of_pos_left (hno ω hω) (Finset.mem_filter.mp hω).2
      have hleft_M : ∑ ω ∈ Ω_pos, W ω * M = M := by rw [← Finset.sum_mul, hΩ_sum, one_mul]
      have hsub_sum : ∑ ω ∈ Ω_pos, W ω * ∫ x, ‖T x - Pω ω x‖ ^ (2 * r) ∂(stdTorusMeasure d) ≤
          ∑ ω : Fin m → ↥Q, W ω * ∫ x, ‖T x - Pω ω x‖ ^ (2 * r) ∂(stdTorusMeasure d) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun ω _ _ ↦
          mul_nonneg (hW_nn ω) (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) _)
      linarith
    obtain ⟨ω₀, _, hω₀_le⟩ := hex_ω₀
    let γ : Finset (Fin d → ℤ) := Finset.univ.image fun j : Fin m ↦ (ω₀ j).1
    have hγ_card : γ.card ≤ m := Finset.card_image_le.trans_eq (by simp)
    let c : ↥γ → ℂ := fun k ↦ ∑ j : Fin m with (ω₀ j).1 = k.1, ((m : ℂ)⁻¹) * u (ω₀ j)
    have hP_eq : ∀ x, Pω ω₀ x = ∑ k : ↥γ, c k * stdTrigMonomial k.1 x := by
      intro x; dsimp only [Pω, c]
      rw [Finset.mul_sum, Finset.sum_coe_sort γ (fun k ↦
        (∑ j : Fin m with (ω₀ j).1 = k, ((m : ℂ)⁻¹) * u (ω₀ j)) * stdTrigMonomial k x)]
      simp_rw [Finset.sum_mul, mul_assoc]
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
        (g := fun j : Fin m ↦ (ω₀ j).1) (t := γ)
        (fun j _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ j))
        (fun j ↦ ((m : ℂ)⁻¹) * (u (ω₀ j) * stdTrigMonomial (ω₀ j).1 x))]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
      rw [(Finset.mem_filter.mp hj).2]
    have hsub_cube : γ ⊆ Q := fun k hk ↦ by
      rcases Finset.mem_image.mp hk with ⟨j, _, rfl⟩; exact (ω₀ j).2
    refine ⟨γ, c, hγ_card, sparseTrigSum_mem_trigPolySpace_of_subset hsub_cube c, ?_⟩
    have hfun_eq : (fun x ↦ T x - ∑ k : ↥γ, c k * stdTrigMonomial k.1 x) =
        fun x ↦ T x - Pω ω₀ x := funext fun x ↦ by rw [hP_eq x]
    rw [hfun_eq]
    have h2r_ne0 : ((2 * r : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2r_netop : ((2 * r : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
    have h2r_toReal : ((2 * r : ℕ) : ℝ≥0∞).toReal = (2 * r : ℝ) := by
      rw [ENNReal.toReal_natCast, Nat.cast_mul, Nat.cast_ofNat]
    rw [eLpNorm_eq_eLpNorm' h2r_ne0 h2r_netop (hcont_diff ω₀).aestronglyMeasurable, eLpNorm',
      h2r_toReal]
    have hlin : ∫⁻ x, ‖T x - Pω ω₀ x‖ₑ ^ (2 * r : ℝ) ∂(stdTorusMeasure d) =
        ENNReal.ofReal (∫ x, ‖T x - Pω ω₀ x‖ ^ (2 * r) ∂(stdTorusMeasure d)) := by
      rw [ofReal_integral_eq_lintegral_ofReal (hint_ω ω₀)
        (ae_of_all _ fun _ ↦ pow_nonneg (norm_nonneg _) _)]
      refine lintegral_congr fun x ↦ ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity)]; norm_cast
    rw [hlin, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) _)
      (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (∫ x, ‖T x - Pω ω₀ x‖ ^ (2 * r) ∂(stdTorusMeasure d)) ^ (1 / (2 * (r : ℝ)))
        ≤ M ^ (1 / (2 * (r : ℝ))) :=
          Real.rpow_le_rpow (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) _)
            hω₀_le (by positivity)
      _ = 2 * Real.sqrt (2 * (r : ℝ) - 1) * (m : ℝ) ^ (-(1 / 2 : ℝ)) * S₁ := by
          dsimp [M]
          have h2r1_nn : (0 : ℝ) ≤ 2 * (r : ℝ) - 1 := by
            have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
            linarith
          have hbase_nn : 0 ≤ 4 * (2 * (r : ℝ) - 1) * S₁ ^ 2 / (m : ℝ) :=
            div_nonneg (mul_nonneg (mul_nonneg (by norm_num) h2r1_nn) (sq_nonneg _)) hm_pos.le
          have h4_eq : Real.sqrt 4 = 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          have hm_sqrt : (Real.sqrt (m : ℝ))⁻¹ = (m : ℝ) ^ (-(1 / 2 : ℝ)) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hm_pos.le]
          rw [← Real.rpow_natCast _ r, ← Real.rpow_mul hbase_nn,
            show (r : ℝ) * (1 / (2 * (r : ℝ))) = 1 / 2 by field_simp [hr_pos.ne'],
            ← Real.sqrt_eq_rpow, div_eq_mul_inv,
            Real.sqrt_mul (mul_nonneg (mul_nonneg (by norm_num) h2r1_nn) (sq_nonneg _)),
            Real.sqrt_mul (mul_nonneg (by norm_num) h2r1_nn), Real.sqrt_mul (by norm_num),
            h4_eq, Real.sqrt_sq hS₁_nn, Real.sqrt_inv, hm_sqrt]
          ring

/-- **Per-polynomial DeVore--Temlyakov $L^\infty$ upper bound.** For $1 \le q \le 2$, $m \ge 1$,
and every trigonometric polynomial $T \in B_q^n$,
$$E_m(T)_{L^\infty(\mathbb{T}^d)} \le 2 \cdot 3^{d+1} \sqrt{1 + d \log(2n + 1)} \, m^{-1/2}
  (2n + 1)^{d(1 - 1/q)}.$$ -/
theorem bestNTermTrigError_top_le_of_mem_trigPolyLpBall {d n m : ℕ} {q : ℝ≥0∞}
    (hq₁ : 1 ≤ q) (hq₂ : q ≤ 2) (hm₁ : 1 ≤ m)
    {T : EuclideanSpace ℝ (Fin d) → ℂ} (hT : T ∈ trigPolyLpBall d n q) :
    bestNTermTrigError ∞ m T ≤
      ENNReal.ofReal (2 * (3 : ℝ) ^ (d + 1) *
        Real.sqrt (1 + (d : ℝ) * Real.log (2 * (n : ℝ) + 1)) *
        (m : ℝ) ^ (-(1 / 2 : ℝ)) *
        ((2 * (n : ℝ) + 1) ^ (d : ℝ)) ^ (1 - (1 / q).toReal)) := by
  have hT_space : T ∈ trigPolySpace d n := hT.1
  set N : ℝ := (2 * (n : ℝ) + 1) ^ (d : ℝ)
  have hN_pos : 0 < N := Real.rpow_pos_of_pos (by positivity) _
  set L : ℝ := (d : ℝ) * Real.log (2 * (n : ℝ) + 1)
  have hlog_nn : 0 ≤ Real.log (2 * (n : ℝ) + 1) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hL_nn : 0 ≤ L := mul_nonneg (Nat.cast_nonneg d) hlog_nn
  set r : ℕ := max 1 ⌈L / 2⌉₊
  have hr : 1 ≤ r := le_max_left 1 _
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2r1_le : 2 * (r : ℝ) - 1 ≤ 1 + L := by
    rcases le_total ⌈L / 2⌉₊ 1 with hle | hge
    · have hr1 : r = 1 := max_eq_left hle
      rw [hr1]; norm_num; linarith
    · have hrc : r = ⌈L / 2⌉₊ := max_eq_right hge
      rw [hrc]
      have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ L / 2)
      linarith
  obtain ⟨γ, c, hγ_card, hP_space, hdiff_even⟩ :=
    exists_empirical_trigPoly_eLpNorm_even_le hm₁ hr hT_space
  let P : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ ∑ k : ↥γ, c k * stdTrigMonomial k.1 x
  have hsub_space : T - P ∈ trigPolySpace d n := trigPolySpace_sub hT_space hP_space
  have hp2r_ge1 : (1 : ℝ≥0∞) ≤ ((2 * r : ℕ) : ℝ≥0∞) := by exact_mod_cast (by omega : 1 ≤ 2 * r)
  have h2r_toReal : ((2 * r : ℕ) : ℝ≥0∞).toReal = 2 * (r : ℝ) := by
    rw [ENNReal.toReal_natCast, Nat.cast_mul, Nat.cast_ofNat]
  have hnik_factor :
      (3 : ℝ) ^ d * ((2 * (n : ℝ) + 1) ^ ((d : ℝ) / ((2 * r : ℕ) : ℝ≥0∞).toReal)) ≤
        (3 : ℝ) ^ (d + 1) := by
    rw [ENNReal.toReal_natCast, Nat.cast_mul, Nat.cast_ofNat, pow_succ]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Real.rpow_def_of_pos (by positivity : 0 < 2 * (n : ℝ) + 1)]
    have hexp_le1 : Real.log (2 * (n : ℝ) + 1) * ((d : ℝ) / (2 * (r : ℝ))) ≤ 1 := by
      have hceil_le : L / 2 ≤ (r : ℝ) :=
        (Nat.le_ceil (L / 2)).trans (Nat.cast_le.mpr (le_max_right 1 _))
      have heq : Real.log (2 * (n : ℝ) + 1) * ((d : ℝ) / (2 * (r : ℝ))) = L / (2 * (r : ℝ)) := by
        dsimp [L]; ring
      rw [heq, div_le_one (by positivity)]; linarith
    exact (Real.exp_le_exp.mpr hexp_le1).trans (Real.exp_one_lt_d9.le.trans (by norm_num))
  have hS₁_le := sum_norm_stdFourierCoeff_le_of_mem_trigPolyLpBall hq₁ hq₂ hT
  have hm_rpow_nn : 0 ≤ (m : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg m) _
  have hrad_le : 2 * Real.sqrt (2 * (r : ℝ) - 1) * (m : ℝ) ^ (-(1 / 2 : ℝ)) *
      (∑ k ∈ trigPolyCube d n, ‖stdFourierCoeff T k‖) ≤
      2 * Real.sqrt (1 + L) * (m : ℝ) ^ (-(1 / 2 : ℝ)) * N ^ (1 - (1 / q).toReal) := by
    have hsqrt_le : Real.sqrt (2 * (r : ℝ) - 1) ≤ Real.sqrt (1 + L) := Real.sqrt_le_sqrt h2r1_le
    calc 2 * Real.sqrt (2 * (r : ℝ) - 1) * (m : ℝ) ^ (-(1 / 2 : ℝ)) *
          (∑ k ∈ trigPolyCube d n, ‖stdFourierCoeff T k‖)
        ≤ 2 * Real.sqrt (1 + L) * (m : ℝ) ^ (-(1 / 2 : ℝ)) *
            (∑ k ∈ trigPolyCube d n, ‖stdFourierCoeff T k‖) := by gcongr
      _ ≤ 2 * Real.sqrt (1 + L) * (m : ℝ) ^ (-(1 / 2 : ℝ)) * N ^ (1 - (1 / q).toReal) := by gcongr
  calc bestNTermTrigError ∞ m T
      ≤ eLpNorm (T - P) ∞ (stdTorusMeasure d) := bestNTermTrigError_le ∞ m T γ hγ_card c
    _ ≤ ENNReal.ofReal ((3 : ℝ) ^ d *
          ((2 * (n : ℝ) + 1) ^ ((d : ℝ) / ((2 * r : ℕ) : ℝ≥0∞).toReal))) *
          eLpNorm (T - P) (2 * r : ℕ) (stdTorusMeasure d) :=
        trigPoly_eLpNorm_top_le_nikolskii (d := d) (n := n)
          (by exact_mod_cast (by omega : 1 ≤ 2 * r)) (trigPolySpace_sub hT_space hP_space)
    _ ≤ ENNReal.ofReal ((3 : ℝ) ^ (d + 1)) *
          ENNReal.ofReal (2 * Real.sqrt (1 + L) * (m : ℝ) ^ (-(1 / 2 : ℝ)) *
            N ^ (1 - (1 / q).toReal)) :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal hnik_factor)
          (hdiff_even.trans (ENNReal.ofReal_le_ofReal hrad_le))
    _ = ENNReal.ofReal (2 * (3 : ℝ) ^ (d + 1) * Real.sqrt (1 + L) *
          (m : ℝ) ^ (-(1 / 2 : ℝ)) * N ^ (1 - (1 / q).toReal)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

/-- **DeVore--Temlyakov $L^\infty$ upper bound.** For $1 \le q \le 2$ and $m \ge 1$,
$$\sup_{T \in B_q^n} E_m(T)_{L^\infty(\mathbb{T}^d)} \le 2 \cdot 3^{d+1}
  \sqrt{1 + d \log(2n + 1)} \, m^{-1/2} (2n + 1)^{d(1 - 1/q)}.$$ -/
theorem bestNTermTrigBall_upper_Linfty {d n m : ℕ} {q : ℝ≥0∞}
    (hq₁ : 1 ≤ q) (hq₂ : q ≤ 2) (hm₁ : 1 ≤ m) :
    ⨆ T ∈ trigPolyLpBall d n q, bestNTermTrigError ∞ m T ≤
      ENNReal.ofReal (2 * (3 : ℝ) ^ (d + 1) *
        Real.sqrt (1 + (d : ℝ) * Real.log (2 * (n : ℝ) + 1)) *
        (m : ℝ) ^ (-(1 / 2 : ℝ)) *
        ((2 * (n : ℝ) + 1) ^ (d : ℝ)) ^ (1 - (1 / q).toReal)) :=
  iSup₂_le fun _ hT ↦ bestNTermTrigError_top_le_of_mem_trigPolyLpBall hq₁ hq₂ hm₁ hT

end DeVoreTemlyakovUpper

/-! ### Non-Vacuity Witness for `d = 1, n = 1, m = 1, p = 2, q = 2` -/

section NonVacuityWitness

/-- **Non-vacuity and exact evaluation witness for $d = 1, n = 1, m = 1, p = 2, q = 2$.**
Exhibits $T(x) = 2^{-1/2}(1 + \mathbf{e}(x_0)) \in B_2^1 \subset \mathcal{T}_1(\mathbb{T}^1)$
with $E_1(T)_{L^2(\mathbb{T}^1)} = 2^{-1/2} > 0$. -/
theorem exists_trigPoly_bestNTerm_witness :
    ∃ T ∈ trigPolyLpBall 1 1 2,
      bestNTermTrigError 2 1 T = ENNReal.ofReal (1 / Real.sqrt 2) ∧
      0 < bestNTermTrigError 2 1 T := by
  classical
  let k₀ : Fin 1 → ℤ := fun _ ↦ 0
  let k₁ : Fin 1 → ℤ := fun _ ↦ 1
  have hk01 : k₀ ≠ k₁ := fun h ↦ by simpa [k₀, k₁] using congrFun h 0
  let α : ℝ := 1 / Real.sqrt 2
  have hα_pos : 0 < α := by positivity
  let c₀ : (Fin 1 → ℤ) → ℂ := fun k ↦ if k = k₀ ∨ k = k₁ then (α : ℂ) else 0
  let T : EuclideanSpace ℝ (Fin 1) → ℂ := ∑ k ∈ trigPolyCube 1 1, c₀ k • stdTrigMonomial k
  have hT_space : T ∈ trigPolySpace 1 1 := ⟨c₀, rfl⟩
  have hpair : ({k₀, k₁} : Finset (Fin 1 → ℤ)) ⊆ trigPolyCube 1 1 := by
    intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> simp [mem_trigPolyCube_iff, k₀, k₁]
  have hT_coeff : ∀ j : Fin 1 → ℤ, stdFourierCoeff T j = c₀ j := fun j ↦ by
    rw [stdFourierCoeff_sum_trigMonomial]
    by_cases hj : j ∈ trigPolyCube 1 1
    · simp [hj]
    · have hnot : ¬(j = k₀ ∨ j = k₁) := fun h ↦ hj (hpair (by simpa using h))
      simp [hj, c₀, hnot]
  have hT_ball : T ∈ trigPolyLpBall 1 1 2 := by
    rw [mem_trigPolyLpBall_of_pos_of_ne_top (by norm_num) (by norm_num)]
    refine ⟨hT_space, ?_⟩
    rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num, ← Finset.sum_subset hpair fun k _ hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [hT_coeff, c₀, hk.1, hk.2], Finset.sum_pair hk01, hT_coeff k₀, hT_coeff k₁]
    have hn : ‖(α : ℂ)‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (1 / 2) := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hα_pos.le,
        ENNReal.ofReal_rpow_of_nonneg hα_pos.le (by norm_num)]
      congr 1; simp [α]
    simp only [c₀, true_or, or_true, ↓reduceIte, hn]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have h_upper : bestNTermTrigError 2 1 T ≤ ENNReal.ofReal α := by
    refine (bestNTermTrigError_le 2 1 T {k₀} (by simp) (fun _ ↦ (α : ℂ))).trans ?_
    have hdiff_eq : (fun x ↦ T x - ∑ k : ↥({k₀} : Finset (Fin 1 → ℤ)),
        (α : ℂ) * stdTrigMonomial k.1 x) = (α : ℂ) • stdTrigMonomial k₁ := by
      ext x
      have hT_x : T x = (α : ℂ) * stdTrigMonomial k₀ x + (α : ℂ) * stdTrigMonomial k₁ x := by
        dsimp [T]; rw [Finset.sum_apply, ← Finset.sum_subset hpair fun k _ hk ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          simp [c₀, hk.1, hk.2], Finset.sum_pair hk01]; simp [c₀]
      simp [hT_x]
    rw [hdiff_eq, eLpNorm_const_smul, eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num)
      (continuous_stdTrigMonomial k₁).aestronglyMeasurable, eLpNorm']
    simp [← ofReal_norm, Real.norm_of_nonneg hα_pos.le]
  have h_lower : ENNReal.ofReal α ≤ bestNTermTrigError 2 1 T := by
    rw [bestNTermTrigError_def]
    refine le_iInf fun γ ↦ le_iInf fun hγ ↦ le_iInf fun c ↦ ?_
    let P : EuclideanSpace ℝ (Fin 1) → ℂ := fun x ↦ ∑ k : ↥γ, c k * stdTrigMonomial k.1 x
    obtain ⟨N_P, hP_space⟩ := exists_sparseTrigSum_mem_trigPolySpace γ c
    have hsub_space : T - P ∈ trigPolySpace 1 (max 1 N_P) :=
      trigPolySpace_sub (trigPolySpace_mono (le_max_left 1 N_P) hT_space)
        (trigPolySpace_mono (le_max_right 1 N_P) hP_space)
    have hdiff_mem2 := memLp_of_mem_trigPolySpace hsub_space 2
    have hex_out : ∃ k_out ∈ ({k₀, k₁} : Finset (Fin 1 → ℤ)), k_out ∉ γ := by
      by_contra hno; push Not at hno
      have hc := Finset.card_le_card (fun k hk ↦ hno k hk); rw [Finset.card_pair hk01] at hc; omega
    obtain ⟨k_out, hk_out_pair, hk_out_not_γ⟩ := hex_out
    have hsub_c : ∀ j, stdFourierCoeff (T - P) j =
        c₀ j - if h : j ∈ γ then c ⟨j, h⟩ else 0 := fun j ↦ by
      change stdFourierCoeff (fun x ↦ T x - P x) j = _
      rw [stdFourierCoeff_sub_of_mem_trigPolySpace (trigPolySpace_mono (le_max_left 1 N_P) hT_space)
        (trigPolySpace_mono (le_max_right 1 N_P) hP_space), hT_coeff, stdFourierCoeff_sparseTrigSum]
    change ENNReal.ofReal α ≤ eLpNorm (T - P) 2 (stdTorusMeasure 1)
    rw [← eLpNorm_stdFourierCoeff_two_eq hdiff_mem2, eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num)
        (measurable_of_countable _).aestronglyMeasurable, eLpNorm', lintegral_count,
      show (2 : ℝ≥0∞).toReal = 2 by norm_num]
    have hpow := ENNReal.rpow_le_rpow
      (le_tsum (fun k : Fin 1 → ℤ ↦ ‖stdFourierCoeff (T - P) k‖ₑ ^ (2 : ℝ)) k_out)
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hk_val : stdFourierCoeff (T - P) k_out = (α : ℂ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk_out_pair
      simp [hsub_c k_out, c₀, hk_out_pair, hk_out_not_γ]
    rw [← ENNReal.rpow_mul, mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one,
      hk_val, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hα_pos.le] at hpow
    exact hpow
  exact ⟨T, hT_ball, le_antisymm h_upper h_lower,
    (le_antisymm h_upper h_lower) ▸ ENNReal.ofReal_pos.mpr hα_pos⟩

end NonVacuityWitness

end MeasureTheory

end
