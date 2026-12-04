module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Distribution.SchwartzSpace.DyadicSymbol
import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Distribution.SchwartzSpace.LittlewoodPaley
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Multilinear
import TauCeti.Analysis.Normed.Module.Complexification
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.Analysis.Sobolev.Dilation
import TauCeti.Analysis.Sobolev.Wkp.Density
import TauCeti.Analysis.Sobolev.Wkp.Laplacian
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Deriv
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre

/-!
# Endpoint `Lᵖ` Biharmonic Interpolation and Tanabe Kernel Embeddings

Quantitative endpoint `Lᵖ` interpolation and Tanabe `L¹ → W^{3,p}` kernel embeddings on
finite-dimensional real inner product spaces `E`:

1. **Endpoint `Lᵖ` interpolation (`1 ≤ p ≤ ∞`)** for Laplacian and biharmonic operators on
   Schwartz functions (`exists_eLpNorm_fderiv_le_laplacian{_complex}`,
   `exists_eLpNorm_fderiv_le_rpow_laplacian`,
   `exists_eLpNorm_iteratedFDeriv_three_le_biharmonic{_complex}`,
   `exists_eLpNorm_iteratedFDeriv_three_le_rpow_biharmonic`).
2. **Tanabe `L¹ → W^{3,p}` biharmonic kernel embedding** (`(d - 1) p < d`, `k ≤ 3`):
   `exists_eLpNorm_iteratedFDeriv_le_biharmonic_one{_complex}` on Schwartz functions and
   `exists_eLpNorm_wkp_le_biharmonic_one` on whole-space `W^{4,1}(E)`.
3. **Non-vacuity and sharpness witnesses** (`exists_nontrivial_witness_endpoint_and_tanabe`,
   `tanabe_exponent_sharp_dim_two`).

## Main declarations

- `TauCeti.PDE.exists_eLpNorm_fderiv_le_laplacian_complex`: complex endpoint `Lᵖ` Laplacian
  interpolation `‖Du‖_p ≤ ε ‖Δu‖_p + (C / ε) ‖u‖_p` (`1 ≤ p ≤ ∞`).
- `TauCeti.PDE.exists_eLpNorm_fderiv_le_laplacian`: real endpoint `Lᵖ` Laplacian interpolation.
- `TauCeti.PDE.exists_eLpNorm_fderiv_le_rpow_laplacian`: multiplicative endpoint `Lᵖ` Laplacian
  interpolation `‖Du‖_p ≤ C ‖Δu‖_p^{1/2} ‖u‖_p^{1/2}`.
- `TauCeti.PDE.exists_eLpNorm_iteratedFDeriv_three_le_biharmonic_complex`: complex endpoint `Lᵖ`
  biharmonic third-derivative interpolation `‖D³u‖_p ≤ ε ‖Δ²u‖_p + (C / ε³) ‖u‖_p`.
- `TauCeti.PDE.exists_eLpNorm_iteratedFDeriv_three_le_biharmonic`: real endpoint `Lᵖ` biharmonic
  third-derivative interpolation.
- `TauCeti.PDE.exists_eLpNorm_iteratedFDeriv_three_le_rpow_biharmonic`: multiplicative endpoint
  `Lᵖ` biharmonic interpolation `‖D³u‖_p ≤ C ‖Δ²u‖_p^{3/4} ‖u‖_p^{1/4}`.
- `TauCeti.PDE.exists_eLpNorm_iteratedFDeriv_le_biharmonic_one_complex`: complex Tanabe
  `L¹ → W^{3,p}` biharmonic resolvent embedding (`(d - 1) p < d`, `k ≤ 3`).
- `TauCeti.PDE.exists_eLpNorm_iteratedFDeriv_le_biharmonic_one`: real Tanabe `L¹ → W^{3,p}`
  biharmonic resolvent embedding.
- `TauCeti.PDE.exists_eLpNorm_wkp_le_biharmonic_one`: Tanabe `W^{4,1}(E) → Lᵖ(E)` embedding for
  whole-space Sobolev functions and their first three weak iterated gradients.
- `TauCeti.PDE.exists_nontrivial_witness_endpoint_and_tanabe`: 1D Gaussian non-vacuity witness.
- `TauCeti.PDE.tanabe_exponent_sharp_dim_two`: 2D exponent sharpness witness for `(d - 1) p < d`.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open ContinuousLinearMap Filter FourierTransform InnerProductSpace Laplacian LineDeriv
  MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Convolution Distributions ENNReal FourierTransform Gradient LineDeriv NNReal
  Real RealInnerProductSpace SchwartzMap Topology

/-! ### Littlewood–Paley Multiplier Kernel Bounds (`L¹` and `L^p`) -/

section MultiplierKernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Product rule for bracket symbol bounds of orders `s₁` and `s₂`. -/
private lemma exists_norm_iteratedFDeriv_mul_bracket_le {f g : E → ℝ} {s₁ s₂ : ℝ} (N : ℕ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfb : ∀ k ≤ N, ∃ C, ∀ ξ, ‖iteratedFDeriv ℝ k f ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((s₁ - k) / 2))
    (hgb : ∀ k ≤ N, ∃ C, ∀ ξ, ‖iteratedFDeriv ℝ k g ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((s₂ - k) / 2)) :
    ∀ k ≤ N, ∃ C, ∀ ξ,
      ‖iteratedFDeriv ℝ k (fun x ↦ f x * g x) ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((s₁ + s₂ - k) / 2) := by
  choose! Cf hCf using hfb; choose! Cg hCg using hgb; intro k hk
  refine ⟨∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * max (Cf i) 0 * max (Cg (k - i)) 0,
    fun ξ ↦ (norm_iteratedFDeriv_mul_le hf hg ξ (mod_cast le_top)).trans ?_⟩
  rw [Finset.sum_mul]; refine Finset.sum_le_sum fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have h1 := (hCf i (hik.trans hk) ξ).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ 0) (by positivity))
  have h2 := (hCg (k - i) ((Nat.sub_le k i).trans hk) ξ).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ 0) (by positivity))
  have hexp : (1 + ‖ξ‖ ^ 2) ^ ((s₁ - i) / 2) * (1 + ‖ξ‖ ^ 2) ^ ((s₂ - (k - i : ℕ)) / 2) =
      (1 + ‖ξ‖ ^ 2) ^ ((s₁ + s₂ - k) / 2) := by
    rw [← Real.rpow_add (by positivity), Nat.cast_sub hik]; congr 1; ring
  calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i f ξ‖ * ‖iteratedFDeriv ℝ (k - i) g ξ‖
      ≤ (k.choose i : ℝ) * (max (Cf i) 0 * (1 + ‖ξ‖ ^ 2) ^ ((s₁ - i) / 2)) *
          (max (Cg (k - i)) 0 * (1 + ‖ξ‖ ^ 2) ^ ((s₂ - (k - i : ℕ)) / 2)) := by gcongr
    _ = _ := by rw [← hexp]; ring

/-- Lift a real bracket symbol bound to `ξ ↦ c * (g ξ : ℂ)`. -/
private lemma exists_norm_iteratedFDeriv_const_mul_ofReal_bracket_le {g : E → ℝ} {s : ℝ}
    (hg : ContDiff ℝ ∞ g) (c : ℂ) {k : ℕ}
    (hgb : ∃ C, ∀ ξ : E, ‖iteratedFDeriv ℝ k g ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((s - k) / 2)) :
    ∃ C, ∀ ξ : E, ‖iteratedFDeriv ℝ k (fun x ↦ c * (g x : ℂ)) ξ‖ ≤
      C * (1 + ‖ξ‖ ^ 2) ^ ((s - k) / 2) := by
  obtain ⟨Cg, hCg⟩ := hgb; refine ⟨‖c‖ * max Cg 0, fun ξ ↦ ?_⟩
  rw [show (fun x ↦ c * (g x : ℂ)) = c • (Complex.ofRealLI ∘ g) from
      funext fun _ ↦ by simp [smul_eq_mul],
    iteratedFDeriv_const_smul_apply
      ((Complex.ofRealLI.contDiff.comp hg).of_le (mod_cast le_top)).contDiffAt, norm_smul,
    Complex.ofRealLI.norm_iteratedFDeriv_comp_left hg.contDiffAt (mod_cast le_top), mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((hCg ξ).trans (mul_le_mul_of_nonneg_right (le_max_left _ 0) (by positivity))) (norm_nonneg _)

/-- Bracket symbol bounds for a product of `m` inner products `∏ i, ⟪ξ, v i⟫` (order `m`). -/
private lemma exists_norm_iteratedFDeriv_prod_inner_bracket_le {m : ℕ} (v : Fin m → E) (N : ℕ) :
    ∀ k ≤ N, ∃ C, ∀ ξ : E,
      ‖iteratedFDeriv ℝ k (fun x : E ↦ ∏ i, ⟪x, v i⟫_ℝ) ξ‖ ≤
        C * (1 + ‖ξ‖ ^ 2) ^ (((m : ℝ) - k) / 2) := by
  induction m with
  | zero =>
    intro k _; refine ⟨1, fun ξ ↦ ?_⟩
    rcases k with _ | k
    · simp [norm_iteratedFDeriv_zero]
    · simp only [Finset.univ_eq_empty, Finset.prod_empty]
      rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k), Pi.zero_apply, norm_zero]; positivity
  | succ m ih =>
    have h1 : ∀ k ≤ N, ∃ C, ∀ ξ : E, ‖iteratedFDeriv ℝ k (fun x : E ↦ ⟪x, v 0⟫_ℝ) ξ‖ ≤
        C * (1 + ‖ξ‖ ^ 2) ^ (((1 : ℝ) - k) / 2) := fun k _ ↦
      ⟨‖innerSL ℝ (v 0)‖, fun ξ ↦ by
        rw [show (fun x : E ↦ ⟪x, v 0⟫_ℝ) = innerSL ℝ (v 0) from funext fun x ↦ real_inner_comm _ x]
        exact (innerSL ℝ (v 0)).norm_iteratedFDeriv_le_one_add_norm_sq_rpow k ξ⟩
    have hprod := exists_norm_iteratedFDeriv_mul_bracket_le N (contDiff_id.inner ℝ contDiff_const)
      (contDiff_prod fun i _ ↦ contDiff_id.inner ℝ contDiff_const) h1 (ih (fun i ↦ v i.succ))
    intro k hk; obtain ⟨C, hC⟩ := hprod k hk; refine ⟨C, fun ξ ↦ ?_⟩
    rw [show (fun x : E ↦ ∏ i : Fin (m + 1), ⟪x, v i⟫_ℝ) =
      fun x : E ↦ ⟪x, v 0⟫_ℝ * ∏ i : Fin m, ⟪x, v i.succ⟫_ℝ from
      funext fun x ↦ Fin.prod_univ_succ _]
    exact (hC ξ).trans_eq (by congr 2; push_cast; ring)

/-- Smoothness of `ξ ↦ (1 + (2π)⁴ ‖ξ‖⁴)⁻¹`. -/
private lemma contDiff_inv_one_add_biharmonic_symbol :
    ContDiff ℝ ∞ (fun ξ : E ↦ (1 + (2 * π) ^ 4 * ‖ξ‖ ^ 4)⁻¹) := by
  rw [show (fun ξ : E ↦ (1 + (2 * π) ^ 4 * ‖ξ‖ ^ 4)⁻¹) =
      fun ξ : E ↦ (1 + (2 * π) ^ 4 * (‖ξ‖ ^ 2) ^ 2)⁻¹ from funext fun _ ↦ by ring]
  exact (contDiff_const.add (contDiff_const.mul ((contDiff_norm_sq ℝ).pow 2))).inv fun _ ↦ by
    positivity

/-- Bracket symbol bounds for `ξ ↦ (1 + (2π)⁴ ‖ξ‖⁴)⁻¹` (order `-4`). -/
private lemma exists_norm_iteratedFDeriv_inv_biharmonic_bracket_le :
    ∀ k : ℕ, ∃ C, ∀ ξ : E,
      ‖iteratedFDeriv ℝ k (fun x : E ↦ (1 + (2 * π) ^ 4 * ‖x‖ ^ 4)⁻¹) ξ‖ ≤
        C * (1 + ‖ξ‖ ^ 2) ^ (((-4 : ℝ) - k) / 2) := by
  set p : E → ℝ := fun x ↦ 1 + (2 * π) ^ 4 * ‖x‖ ^ 4
  have hp_pos : ∀ x : E, 0 < p x := fun x ↦ by positivity
  have hp_cd : ContDiff ℝ ∞ p := by
    rw [show p = fun ξ : E ↦ 1 + (2 * π) ^ 4 * (‖ξ‖ ^ 2) ^ 2 from funext fun _ ↦ by ring]
    exact contDiff_const.add (contDiff_const.mul ((contDiff_norm_sq ℝ).pow 2))
  have hpinv_cd : ContDiff ℝ ∞ (fun x ↦ (p x)⁻¹) := contDiff_inv_one_add_biharmonic_symbol
  set c₀ : ℝ := 2 + 2 / (2 * π) ^ 4
  have hc₀ : ∀ x : E, (1 + ‖x‖ ^ 2) ^ 2 ≤ c₀ * p x := fun x ↦ by
    have : (1 + ‖x‖ ^ 2) ^ 2 ≤ 2 + 2 * ‖x‖ ^ 4 := by nlinarith [sq_nonneg (1 - ‖x‖ ^ 2)]
    have : (2 / (2 * π) ^ 4) * ((2 * π) ^ 4 * ‖x‖ ^ 4) = 2 * ‖x‖ ^ 4 := by field_simp
    nlinarith [show (0 : ℝ) ≤ 2 / (2 * π) ^ 4 by positivity,
      show (0 : ℝ) ≤ 2 * ((2 * π) ^ 4 * ‖x‖ ^ 4) by positivity]
  have hp_deriv : ∀ j : ℕ, ∃ C, ∀ x : E,
      ‖iteratedFDeriv ℝ j p x‖ ≤ C * (1 + ‖x‖ ^ 2) ^ (((4 : ℝ) - j) / 2) := fun j ↦ by
    have hbr_cd : ∀ a : ℝ, ContDiff ℝ ∞ (fun y : E ↦ (1 + ‖y‖ ^ 2) ^ a) := fun a ↦
      (contDiff_const.add (contDiff_norm_sq ℝ)).rpow_const_of_ne fun _ ↦ by positivity
    have hterm : ∀ (c a : ℝ), a ≤ 2 → ∃ C, ∀ x : E,
        ‖iteratedFDeriv ℝ j (c • fun y : E ↦ (1 + ‖y‖ ^ 2) ^ a) x‖ ≤
          C * (1 + ‖x‖ ^ 2) ^ ((2 : ℝ) - j / 2) := fun c a ha ↦ by
      obtain ⟨Ca, hCa⟩ := TauCeti.exists_norm_iteratedFDeriv_one_add_norm_sq_rpow_le (E := E) a j
      refine ⟨‖c‖ * max Ca 0, fun x ↦ ?_⟩
      rw [iteratedFDeriv_const_smul_apply ((hbr_cd a).of_le (mod_cast le_top)).contDiffAt,
        norm_smul, mul_assoc]
      refine mul_le_mul_of_nonneg_left (((hCa x).trans
        (mul_le_mul_of_nonneg_right (le_max_left Ca 0) (by positivity))).trans ?_) (norm_nonneg _)
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (sq_nonneg _)) (by linarith))
        (le_max_right Ca 0)
    obtain ⟨C₁, hC₁⟩ := hterm ((2 * π) ^ 4) 2 le_rfl
    obtain ⟨C₂, hC₂⟩ := hterm (-(2 * (2 * π) ^ 4)) 1 (by norm_num)
    obtain ⟨C₃, hC₃⟩ := hterm (1 + (2 * π) ^ 4) 0 (by norm_num)
    let fA : E → ℝ := ((2 * π) ^ 4 : ℝ) • fun y ↦ (1 + ‖y‖ ^ 2) ^ (2 : ℝ)
    let fB : E → ℝ := (-(2 * (2 * π) ^ 4) : ℝ) • fun y ↦ (1 + ‖y‖ ^ 2) ^ (1 : ℝ)
    let fC : E → ℝ := (1 + (2 * π) ^ 4 : ℝ) • fun y ↦ (1 + ‖y‖ ^ 2) ^ (0 : ℝ)
    have hp_eq : p = (fA + fB) + fC := funext fun y ↦ by
      simp only [p, fA, fB, fC, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.rpow_two,
        Real.rpow_one, Real.rpow_zero]; ring
    refine ⟨C₁ + C₂ + C₃, fun x ↦ ?_⟩
    rw [hp_eq,
      iteratedFDeriv_add_apply (f := fA + fB) (g := fC)
        (((contDiff_const.mul (hbr_cd 2)).add (contDiff_const.mul (hbr_cd 1))).of_le
          (mod_cast le_top)).contDiffAt
        ((contDiff_const.mul (hbr_cd 0)).of_le (mod_cast le_top)).contDiffAt,
      iteratedFDeriv_add_apply (f := fA) (g := fB)
        ((contDiff_const.mul (hbr_cd 2)).of_le (mod_cast le_top)).contDiffAt
        ((contDiff_const.mul (hbr_cd 1)).of_le (mod_cast le_top)).contDiffAt,
      show ((4 : ℝ) - j) / 2 = (2 : ℝ) - j / 2 by ring]
    exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
      (by linarith [hC₁ x, hC₂ x, hC₃ x])
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | k
    · refine ⟨c₀, fun x ↦ ?_⟩
      rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (inv_nonneg.2 (hp_pos x).le)]
      simp only [Nat.cast_zero, sub_zero, show (-4 : ℝ) / 2 = -2 by norm_num,
        Real.rpow_neg (by positivity : (0 : ℝ) ≤ 1 + ‖x‖ ^ 2), Real.rpow_two]
      rw [inv_le_iff_one_le_mul₀ (hp_pos x)]
      calc (1 : ℝ) = (1 + ‖x‖ ^ 2) ^ 2 * ((1 + ‖x‖ ^ 2) ^ 2)⁻¹ :=
            (mul_inv_cancel₀ (by positivity)).symm
        _ ≤ (c₀ * p x) * ((1 + ‖x‖ ^ 2) ^ 2)⁻¹ := by gcongr; exact hc₀ x
        _ = c₀ * ((1 + ‖x‖ ^ 2) ^ 2)⁻¹ * p x := by ring
    · have hfd : fderiv ℝ (fun y ↦ (p y)⁻¹) = fun y ↦ (-((p y)⁻¹ * (p y)⁻¹)) • fderiv ℝ p y := by
        ext y v
        have hcomp : HasFDerivAt (fun z ↦ (p z)⁻¹)
            ((-(ContinuousLinearMap.mulLeftRight ℝ ℝ (p y)⁻¹ (p y)⁻¹)).comp (fderiv ℝ p y)) y :=
          (hasFDerivAt_inv' (𝕜 := ℝ) (hp_pos y).ne').comp y
            (hp_cd.differentiable (by simp) y).hasFDerivAt
        rw [hcomp.fderiv]
        simp [ContinuousLinearMap.mulLeftRight_apply]; ring
      choose! Cq hCq using (fun i (hi : i ≤ k) ↦ by
        obtain ⟨C, hC⟩ := exists_norm_iteratedFDeriv_mul_bracket_le (s₁ := -4) (s₂ := -4) k
          hpinv_cd hpinv_cd (fun j hj ↦ ih j (Nat.lt_succ_of_le hj))
          (fun j hj ↦ ih j (Nat.lt_succ_of_le hj)) i hi
        exact ⟨C, fun x ↦ by
          change ‖iteratedFDeriv ℝ i (-(fun y ↦ (p y)⁻¹ * (p y)⁻¹)) x‖ ≤ _
          rw [iteratedFDeriv_neg_apply, norm_neg]; exact (hC x).trans_eq (by congr 2; ring)⟩ :
        ∀ i ≤ k, ∃ C, ∀ x : E, ‖iteratedFDeriv ℝ i (fun y ↦ -((p y)⁻¹ * (p y)⁻¹)) x‖ ≤
          C * (1 + ‖x‖ ^ 2) ^ (((-8 : ℝ) - i) / 2))
      choose! Cp hCp using (fun i ↦ by
        obtain ⟨C, hC⟩ := hp_deriv (i + 1)
        exact ⟨C, fun x ↦ by
          rw [norm_iteratedFDeriv_fderiv]; exact (hC x).trans_eq (by congr 2; push_cast; ring)⟩ :
        ∀ i, ∃ C, ∀ x : E, ‖iteratedFDeriv ℝ i (fderiv ℝ p) x‖ ≤
          C * (1 + ‖x‖ ^ 2) ^ (((3 : ℝ) - i) / 2))
      refine ⟨∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * max (Cq i) 0 * max (Cp (k - i)) 0,
        fun x ↦ ?_⟩
      rw [← norm_iteratedFDeriv_fderiv, hfd]
      refine (norm_iteratedFDeriv_smul_le (hpinv_cd.mul hpinv_cd).neg (hp_cd.fderiv_right (by simp))
        x (mod_cast le_top)).trans ?_
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun i hi ↦ ?_
      have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      have h1 := (hCq i hik x).trans (mul_le_mul_of_nonneg_right (le_max_left _ 0) (by positivity))
      have h2 := (hCp (k - i) x).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ 0) (by positivity))
      have hexp : (1 + ‖x‖ ^ 2) ^ (((-8 : ℝ) - i) / 2) *
            (1 + ‖x‖ ^ 2) ^ (((3 : ℝ) - (k - i : ℕ)) / 2) =
          (1 + ‖x‖ ^ 2) ^ (((-4 : ℝ) - (k + 1 : ℕ)) / 2) := by
        rw [← Real.rpow_add (by positivity), Nat.cast_sub hik]; congr 1; push_cast; ring
      calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun y ↦ -((p y)⁻¹ * (p y)⁻¹)) x‖ *
            ‖iteratedFDeriv ℝ (k - i) (fderiv ℝ p) x‖
          ≤ (k.choose i : ℝ) * (max (Cq i) 0 * (1 + ‖x‖ ^ 2) ^ (((-8 : ℝ) - i) / 2)) *
              (max (Cp (k - i)) 0 * (1 + ‖x‖ ^ 2) ^ (((3 : ℝ) - (k - i : ℕ)) / 2)) := by gcongr
        _ = _ := by rw [← hexp]; ring

/-- Temperate growth of `ξ ↦ (1 + (2π)⁴ ‖ξ‖⁴)⁻¹`. -/
private lemma hasTemperateGrowth_inv_one_add_biharmonic_symbol :
    (fun ξ : E ↦ (1 + (2 * π) ^ 4 * ‖ξ‖ ^ 4)⁻¹).HasTemperateGrowth := by
  refine ⟨contDiff_inv_one_add_biharmonic_symbol, fun n ↦ ?_⟩
  obtain ⟨C, hC⟩ := exists_norm_iteratedFDeriv_inv_biharmonic_bracket_le (E := E) n
  exact ⟨0, max C 0, fun x ↦ by
    simpa using (hC x).trans ((mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)).trans
      ((mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos
        (le_add_of_nonneg_right (sq_nonneg _)) (by linarith [Nat.cast_nonneg (α := ℝ) n]))
        (le_max_right C 0)).trans_eq (mul_one _)))⟩

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- From `1 ≤ p`, `1 ≤ q`, and `p⁻¹ + q⁻¹ = 1 + r⁻¹`, deduce `1 ≤ r`. -/
private lemma one_le_of_inv_add_inv_eq {p q r : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hpqr : p⁻¹ + q⁻¹ = 1 + r⁻¹) : 1 ≤ r := by
  by_contra hlt; push Not at hlt
  have hsum2 : p⁻¹ + q⁻¹ ≤ 2 := by
    simpa [one_add_one_eq_two] using add_le_add (ENNReal.inv_le_one.2 hp) (ENNReal.inv_le_one.2 hq)
  rw [hpqr] at hsum2
  exact not_lt_of_ge hsum2 (by
    rw [show (2 : ℝ≥0∞) = 1 + 1 from one_add_one_eq_two.symm]
    exact ENNReal.add_lt_add_left ENNReal.one_ne_top
      (by rw [← inv_one]; exact ENNReal.inv_lt_inv.2 hlt))

/-- Pointwise finite-sum bound lifted to `eLpNorm` with `ℝ≥0` constants. -/
private lemma eLpNorm_le_sum_nnreal_mul_of_norm_le {ι G H : Type*} [Fintype ι]
    [NormedAddCommGroup G] [NormedAddCommGroup H] {p : ℝ≥0∞} (hp : 1 ≤ p) {f : E → G}
    {g : ι → E → H} {C : ι → ℝ≥0} {M : ℝ≥0∞}
    (hf : AEStronglyMeasurable f volume) (hg : ∀ i, AEStronglyMeasurable (g i) volume)
    (hpt : ∀ x, ‖f x‖ ≤ ∑ i, ‖g i x‖) (hbd : ∀ i, eLpNorm (g i) p volume ≤ C i * M) :
    eLpNorm f p volume ≤ ((∑ i, C i : ℝ≥0) : ℝ≥0∞) * M := by
  calc eLpNorm f p volume
      ≤ eLpNorm (∑ i, fun x ↦ ‖g i x‖) p volume :=
        eLpNorm_mono_real hf fun x ↦ by rw [Finset.sum_apply]; exact hpt x
    _ ≤ ∑ i, eLpNorm (fun x ↦ ‖g i x‖) p volume := eLpNorm_sum_le hp
    _ ≤ ∑ i, (C i : ℝ≥0∞) * M :=
        Finset.sum_le_sum fun i _ ↦ (eLpNorm_norm _ (hg i)).trans_le (hbd i)
    _ = ((∑ i, C i : ℝ≥0) : ℝ≥0∞) * M := by rw [ENNReal.ofNNReal_finsetSum, Finset.sum_mul]

/-- General `Lᵖ`-norm bound on a Fourier multiplier whose smooth symbol `m : E → ℂ` satisfies
bracket symbol decay of order `-s < 0`: for `1 ≤ p < ∞` with `(d - s) p < d` (or `p = 1`) and
`p⁻¹ + q⁻¹ = 1 + r⁻¹`, `‖T_m f‖_r ≤ C * ‖f‖_q`. -/
private lemma exists_eLpNorm_fourierMultiplierCLM_le_of_bracket_symbol
    {m : E → ℂ} (hm_cd : ContDiff ℝ ∞ m) (hm_tg : m.HasTemperateGrowth)
    {s : ℝ} (hs : 0 < s)
    (hmb : ∀ k : ℕ, ∃ C, ∀ ξ : E,
      ‖iteratedFDeriv ℝ k m ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (((-s) - k) / 2))
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    (hcond : ((finrank ℝ E : ℝ) - s) * p.toReal < finrank ℝ E ∨ p = 1) :
    ∃ C : ℝ≥0, ∀ {q r : ℝ≥0∞}, 1 ≤ q → p⁻¹ + q⁻¹ = 1 + r⁻¹ → ∀ f : 𝓢(E, ℂ),
      eLpNorm (SchwartzMap.fourierMultiplierCLM ℂ m f) r volume ≤ C * eLpNorm f q volume := by
  classical
  set d : ℕ := finrank ℝ E with hd_def; set N : ℕ := d + 1
  let φ : ContDiffBump (0 : E) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  set e := stdOrthonormalBasis ℝ E
  obtain ⟨C_L1, hC_L1_nonneg, hC_L1⟩ :=
    SchwartzMap.exists_integral_norm_fourierInv_le_of_support_subset (H := ℂ) e
      (by omega : d < 2 * N)
  choose B hB0 hB using φ.exists_norm_iteratedFDeriv_inhomogeneousLittlewoodPaley_le
  have hsupp_comp : ∀ j : ℕ, ∀ ξ ∈ tsupport (φ.inhomogeneousLittlewoodPaley j),
      (1 / 16 : ℝ) * ((2 : ℝ) ^ j) ^ 2 ≤ 1 + ‖ξ‖ ^ 2 ∧
      1 + ‖ξ‖ ^ 2 ≤ (2 : ℝ) * ((2 : ℝ) ^ j) ^ 2 := fun j ξ hξ ↦ by
    have hupper : ‖ξ‖ ≤ 2 ^ j := by
      simpa [φ] using mem_closedBall_zero_iff.1
        (φ.tsupport_inhomogeneousLittlewoodPaley_subset_closedBall j hξ)
    have h1le : (1 : ℝ) ≤ ((2 : ℝ) ^ j) ^ 2 :=
      one_le_pow₀ (one_le_pow₀ (one_le_two : (1 : ℝ) ≤ 2))
    refine ⟨?_, by linarith [pow_le_pow_left₀ (norm_nonneg _) hupper 2]⟩
    rcases j with _ | j
    · simp only [pow_zero, one_pow, mul_one]; linarith [sq_nonneg ‖ξ‖]
    · have hlo : 2 ^ j * (1 / 2 : ℝ) ≤ ‖ξ‖ := by
        simpa [φ] using (φ.tsupport_inhomogeneousLittlewoodPaley_succ_subset j hξ).1
      have : (1 / 16 : ℝ) * ((2 : ℝ) ^ (j + 1)) ^ 2 = (2 ^ j * (1 / 2 : ℝ)) ^ 2 := by
        rw [pow_succ]; ring
      linarith [pow_le_pow_left₀ (by positivity) hlo 2]
  have hψ_cd : ∀ j : ℕ, ContDiff ℝ (∞ : ℕ∞ω) (φ.inhomogeneousLittlewoodPaley j) := fun j ↦
    φ.contDiff_inhomogeneousLittlewoodPaley (n := (⊤ : ℕ∞)) j
  let σ : ℕ → 𝓢(E, ℂ) := fun j ↦
    ((φ.hasCompactSupport_inhomogeneousLittlewoodPaley j).smul_right).toSchwartzMap
      ((hψ_cd j).smul hm_cd)
  have hσ_fun : ∀ j, (⇑(σ j) : E → ℂ) = fun y ↦ φ.inhomogeneousLittlewoodPaley j y • m y :=
    fun j ↦ funext fun x ↦ HasCompactSupport.toSchwartzMap_toFun _ _ x
  have hσ_supp : ∀ j, Function.support (σ j) ⊆ closedBall (0 : E) (2 ^ j) := fun j ξ hξ ↦ by
    simpa [φ] using φ.tsupport_inhomogeneousLittlewoodPaley_subset_closedBall j
      (subset_tsupport _ fun h0 ↦ hξ (by simp [hσ_fun, h0]))
  obtain ⟨K, hK0, hK⟩ : ∃ K : ℝ, 0 ≤ K ∧ ∀ (j : ℕ), ∀ k ≤ N, ∀ ξ : E,
      ‖iteratedFDeriv ℝ k (σ j) ξ‖ ≤ K * ((2 : ℝ) ^ j) ^ (-s) / ((2 : ℝ) ^ j) ^ k := by
    choose Cm hCm using hmb
    set P : ℕ → ℝ := fun i ↦ max ((1 / 16 : ℝ) ^ (((-s) - i) / 2)) ((2 : ℝ) ^ (((-s) - i) / 2))
    have hP0 : ∀ i, 0 ≤ P i := fun i ↦ le_max_of_le_left (by positivity)
    set S : ℕ → ℝ := fun k ↦
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * B i * (max (Cm (k - i)) 0 * P (k - i))
    have hS0 : ∀ k, 0 ≤ S k := fun k ↦ Finset.sum_nonneg fun i _ ↦ by
      have := hB0 i; have := hP0 (k - i); positivity
    refine ⟨∑ k ∈ Finset.range (N + 1), S k, Finset.sum_nonneg fun k _ ↦ hS0 k, fun j k hk ξ ↦ ?_⟩
    have hR : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    rw [hσ_fun j]
    by_cases hξ : ξ ∈ tsupport (φ.inhomogeneousLittlewoodPaley j)
    · refine (norm_iteratedFDeriv_smul_le (hψ_cd j) hm_cd ξ (mod_cast le_top)).trans ?_
      calc ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
              ‖iteratedFDeriv ℝ i (φ.inhomogeneousLittlewoodPaley j) ξ‖ *
              ‖iteratedFDeriv ℝ (k - i) m ξ‖
          ≤ ∑ i ∈ Finset.range (k + 1),
              (k.choose i : ℝ) * B i * (max (Cm (k - i)) 0 * P (k - i)) *
                (((2 : ℝ) ^ j) ^ (-s) / ((2 : ℝ) ^ j) ^ k) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
            have hmi : ‖iteratedFDeriv ℝ (k - i) m ξ‖ ≤
                max (Cm (k - i)) 0 * (P (k - i) * ((2 : ℝ) ^ j) ^ ((-s) - (k - i : ℕ))) :=
              (hCm (k - i) ξ).trans
                ((mul_le_mul_of_nonneg_right (le_max_left _ 0) (by positivity)).trans
                  (mul_le_mul_of_nonneg_left (TauCeti.one_add_norm_sq_rpow_le_max_mul_rpow
                    (a := 1 / 16) (b := 2) (by norm_num) hR (hsupp_comp j ξ hξ)
                    ((-s) - (k - i : ℕ))) (le_max_right _ 0)))
            have hpow : ((2 : ℝ) ^ j) ^ ((-s) - (k - i : ℕ)) / ((2 : ℝ) ^ j) ^ i =
                ((2 : ℝ) ^ j) ^ (-s) / ((2 : ℝ) ^ j) ^ k := by
              rw [Real.rpow_sub hR, Real.rpow_natCast, div_div, ← pow_add, Nat.sub_add_cancel hik]
            have := hB0 i; have := hP0 (k - i)
            calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (φ.inhomogeneousLittlewoodPaley j) ξ‖ *
                  ‖iteratedFDeriv ℝ (k - i) m ξ‖
                ≤ (k.choose i : ℝ) * (B i / ((2 : ℝ) ^ j) ^ i) *
                    (max (Cm (k - i)) 0 *
                      (P (k - i) * ((2 : ℝ) ^ j) ^ ((-s) - (k - i : ℕ)))) := by
                  gcongr; exact hB i j ξ
              _ = (k.choose i : ℝ) * B i * (max (Cm (k - i)) 0 * P (k - i)) *
                    (((2 : ℝ) ^ j) ^ (-s) / ((2 : ℝ) ^ j) ^ k) := by rw [← hpow]; ring
        _ ≤ (∑ l ∈ Finset.range (N + 1), S l) * ((2 : ℝ) ^ j) ^ (-s) / ((2 : ℝ) ^ j) ^ k := by
            rw [← Finset.sum_mul, mul_div_assoc]; gcongr
            exact Finset.single_le_sum (fun l _ ↦ hS0 l) (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
    · rw [image_eq_zero_of_notMem_tsupport
        (fun h ↦ hξ ((tsupport_iteratedFDeriv_subset k).trans (tsupport_smul_subset_left _ _) h)),
        norm_zero]
      exact div_nonneg (mul_nonneg (Finset.sum_nonneg fun l _ ↦ hS0 l) (by positivity))
        (by positivity)
  have hL1 : ∀ j : ℕ, ∫ x, ‖𝓕⁻ (σ j) x‖ ≤ C_L1 * K * ((2 : ℝ) ^ j) ^ (-s) := fun j ↦
    (hC_L1 (σ j) (by positivity) (hσ_supp j)
      (fun ξ ↦ by simpa [norm_iteratedFDeriv_zero] using hK j 0 (Nat.zero_le _) ξ)
      (fun i ξ ↦ by
        rw [← LineDeriv.iteratedLineDerivOp_const_eq_iter_lineDerivOp,
          SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]
        exact ((iteratedFDeriv ℝ N (σ j) ξ).le_opNorm _).trans (by
          simpa [e.orthonormal.1 i] using hK j N le_rfl ξ))).trans_eq (by ring)
  have hLinf : ∀ j : ℕ, ∀ x : E,
      ‖𝓕⁻ (σ j) x‖ ≤ K * volume.real (ball (0 : E) 1) * ((2 : ℝ) ^ j) ^ ((d : ℝ) - s) := by
    intro j x; have hR : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    have hpt : ‖𝓕⁻ (σ j) x‖ ≤ ∫ ξ, ‖σ j ξ‖ := by
      rw [SchwartzMap.fourierInv_apply_eq_fourier_neg, SchwartzMap.fourier_coe]
      exact Real.norm_fourier_le_integral_norm _ _
    calc ‖𝓕⁻ (σ j) x‖
        ≤ ∫ ξ, (closedBall (0 : E) (2 ^ j)).indicator (fun _ ↦ K * ((2 : ℝ) ^ j) ^ (-s)) ξ :=
          hpt.trans (integral_mono (σ j).integrable.norm
            ((integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
              measurableSet_closedBall) fun ξ ↦ by
            by_cases hmem : ξ ∈ closedBall (0 : E) (2 ^ j)
            · rw [indicator_of_mem hmem]
              simpa [norm_iteratedFDeriv_zero] using hK j 0 (Nat.zero_le _) ξ
            · rw [indicator_of_notMem hmem,
                Function.notMem_support.1 fun hs' ↦ hmem (hσ_supp j hs'), norm_zero])
      _ = volume.real (closedBall (0 : E) (2 ^ j)) * (K * ((2 : ℝ) ^ j) ^ (-s)) := by
          rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul]
      _ = K * volume.real (ball (0 : E) 1) * ((2 : ℝ) ^ j) ^ ((d : ℝ) - s) := by
          rw [measureReal_def, Measure.addHaar_closedBall (volume : Measure E) 0 hR.le,
            ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← hd_def, ← measureReal_def,
            Real.rpow_sub hR, Real.rpow_natCast, Real.rpow_neg hR.le]; ring
  set α : ℝ := ((d : ℝ) - s) * (1 - 1 / p.toReal) - s / p.toReal with hα_def
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hp1_real : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
  have hp_pos : 0 < p.toReal := zero_lt_one.trans_le hp1_real
  have hα_neg : α < 0 := by
    have : α * p.toReal = ((d : ℝ) - s) * p.toReal - d := by rw [hα_def]; field_simp; ring
    rcases hcond with hlt | rfl
    · nlinarith
    · simp only [ENNReal.toReal_one, mul_one] at this; nlinarith
  set M_L1 : ℝ := C_L1 * K; set M_Linf : ℝ := K * volume.real (ball (0 : E) 1)
  have hM_L1 : 0 ≤ M_L1 := mul_nonneg hC_L1_nonneg hK0
  have hM_Linf : 0 ≤ M_Linf := mul_nonneg hK0 measureReal_nonneg
  set M_p : ℝ := M_Linf ^ (1 - 1 / p.toReal) * M_L1 ^ (1 / p.toReal)
  have hLp_piece : ∀ j : ℕ,
      eLpNorm (⇑(𝓕⁻ (σ j) : 𝓢(E, ℂ)) : E → ℂ) p volume ≤ ENNReal.ofReal (M_p * (2 ^ α) ^ j) := by
    intro j; have hR : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top
      (𝓕⁻ (σ j)).continuous.aestronglyMeasurable]
    calc (∫⁻ x, ‖𝓕⁻ (σ j) x‖ₑ ^ p.toReal) ^ (1 / p.toReal)
        ≤ (∫⁻ x, ENNReal.ofReal ((M_Linf * ((2 : ℝ) ^ j) ^ ((d : ℝ) - s)) ^ (p.toReal - 1)) *
            ‖𝓕⁻ (σ j) x‖ₑ) ^ (1 / p.toReal) := by
          gcongr with x
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le,
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          conv_lhs => rw [show p.toReal = (p.toReal - 1) + 1 by ring]
          rw [Real.rpow_add_one' (norm_nonneg _) (by linarith)]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (norm_nonneg _) (hLinf j x) (sub_nonneg.2 hp1_real)) (norm_nonneg _)
      _ ≤ (ENNReal.ofReal ((M_Linf * ((2 : ℝ) ^ j) ^ ((d : ℝ) - s)) ^ (p.toReal - 1)) *
            ENNReal.ofReal (M_L1 * ((2 : ℝ) ^ j) ^ (-s))) ^ (1 / p.toReal) := by
          rw [lintegral_const_mul _ (𝓕⁻ (σ j)).continuous.eNorm.measurable,
            ← ofReal_integral_norm_eq_lintegral_eNorm (𝓕⁻ (σ j)).integrable]; gcongr; exact hL1 j
      _ = ENNReal.ofReal (M_p * (2 ^ α) ^ j) := by
          rw [← ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
          congr 1
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
            Real.mul_rpow hM_Linf (by positivity), Real.mul_rpow hM_L1 (by positivity),
            ← Real.rpow_mul hR.le, ← Real.rpow_mul hR.le,
            show (p.toReal - 1) * (1 / p.toReal) = 1 - 1 / p.toReal by field_simp]
          have hpow : ((2 : ℝ) ^ j) ^ (((d : ℝ) - s) * (1 - 1 / p.toReal)) *
              ((2 : ℝ) ^ j) ^ (-s * (1 / p.toReal)) = (2 ^ α) ^ j := by
            rw [← Real.rpow_add hR, ← Real.rpow_natCast ((2 : ℝ) ^ α) j,
              ← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul zero_le_two,
              ← Real.rpow_mul zero_le_two]; congr 1; rw [hα_def]; ring
          rw [← hpow]; simp only [M_p]; ring
  set C_sum : ℝ := M_p / (1 - (2 : ℝ) ^ α)
  have hsum_le : ∀ n : ℕ, ∑ j ∈ Finset.range n, M_p * ((2 : ℝ) ^ α) ^ j ≤ C_sum := fun n ↦ by
    have hlt := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hα_neg
    rw [← Finset.mul_sum, show C_sum = M_p * (1 - (2 : ℝ) ^ α)⁻¹ from div_eq_mul_inv _ _]
    exact mul_le_mul_of_nonneg_left (by
      simpa [tsum_geometric_of_lt_one (by positivity) hlt] using
        (summable_geometric_of_lt_one (by positivity) hlt).sum_le_tsum (Finset.range n)
          (fun _ _ ↦ by positivity)) (by positivity)
  refine ⟨C_sum.toNNReal, fun {q r} hq hpqr f ↦ ?_⟩
  rw [ENNReal.ofNNReal_toNNReal]
  let S_n : ℕ → 𝓢(E, ℂ) := fun n ↦ ∑ j ∈ Finset.range n, SchwartzMap.fourierMultiplierCLM ℂ (σ j) f
  have hSn_eq : ∀ n, S_n n = ∑ j ∈ Finset.range n,
      SchwartzMap.fourierMultiplierCLM ℂ (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ))
        (SchwartzMap.fourierMultiplierCLM ℂ m f) := fun n ↦
    Finset.sum_congr rfl fun j _ ↦ by
      rw [SchwartzMap.fourierMultiplierCLM_fourierMultiplierCLM_apply (F := ℂ)
        (φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley j) hm_tg f,
        show (⇑(σ j) : E → ℂ) = (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ)) * m from
          funext fun ξ ↦ by rw [hσ_fun j]; exact Complex.real_smul]
  refine Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall fun n ↦ ?_)
    (fun n ↦ (S_n n).continuous.aestronglyMeasurable)
    (SchwartzMap.fourierMultiplierCLM ℂ m f).continuous.aestronglyMeasurable
    (Eventually.of_forall fun x ↦
      ((((BoundedContinuousFunction.evalCLM ℝ x).continuous).comp
        (SchwartzMap.toBoundedContinuousFunctionCLM ℝ E ℂ).continuous).tendsto _).comp (by
          simpa only [← hSn_eq] using
            SchwartzMap.tendsto_sum_fourierMultiplierCLM_inhomogeneousLittlewoodPaley φ
              (SchwartzMap.fourierMultiplierCLM ℂ m f)))
  rw [show (⇑(S_n n) : E → ℂ) =
    ∑ j ∈ Finset.range n, ⇑(SchwartzMap.fourierMultiplierCLM ℂ (σ j) f) from by ext x; simp [S_n]]
  calc eLpNorm (∑ j ∈ Finset.range n, ⇑(SchwartzMap.fourierMultiplierCLM ℂ (σ j) f)) r volume
      ≤ ∑ j ∈ Finset.range n, eLpNorm (SchwartzMap.fourierMultiplierCLM ℂ (σ j) f) r volume :=
        eLpNorm_sum_le (one_le_of_inv_add_inv_eq hp hq hpqr)
    _ ≤ ∑ j ∈ Finset.range n, ENNReal.ofReal (M_p * ((2 : ℝ) ^ α) ^ j) * eLpNorm f q volume :=
        Finset.sum_le_sum fun j _ ↦ by
          rw [show (⇑(SchwartzMap.fourierMultiplierCLM ℂ (σ j) f) : E → ℂ) =
            ⇑(𝓕⁻ (σ j) : 𝓢(E, ℂ)) ⋆[lsmul ℂ ℂ, volume] ⇑f from funext fun x ↦ by
              rw [SchwartzMap.fourierMultiplierCLM_eq_convolution, SchwartzMap.convolution_apply]]
          refine (MeasureTheory.eLpNorm_convolution_le_of_inv_add_inv_eq (μ := (volume : Measure E))
            (lsmul ℂ ℂ) hp hq hpqr (𝓕⁻ (σ j)).continuous.aestronglyMeasurable
            f.continuous.aestronglyMeasurable).trans ?_
          calc ‖lsmul ℂ ℂ‖ₑ * eLpNorm (⇑(𝓕⁻ (σ j) : 𝓢(E, ℂ)) : E → ℂ) p volume *
                eLpNorm f q volume
              ≤ 1 * ENNReal.ofReal (M_p * ((2 : ℝ) ^ α) ^ j) * eLpNorm f q volume := by
                gcongr
                · exact opENorm_lsmul_le
                · exact hLp_piece j
            _ = _ := by rw [one_mul]
    _ = ENNReal.ofReal (∑ j ∈ Finset.range n, M_p * ((2 : ℝ) ^ α) ^ j) * eLpNorm f q volume := by
        rw [← Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun j _ ↦ by positivity]
    _ ≤ ENNReal.ofReal C_sum * eLpNorm f q volume := by gcongr; exact hsum_le n

/-- Dilation scaling of `eLpNorm (Δ (u (r⁻¹ • ·))) p volume`. -/
private lemma eLpNorm_laplacian_comp_inv_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : E → F) {r : ℝ} (hr : r ≠ 0) (p : ℝ≥0∞) :
    eLpNorm (Δ fun y ↦ u (r⁻¹ • y)) p volume =
      ENNReal.ofReal (|r| ^ ((finrank ℝ E : ℝ) / p.toReal - 2)) * eLpNorm (Δ u) p volume := by
  rw [TauCeti.laplacian_comp_smul_right r⁻¹ u,
    show (fun x ↦ (r⁻¹ ^ 2) • Δ u (r⁻¹ • x)) = (r⁻¹ ^ 2) • fun x ↦ Δ u (r⁻¹ • x) from rfl,
    eLpNorm_const_smul, Measure.eLpNorm_comp_inv_smul volume (Δ u) hr p, ← mul_assoc]
  congr 1; rw [Real.eNorm_eq_ofReal_abs, abs_pow, abs_inv, ← ENNReal.ofReal_mul (by positivity),
    Real.rpow_sub (abs_pos.2 hr), Real.rpow_two, inv_pow, ← div_eq_inv_mul]

/-- Dilation scaling of `eLpNorm (Δ (Δ (u (r⁻¹ • ·)))) p volume`. -/
private lemma eLpNorm_biharmonic_comp_inv_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : E → F} (hu : ContDiff ℝ 4 u) {r : ℝ} (hr : r ≠ 0) (p : ℝ≥0∞) :
    eLpNorm (Δ (Δ fun y ↦ u (r⁻¹ • y))) p volume =
      ENNReal.ofReal (|r| ^ ((finrank ℝ E : ℝ) / p.toReal - 4)) * eLpNorm (Δ (Δ u)) p volume := by
  have h2 : Δ (Δ fun y ↦ u (r⁻¹ • y)) = (r⁻¹ ^ 4) • fun x ↦ Δ (Δ u) (r⁻¹ • x) := by
    rw [TauCeti.laplacian_comp_smul_right r⁻¹ u]; ext x
    have hcd : ContDiffAt ℝ 2 (fun y : E ↦ Δ u (r⁻¹ • y)) x :=
      ((hu.laplacian (by norm_num)).comp (contDiff_const_smul r⁻¹)).contDiffAt
    rw [show (fun x ↦ (r⁻¹ ^ 2) • Δ u (r⁻¹ • x)) = (r⁻¹ ^ 2) • fun x ↦ Δ u (r⁻¹ • x) from rfl,
      laplacian_smul (r⁻¹ ^ 2) hcd,
      congrFun (TauCeti.laplacian_comp_smul_right r⁻¹ (Δ u)) x, Pi.smul_apply, smul_smul]
    congr 1; ring
  rw [h2, eLpNorm_const_smul, Measure.eLpNorm_comp_inv_smul volume (Δ (Δ u)) hr p, ← mul_assoc]
  congr 1; rw [Real.eNorm_eq_ofReal_abs, abs_pow, abs_inv, ← ENNReal.ofReal_mul (by positivity),
    Real.rpow_sub (abs_pos.2 hr), show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast,
    inv_pow, ← div_eq_inv_mul]

/-- Dilation scaling for complex Schwartz functions. -/
private def dilateSchwartz (u : 𝓢(E, ℂ)) {r : ℝ} (hr : r ≠ 0) : 𝓢(E, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.smulLeft (Units.mk0 r⁻¹ (inv_ne_zero hr)) : E ≃L[ℝ] E) u

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma coe_dilateSchwartz (u : 𝓢(E, ℂ)) {r : ℝ} (hr : r ≠ 0) :
    (⇑(dilateSchwartz u hr) : E → ℂ) = fun x ↦ u (r⁻¹ • x) := by ext x; simp [dilateSchwartz]

/-- Real-to-complex `eLpNorm` transfer for `u`, `fderiv`, `iteratedFDeriv k`, `Δ`, and `Δ²`. -/
private lemma eLpNorm_postcomp_ofReal_norms (u : 𝓢(E, ℝ)) (k : ℕ) (p : ℝ≥0∞) :
    let v : 𝓢(E, ℂ) := SchwartzMap.postcompCLM Complex.ofRealCLM u
    eLpNorm (v : E → ℂ) p volume = eLpNorm (u : E → ℝ) p volume ∧
    eLpNorm (fderiv ℝ (v : E → ℂ)) p volume = eLpNorm (fderiv ℝ (u : E → ℝ)) p volume ∧
    eLpNorm (iteratedFDeriv ℝ k (v : E → ℂ)) p volume =
      eLpNorm (iteratedFDeriv ℝ k (u : E → ℝ)) p volume ∧
    eLpNorm (Δ (v : E → ℂ)) p volume = eLpNorm (Δ (u : E → ℝ)) p volume ∧
    eLpNorm (Δ (Δ (v : E → ℂ))) p volume = eLpNorm (Δ (Δ (u : E → ℝ))) p volume := by
  intro v
  have hv_coe : (v : E → ℂ) = Complex.ofRealLI ∘ (u : E → ℝ) := funext fun _ ↦ rfl
  have hΔ_eq : ∀ w : 𝓢(E, ℝ),
      (Δ (SchwartzMap.postcompCLM Complex.ofRealCLM w : 𝓢(E, ℂ)) : 𝓢(E, ℂ)) =
        SchwartzMap.postcompCLM Complex.ofRealCLM (Δ w) :=
    fun w ↦ TauCeti.laplacian_postcompCLM Complex.ofRealCLM w
  have hnorm : ∀ w : 𝓢(E, ℝ),
      eLpNorm (SchwartzMap.postcompCLM Complex.ofRealCLM w : E → ℂ) p volume =
        eLpNorm (w : E → ℝ) p volume := fun w ↦
    eLpNorm_congr_norm_ae (SchwartzMap.continuous _).aestronglyMeasurable
      w.continuous.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by simp [SchwartzMap.postcompCLM_apply])
  have hDk : ∀ n, eLpNorm (iteratedFDeriv ℝ n (v : E → ℂ)) p volume =
      eLpNorm (iteratedFDeriv ℝ n (u : E → ℝ)) p volume := fun n ↦
    eLpNorm_congr_norm_ae ((v.smooth ⊤).continuous_iteratedFDeriv (by simp)).aestronglyMeasurable
      ((u.smooth ⊤).continuous_iteratedFDeriv (by simp)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [hv_coe, Complex.ofRealLI.norm_iteratedFDeriv_comp_left
          (u.smooth ⊤).contDiffAt (mod_cast le_top)])
  have hfd : eLpNorm (fderiv ℝ (v : E → ℂ)) p volume = eLpNorm (fderiv ℝ (u : E → ℝ)) p volume :=
    eLpNorm_congr_norm_ae ((v.smooth ⊤).continuous_fderiv (by simp)).aestronglyMeasurable
      ((u.smooth ⊤).continuous_fderiv (by simp)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [← norm_iteratedFDeriv_one (f := (v : E → ℂ)),
          ← norm_iteratedFDeriv_one (f := (u : E → ℝ)), hv_coe,
          Complex.ofRealLI.norm_iteratedFDeriv_comp_left
            (u.smooth ⊤).contDiffAt (mod_cast le_top)])
  refine ⟨hnorm u, hfd, hDk k, ?_, ?_⟩
  · rw [← funext (SchwartzMap.laplacian_apply v), ← funext (SchwartzMap.laplacian_apply u),
      hΔ_eq u]; exact hnorm (Δ u)
  · rw [← funext (SchwartzMap.laplacian_apply v), ← funext (SchwartzMap.laplacian_apply (Δ v)),
      ← funext (SchwartzMap.laplacian_apply u), ← funext (SchwartzMap.laplacian_apply (Δ u)),
      hΔ_eq u, hΔ_eq (Δ u)]; exact hnorm (Δ (Δ u))

end MultiplierKernel

/-! ### Endpoint `Lᵖ` Interpolation for the Laplacian and Biharmonic Operators (`1 ≤ p ≤ ∞`) -/

section EndpointInterpolation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Unit-scale `Lᵖ` bound `‖Du‖_p ≤ C (‖u‖_p + ‖Δu‖_p)` for complex Schwartz functions (`1 ≤ p`). -/
private lemma exists_eLpNorm_fderiv_le_add_laplacian_complex :
    ∃ C : ℝ≥0, ∀ (u : 𝓢(E, ℂ)) {p : ℝ≥0∞}, 1 ≤ p →
      eLpNorm (fderiv ℝ (u : E → ℂ)) p volume ≤
        C * (eLpNorm (u : E → ℂ) p volume + eLpNorm (Δ (u : E → ℂ)) p volume) := by
  let b := stdOrthonormalBasis ℝ E
  choose Ci hCi using (fun i : Fin (finrank ℝ E) ↦ by
    let g : E → ℝ := fun ξ ↦ ⟪ξ, b i⟫_ℝ * (1 + ‖(2 * π) • ξ‖ ^ 2) ^ (-1 : ℝ)
    let m : E → ℂ := fun ξ ↦ (2 * π * Complex.I) * (g ξ : ℂ)
    have hden_cd : ContDiff ℝ ∞ (fun ξ : E ↦ (1 + ‖(2 * π) • ξ‖ ^ 2) ^ (-1 : ℝ)) :=
      (contDiff_const.add ((contDiff_const_smul (2 * π)).norm_sq ℝ)).rpow_const_of_ne
        fun _ ↦ by positivity
    have hlin_cd : ContDiff ℝ ∞ (fun ξ : E ↦ ⟪ξ, b i⟫_ℝ) := contDiff_id.inner ℝ contDiff_const
    have hg_cd : ContDiff ℝ ∞ g := hlin_cd.mul hden_cd
    have hm_tg : m.HasTemperateGrowth := (Function.HasTemperateGrowth.const _).mul
      (Complex.hasTemperateGrowth_ofReal.comp ((by fun_prop :
        (fun ξ : E ↦ ⟪ξ, b i⟫_ℝ).HasTemperateGrowth).mul
        ((Function.hasTemperateGrowth_one_add_norm_sq_rpow E (-1)).comp
          ((2 * π) • ContinuousLinearMap.id ℝ E).hasTemperateGrowth)))
    obtain ⟨C, hC⟩ := exists_eLpNorm_fourierMultiplierCLM_le_of_bracket_symbol
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hg_cd)) hm_tg one_pos (fun k ↦
        exists_norm_iteratedFDeriv_const_mul_ofReal_bracket_le hg_cd _ (by
          obtain ⟨Cg, hCg⟩ := exists_norm_iteratedFDeriv_mul_bracket_le (s₁ := 1) (s₂ := -2) k
            hlin_cd hden_cd
            (fun l _ ↦ ⟨‖innerSL ℝ (b i)‖, fun ξ ↦ by
              rw [show (fun x : E ↦ ⟪x, b i⟫_ℝ) = innerSL ℝ (b i) from
                funext fun x ↦ real_inner_comm _ x]
              exact (innerSL ℝ (b i)).norm_iteratedFDeriv_le_one_add_norm_sq_rpow l ξ⟩)
            (fun l _ ↦ by
              obtain ⟨C, hC⟩ := TauCeti.exists_norm_iteratedFDeriv_one_add_norm_smul_sq_rpow_le
                (E := E) (c := 2 * π) (by positivity) (-1 : ℝ) l
              exact ⟨C, fun ξ ↦ (hC ξ).trans_eq (by congr 2; ring)⟩) k le_rfl
          exact ⟨Cg, fun ξ ↦ (hCg ξ).trans_eq (by congr 2; ring)⟩))
      (p := 1) le_rfl ENNReal.one_ne_top (Or.inr rfl)
    refine ⟨C, fun u {p} hp ↦ ?_⟩
    have hident : ∂_{b i} u = SchwartzMap.fourierMultiplierCLM ℂ m (u - Δ u) := by
      simpa using congrArg 𝓕⁻ (show 𝓕 (∂_{b i} u) =
          𝓕 (SchwartzMap.fourierMultiplierCLM ℂ m (u - Δ u)) from by
        ext ξ
        rw [SchwartzMap.fourier_lineDerivOp_apply, SchwartzMap.fourierMultiplierCLM_apply,
          FourierTransform.fourier_fourierInv_eq, SchwartzMap.smulLeftCLM_apply_apply hm_tg,
          show 𝓕 (u - Δ u) = 𝓕 u - 𝓕 (Δ u) from map_sub (SchwartzMap.fourierTransformCLM ℂ) _ _,
          sub_apply, SchwartzMap.fourier_laplacian_apply]
        simp only [m, g, smul_eq_mul, Complex.real_smul, Complex.ofReal_mul, norm_smul,
          Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * π), mul_pow, Real.rpow_neg_one]
        have hposC : (1 + (2 * (π : ℂ)) ^ 2 * (‖ξ‖ : ℂ) ^ 2) ≠ 0 := by
          exact_mod_cast (by positivity : (1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2 : ℝ) ≠ 0)
        push_cast; linear_combination -(2 * (π : ℂ) * Complex.I * (⟪ξ, b i⟫_ℝ : ℂ) * 𝓕 u ξ) *
          inv_mul_cancel₀ hposC)
    rw [hident]; refine (hC hp (by simp) (u - Δ u)).trans ?_; gcongr
    rw [show (⇑(u - Δ u : 𝓢(E, ℂ)) : E → ℂ) = (u : E → ℂ) - Δ (u : E → ℂ) from by
      ext x; simp [SchwartzMap.laplacian_apply]]
    exact eLpNorm_sub_le hp :
    ∀ i : Fin (finrank ℝ E), ∃ C : ℝ≥0, ∀ (u : 𝓢(E, ℂ)) {p : ℝ≥0∞}, 1 ≤ p →
      eLpNorm (⇑(∂_{b i} u : 𝓢(E, ℂ))) p volume ≤
        C * (eLpNorm (u : E → ℂ) p volume + eLpNorm (Δ (u : E → ℂ)) p volume))
  exact ⟨∑ i, Ci i, fun u {p} hp ↦ eLpNorm_le_sum_nnreal_mul_of_norm_le hp
    ((u.smooth ⊤).continuous_fderiv (by simp)).aestronglyMeasurable
    (fun i ↦ (∂_{b i} u : 𝓢(E, ℂ)).continuous.aestronglyMeasurable)
    (fun x ↦ ((fderiv ℝ (u : E → ℂ) x).opNorm_le_sum_norm_apply_orthonormalBasis b).trans_eq
      (Finset.sum_congr rfl fun i _ ↦ by rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]))
    (fun i ↦ hCi i u hp)⟩

/-- Per-basis-tuple biharmonic resolvent multiplier bound. -/
private lemma exists_eLpNorm_iteratedLineDerivOp_le_biharmonic_resolvent_complex
    {k : ℕ} (hk : k ≤ 3) {p_ker : ℝ≥0∞} (hp_ker : 1 ≤ p_ker) (hp_top : p_ker ≠ ⊤)
    (hcond : ((finrank ℝ E : ℝ) - 1) * p_ker.toReal < finrank ℝ E ∨ p_ker = 1)
    (w : Fin k → E) :
    ∃ C : ℝ≥0, ∀ {q r : ℝ≥0∞}, 1 ≤ q → p_ker⁻¹ + q⁻¹ = 1 + r⁻¹ → ∀ u : 𝓢(E, ℂ),
      eLpNorm (⇑(∂^{w} u : 𝓢(E, ℂ))) r volume ≤
        C * (eLpNorm (u : E → ℂ) q volume + eLpNorm (Δ (Δ (u : E → ℂ))) q volume) := by
  set s : ℝ := 4 - (k : ℝ); have hk_real : (k : ℝ) ≤ 3 := by exact_mod_cast hk
  let c : ℂ := (2 * π * Complex.I) ^ k
  let g : E → ℝ := fun ξ ↦ (∏ j : Fin k, ⟪ξ, w j⟫_ℝ) * (1 + (2 * π) ^ 4 * ‖ξ‖ ^ 4)⁻¹
  let m : E → ℂ := fun ξ ↦ c * (g ξ : ℂ)
  have hprod_cd : ContDiff ℝ ∞ (fun ξ : E ↦ ∏ j : Fin k, ⟪ξ, w j⟫_ℝ) :=
    contDiff_prod fun j _ ↦ contDiff_id.inner ℝ contDiff_const
  have hg_cd : ContDiff ℝ ∞ g := hprod_cd.mul contDiff_inv_one_add_biharmonic_symbol
  have hprod_tg : (fun ξ : E ↦ ∏ j : Fin k, ⟪ξ, w j⟫_ℝ).HasTemperateGrowth := by
    classical
    refine Finset.induction_on (s := (Finset.univ : Finset (Fin k)))
      (by simp) fun a t ha ih ↦ ?_
    simp only [Finset.prod_insert ha]
    exact (by fun_prop : (fun ξ : E ↦ ⟪ξ, w a⟫_ℝ).HasTemperateGrowth).mul ih
  have hm_tg : m.HasTemperateGrowth := (Function.HasTemperateGrowth.const c).mul
    (Complex.hasTemperateGrowth_ofReal.comp
      (hprod_tg.mul hasTemperateGrowth_inv_one_add_biharmonic_symbol))
  obtain ⟨C, hC⟩ := exists_eLpNorm_fourierMultiplierCLM_le_of_bracket_symbol
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hg_cd)) hm_tg (by linarith : 0 < s)
    (fun l ↦ exists_norm_iteratedFDeriv_const_mul_ofReal_bracket_le hg_cd c (by
      obtain ⟨Cg, hCg⟩ := exists_norm_iteratedFDeriv_mul_bracket_le (s₁ := k) (s₂ := -4) l
        hprod_cd contDiff_inv_one_add_biharmonic_symbol
        (exists_norm_iteratedFDeriv_prod_inner_bracket_le w l)
        (fun i _ ↦ exists_norm_iteratedFDeriv_inv_biharmonic_bracket_le i) l le_rfl
      exact ⟨Cg, fun ξ ↦ (hCg ξ).trans_eq (by congr 2; simp only [s]; ring)⟩))
    hp_ker hp_top (hcond.imp (fun hlt ↦ by nlinarith [ENNReal.toReal_nonneg (a := p_ker)]) id)
  refine ⟨C, fun {q r} hq hpqr u ↦ ?_⟩
  have hident : ∂^{w} u = SchwartzMap.fourierMultiplierCLM ℂ m (u + Δ (Δ u)) := by
    simpa using congrArg 𝓕⁻ (show 𝓕 (∂^{w} u) =
        𝓕 (SchwartzMap.fourierMultiplierCLM ℂ m (u + Δ (Δ u))) from by
      ext ξ
      rw [SchwartzMap.fourier_iteratedLineDerivOp_apply, SchwartzMap.fourierMultiplierCLM_apply,
        FourierTransform.fourier_fourierInv_eq, SchwartzMap.smulLeftCLM_apply_apply hm_tg,
        show 𝓕 (u + Δ (Δ u)) = 𝓕 u + 𝓕 (Δ (Δ u)) from
          map_add (SchwartzMap.fourierTransformCLM ℂ) _ _,
        add_apply, SchwartzMap.fourier_laplacian_apply, SchwartzMap.fourier_laplacian_apply]
      simp only [m, c, g, smul_eq_mul, Complex.real_smul, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hposC : (1 + (2 * (π : ℂ)) ^ 4 * (‖ξ‖ : ℂ) ^ 4) ≠ 0 := by
        exact_mod_cast (by positivity : (1 + (2 * π) ^ 4 * ‖ξ‖ ^ 4 : ℝ) ≠ 0)
      push_cast; linear_combination -((2 * (π : ℂ) * Complex.I) ^ k *
        (∏ j : Fin k, (⟪ξ, w j⟫_ℝ : ℂ)) * 𝓕 u ξ) * inv_mul_cancel₀ hposC)
  rw [hident]; refine (hC hq hpqr (u + Δ (Δ u))).trans ?_; gcongr
  rw [show (⇑(u + Δ (Δ u) : 𝓢(E, ℂ)) : E → ℂ) = (u : E → ℂ) + Δ (Δ (u : E → ℂ)) from by
    ext x; simp [SchwartzMap.laplacian_apply, funext (SchwartzMap.laplacian_apply u)]]
  exact eLpNorm_add_le hq

omit [MeasurableSpace E] [BorelSpace E] in
/-- Pointwise orthonormal-basis sum bound for `‖iteratedFDeriv ℝ k u x‖`. -/
private lemma norm_iteratedFDeriv_le_sum_iteratedLineDerivOp (k : ℕ) (u : 𝓢(E, ℂ)) (x : E) :
    ‖iteratedFDeriv ℝ k (u : E → ℂ) x‖ ≤
      ∑ v : Fin k → Fin (finrank ℝ E),
        ‖(∂^{fun j ↦ stdOrthonormalBasis ℝ E (v j)} u : 𝓢(E, ℂ)) x‖ := by
  let b := stdOrthonormalBasis ℝ E
  refine ((iteratedFDeriv ℝ k (u : E → ℂ) x).opNorm_le_sum_norm_apply_orthonormalBasis
    (fun _ : Fin k ↦ b)).trans_eq ?_
  have hcongr : ∀ {I₁ I₂ : Fintype (Fin k → Fin (finrank ℝ E))}
      (f g : (Fin k → Fin (finrank ℝ E)) → ℝ), (∀ v, f v = g v) →
      @Finset.sum _ _ _ (@Finset.univ _ I₁) f = @Finset.sum _ _ _ (@Finset.univ _ I₂) g := by
    intro I₁ I₂ f g hfg; rw [Subsingleton.elim I₁ I₂]; exact Finset.sum_congr rfl fun v _ ↦ hfg v
  exact hcongr _ _ fun v ↦ by rw [SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]

/-- Unified biharmonic resolvent multiplier bound on `iteratedFDeriv ℝ k u`. -/
private lemma exists_eLpNorm_iteratedFDeriv_le_biharmonic_resolvent_complex
    {k : ℕ} (hk : k ≤ 3) {p_ker : ℝ≥0∞} (hp_ker : 1 ≤ p_ker) (hp_top : p_ker ≠ ⊤)
    (hcond : ((finrank ℝ E : ℝ) - 1) * p_ker.toReal < finrank ℝ E ∨ p_ker = 1) :
    ∃ C : ℝ≥0, ∀ {q r : ℝ≥0∞}, 1 ≤ q → p_ker⁻¹ + q⁻¹ = 1 + r⁻¹ → ∀ u : 𝓢(E, ℂ),
      eLpNorm (iteratedFDeriv ℝ k (u : E → ℂ)) r volume ≤
        C * (eLpNorm (u : E → ℂ) q volume + eLpNorm (Δ (Δ (u : E → ℂ))) q volume) := by
  let b := stdOrthonormalBasis ℝ E
  choose Cv hCv using fun v : Fin k → Fin (finrank ℝ E) ↦
    exists_eLpNorm_iteratedLineDerivOp_le_biharmonic_resolvent_complex hk hp_ker hp_top hcond
      (fun j ↦ b (v j))
  exact ⟨∑ v, Cv v, fun {q r} hq hpqr u ↦ eLpNorm_le_sum_nnreal_mul_of_norm_le
    (one_le_of_inv_add_inv_eq hp_ker hq hpqr)
    ((u.smooth ⊤).continuous_iteratedFDeriv (by simp)).aestronglyMeasurable
    (fun v ↦ (∂^{fun j ↦ b (v j)} u : 𝓢(E, ℂ)).continuous.aestronglyMeasurable)
    (norm_iteratedFDeriv_le_sum_iteratedLineDerivOp k u) (fun v ↦ hCv v hq hpqr u)⟩

/-- Scaling helper: from `r^{-m} a ≤ C (b + r^{-k} c)` for all `r > 0` (`m < k`), deduce the
`ε`-weighted interpolation inequality for every `ε > 0`. -/
private lemma eLpNorm_eps_of_unit_scale {a b c : ℝ≥0∞} {C : ℝ≥0} (hC : 0 < (C : ℝ))
    {m k : ℕ} (hmk : m < k)
    (hscale : ∀ r : ℝ, 0 < r →
      ENNReal.ofReal (r ^ (-(m : ℝ))) * a ≤
        (C : ℝ≥0∞) * (b + ENNReal.ofReal (r ^ (-(k : ℝ))) * c))
    {ε : ℝ} (hε : 0 < ε) :
    a ≤ ENNReal.ofReal ε * c +
      ENNReal.ofReal (((C : ℝ) ^ (k : ℝ) / ε ^ (m : ℝ)) ^ ((1 : ℝ) / (k - m : ℕ))) * b := by
  set dkm : ℝ := ((k - m : ℕ) : ℝ)
  have hdkm_pos : 0 < dkm := Nat.cast_pos.2 (Nat.sub_pos_of_lt hmk)
  set r : ℝ := ((C : ℝ) / ε) ^ (1 / dkm); have hr_pos : 0 < r := by positivity
  have hmul := mul_le_mul_of_nonneg_left (hscale r hr_pos)
    (zero_le (a := ENNReal.ofReal (r ^ (m : ℝ))))
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hr_pos, add_neg_cancel,
    Real.rpow_zero, ENNReal.ofReal_one, one_mul, mul_add, mul_add] at hmul
  have hcoef_c : ENNReal.ofReal (r ^ (m : ℝ)) *
      ((C : ℝ≥0∞) * (ENNReal.ofReal (r ^ (-(k : ℝ))) * c)) = ENNReal.ofReal ε * c := by
    rw [← ENNReal.ofReal_coe_nnreal, ← mul_assoc, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]; congr 2
    rw [mul_right_comm, show r ^ (m : ℝ) * r ^ (-(k : ℝ)) = (r ^ dkm)⁻¹ by
        rw [← Real.rpow_add hr_pos, ← Real.rpow_neg hr_pos.le]
        congr 1; simp only [dkm, Nat.cast_sub hmk.le]; ring,
      show r ^ dkm = (C : ℝ) / ε by
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hdkm_pos.ne', Real.rpow_one]]
    field_simp
  have hcoef_b : ENNReal.ofReal (r ^ (m : ℝ)) * ((C : ℝ≥0∞) * b) =
      ENNReal.ofReal (((C : ℝ) ^ (k : ℝ) / ε ^ (m : ℝ)) ^ ((1 : ℝ) / (k - m : ℕ))) * b := by
    rw [← ENNReal.ofReal_coe_nnreal, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]; congr 2
    have hrm : r ^ (m : ℝ) = (((C : ℝ) / ε) ^ (m : ℝ)) ^ (1 / dkm) := by
      rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity), mul_comm]
    have hCeq : (C : ℝ) = ((C : ℝ) ^ dkm) ^ (1 / dkm) := by
      rw [← Real.rpow_mul hC.le, mul_one_div_cancel hdkm_pos.ne', Real.rpow_one]
    calc r ^ (m : ℝ) * (C : ℝ)
        = (((C : ℝ) / ε) ^ (m : ℝ)) ^ (1 / dkm) * ((C : ℝ) ^ dkm) ^ (1 / dkm) := by
            rw [hrm, ← hCeq]
      _ = (((C : ℝ) / ε) ^ (m : ℝ) * (C : ℝ) ^ dkm) ^ (1 / dkm) :=
            (Real.mul_rpow (by positivity) (by positivity)).symm
      _ = ((C : ℝ) ^ (k : ℝ) / ε ^ (m : ℝ)) ^ ((1 : ℝ) / (k - m : ℕ)) := by
            congr 1; rw [Real.div_rpow hC.le hε.le, div_mul_eq_mul_div, ← Real.rpow_add hC,
              show (m : ℝ) + dkm = (k : ℝ) by simp [dkm, Nat.cast_sub hmk.le]]
  rwa [hcoef_c, hcoef_b, add_comm] at hmul

/-- Cancel the dilation Jacobian factor `r ^ (d / p)` from a rescaled `eLpNorm` inequality. -/
private lemma cancel_dilation_jacobian {a b c : ℝ≥0∞} {C : ℝ≥0∞} {r s m k : ℝ} (hr : 0 < r)
    (h : ENNReal.ofReal (r ^ (s - m)) * a ≤
      C * (ENNReal.ofReal (r ^ s) * b + ENNReal.ofReal (r ^ (s - k)) * c)) :
    ENNReal.ofReal (r ^ (-m)) * a ≤ C * (b + ENNReal.ofReal (r ^ (-k)) * c) := by
  have hmul := mul_le_mul_of_nonneg_left h (zero_le (a := ENNReal.ofReal (r ^ (-s))))
  have hcancel : ∀ (t : ℝ) (x : ℝ≥0∞), ENNReal.ofReal (r ^ (-s)) *
      (ENNReal.ofReal (r ^ (s - t)) * x) = ENNReal.ofReal (r ^ (-t)) * x := fun t x ↦ by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hr,
      show -s + (s - t) = -t by ring]
  have hR1 : ENNReal.ofReal (r ^ (-s)) * (ENNReal.ofReal (r ^ s) * b) = b := by
    simpa [sub_zero, neg_zero, Real.rpow_zero] using hcancel 0 b
  rwa [hcancel m a, mul_left_comm, mul_add, hR1, hcancel k c] at hmul

/-- Multiplicative geometric-mean helper from an `ε`-weighted inequality. -/
private lemma eLpNorm_rpow_of_eps {a b c : ℝ≥0∞} {C α : ℝ} (hC : 0 < C) (hα : 0 < α)
    (hb_top : b ≠ ⊤) (hc_top : c ≠ ⊤)
    (heps : ∀ ε : ℝ, 0 < ε → a ≤ ENNReal.ofReal ε * c + ENNReal.ofReal (C / ε ^ α) * b) :
    a ≤ ENNReal.ofReal (2 * C ^ (1 / (α + 1))) *
      c ^ (α / (α + 1)) * b ^ (1 / (α + 1)) := by
  have hα1 : 0 < α + 1 := by linarith
  have ha_zero_of : (∀ δ : ℝ≥0, 0 < δ → a ≤ δ) → a = 0 := fun h ↦
    le_antisymm (ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ by simpa using h δ hδ) zero_le
  by_cases hc0 : c = 0
  · subst hc0
    have ha0 : a = 0 := ha_zero_of fun δ hδ ↦ by
      set ε : ℝ := (C * (b.toReal + 1) / (δ : ℝ)) ^ (1 / α)
      have h1 := heps ε (by positivity); simp only [mul_zero, zero_add] at h1
      rw [← ENNReal.ofReal_toReal hb_top, ← ENNReal.ofReal_mul (by positivity)] at h1
      refine h1.trans ?_
      rw [← ENNReal.ofReal_coe_nnreal]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [show ε ^ α = C * (b.toReal + 1) / (δ : ℝ) by
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one]]
      have : 0 < b.toReal + 1 := by linarith [ENNReal.toReal_nonneg (a := b)]
      exact (mul_le_mul_of_nonneg_left (by linarith : b.toReal ≤ b.toReal + 1)
        (by positivity)).trans_eq (by field_simp)
    simp [ha0]
  · by_cases hb0 : b = 0
    · subst hb0
      have ha0 : a = 0 := ha_zero_of fun δ hδ ↦ by
        set ε : ℝ := (δ : ℝ) / (c.toReal + 1); have hε : 0 < ε := by positivity
        have h1 := heps ε hε; simp only [mul_zero, add_zero] at h1
        rw [← ENNReal.ofReal_toReal hc_top, ← ENNReal.ofReal_mul hε.le] at h1
        refine h1.trans ?_
        rw [← ENNReal.ofReal_coe_nnreal]
        refine ENNReal.ofReal_le_ofReal ?_
        have : 0 < c.toReal + 1 := by linarith [ENNReal.toReal_nonneg (a := c)]
        exact (mul_le_mul_of_nonneg_left (by linarith : c.toReal ≤ c.toReal + 1) hε.le).trans_eq
          (by simp only [ε]; field_simp)
      simp [ha0]
    · have hb_pos : 0 < b.toReal := ENNReal.toReal_pos hb0 hb_top
      have hc_pos : 0 < c.toReal := ENNReal.toReal_pos hc0 hc_top
      set ε : ℝ := (C * b.toReal / c.toReal) ^ (1 / (α + 1)) with hε_def
      have hε : 0 < ε := by positivity
      have h1 := heps ε hε
      rw [← ENNReal.ofReal_toReal hc_top, ← ENNReal.ofReal_toReal hb_top] at h1 ⊢
      rw [← ENNReal.ofReal_mul hε.le, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)] at h1
      rw [ENNReal.ofReal_rpow_of_pos hc_pos, ENNReal.ofReal_rpow_of_pos hb_pos,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
      have hterm1 : ε * c.toReal =
          C ^ (1 / (α + 1)) * c.toReal ^ (α / (α + 1)) * b.toReal ^ (1 / (α + 1)) := by
        rw [hε_def, Real.div_rpow (by positivity) hc_pos.le, Real.mul_rpow hC.le hb_pos.le]
        have hcp : c.toReal / c.toReal ^ (1 / (α + 1)) = c.toReal ^ (α / (α + 1)) := by
          conv_lhs => arg 1; rw [← Real.rpow_one c.toReal]
          rw [← Real.rpow_sub hc_pos]; congr 1; field_simp; ring
        rw [← hcp]; ring
      have hterm2 : C / ε ^ α * b.toReal = ε * c.toReal := by
        have hε_pow : ε ^ (α + 1) = C * b.toReal / c.toReal := by
          rw [hε_def, ← Real.rpow_mul (by positivity), one_div_mul_cancel hα1.ne', Real.rpow_one]
        have hprod : ε ^ α * ε * c.toReal = C * b.toReal := by
          rw [← Real.rpow_add_one hε.ne' α, hε_pow, div_mul_cancel₀ _ hc_pos.ne']
        rw [div_mul_eq_mul_div, div_eq_iff (by positivity : ε ^ α ≠ 0)]; linarith
      linarith

/-- **Endpoint `Lᵖ` Laplacian interpolation (complex Schwartz functions, `1 ≤ p ≤ ∞`).**
There exists `C > 0` depending only on `E` such that for all `u : 𝓢(E, ℂ)`, `1 ≤ p ≤ ∞`, and
`ε > 0`, `‖Du‖_p ≤ ε ‖Δu‖_p + (C / ε) ‖u‖_p`. -/
public theorem exists_eLpNorm_fderiv_le_laplacian_complex :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : 𝓢(E, ℂ)) {p : ℝ≥0∞}, 1 ≤ p → ∀ {ε : ℝ}, 0 < ε →
      eLpNorm (fderiv ℝ (u : E → ℂ)) p volume ≤
        ENNReal.ofReal ε * eLpNorm (Δ (u : E → ℂ)) p volume +
          ENNReal.ofReal (C / ε) * eLpNorm (u : E → ℂ) p volume := by
  obtain ⟨C₀, hC₀⟩ := exists_eLpNorm_fderiv_le_add_laplacian_complex (E := E)
  set C₁ : ℝ≥0 := C₀ + 1
  refine ⟨(C₁ : ℝ) ^ 2, by positivity, fun u {p} hp {ε} hε ↦ ?_⟩
  have hscale : ∀ r : ℝ, 0 < r →
      ENNReal.ofReal (r ^ (-(1 : ℕ) : ℝ)) * eLpNorm (fderiv ℝ (u : E → ℂ)) p volume ≤
        (C₁ : ℝ≥0∞) * (eLpNorm (u : E → ℂ) p volume +
          ENNReal.ofReal (r ^ (-(2 : ℕ) : ℝ)) * eLpNorm (Δ (u : E → ℂ)) p volume) := fun r hr ↦ by
    have hv := (hC₀ (dilateSchwartz u hr.ne') hp).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast le_self_add : (C₀ : ℝ≥0∞) ≤ C₁) zero_le)
    rw [coe_dilateSchwartz, Measure.eLpNorm_fderiv_comp_inv_smul volume (u : E → ℂ) hr.ne' p,
      Measure.eLpNorm_comp_inv_smul volume (u : E → ℂ) hr.ne' p,
      eLpNorm_laplacian_comp_inv_smul (u : E → ℂ) hr.ne' p, abs_of_pos hr] at hv
    simpa only [Nat.cast_one, Nat.cast_ofNat] using cancel_dilation_jacobian hr hv
  refine (eLpNorm_eps_of_unit_scale (by positivity) (m := 1) (k := 2) (by omega) hscale hε).trans_eq
    ?_
  congr 3; simp only [Nat.cast_one, Nat.cast_ofNat, Real.rpow_one, Real.rpow_two,
    show (2 - 1 : ℕ) = 1 by rfl, div_one]

/-- **Endpoint `Lᵖ` Laplacian interpolation (real Schwartz functions, `1 ≤ p ≤ ∞`).**
There exists `C > 0` depending only on `E` such that for all `u : 𝓢(E, ℝ)`, `1 ≤ p ≤ ∞`, and
`ε > 0`, `‖Du‖_p ≤ ε ‖Δu‖_p + (C / ε) ‖u‖_p`. -/
public theorem exists_eLpNorm_fderiv_le_laplacian :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : 𝓢(E, ℝ)) {p : ℝ≥0∞}, 1 ≤ p → ∀ {ε : ℝ}, 0 < ε →
      eLpNorm (fderiv ℝ (u : E → ℝ)) p volume ≤
        ENNReal.ofReal ε * eLpNorm (Δ (u : E → ℝ)) p volume +
          ENNReal.ofReal (C / ε) * eLpNorm (u : E → ℝ) p volume := by
  obtain ⟨C, hC, h⟩ := exists_eLpNorm_fderiv_le_laplacian_complex (E := E)
  refine ⟨C, hC, fun u {p} hp {ε} hε ↦ ?_⟩
  obtain ⟨h0, h1, _, hΔ, _⟩ := eLpNorm_postcomp_ofReal_norms u 0 p
  simpa only [h0, h1, hΔ] using h (SchwartzMap.postcompCLM Complex.ofRealCLM u) hp hε

/-- **Sharp multiplicative endpoint `Lᵖ` Laplacian interpolation (`1 ≤ p ≤ ∞`).**
There exists `C > 0` depending only on `E` such that for all `u : 𝓢(E, ℝ)` and `1 ≤ p ≤ ∞`,
`‖Du‖_p ≤ C ‖Δu‖_p^{1/2} ‖u‖_p^{1/2}`. -/
public theorem exists_eLpNorm_fderiv_le_rpow_laplacian :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : 𝓢(E, ℝ)) {p : ℝ≥0∞}, 1 ≤ p →
      eLpNorm (fderiv ℝ (u : E → ℝ)) p volume ≤
        ENNReal.ofReal C * (eLpNorm (Δ (u : E → ℝ)) p volume) ^ (1 / 2 : ℝ) *
          (eLpNorm (u : E → ℝ) p volume) ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC, h⟩ := exists_eLpNorm_fderiv_le_laplacian (E := E)
  refine ⟨2 * C ^ (1 / 2 : ℝ), by positivity, fun u {p} hp ↦ ?_⟩
  have hΔu_fin : eLpNorm (Δ (u : E → ℝ)) p volume ≠ ⊤ := by
    rw [← funext (SchwartzMap.laplacian_apply u)]
    exact ((Δ u : 𝓢(E, ℝ)).memLp p volume).eLpNorm_ne_top
  refine (eLpNorm_rpow_of_eps (α := 1) hC one_pos (u.memLp p volume).eLpNorm_ne_top hΔu_fin
    fun ε hε ↦ by simpa only [Real.rpow_one] using h u hp hε).trans_eq ?_; norm_num

/-- **Endpoint `Lᵖ` biharmonic third-derivative interpolation (complex Schwartz functions,
`1 ≤ p ≤ ∞`).** There exists `C > 0` depending only on `E` such that for all `u : 𝓢(E, ℂ)`,
`1 ≤ p ≤ ∞`, and `ε > 0`, `‖D³u‖_p ≤ ε ‖Δ²u‖_p + (C / ε³) ‖u‖_p`. -/
public theorem exists_eLpNorm_iteratedFDeriv_three_le_biharmonic_complex :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : 𝓢(E, ℂ)) {p : ℝ≥0∞}, 1 ≤ p → ∀ {ε : ℝ}, 0 < ε →
      eLpNorm (iteratedFDeriv ℝ 3 (u : E → ℂ)) p volume ≤
        ENNReal.ofReal ε * eLpNorm (Δ (Δ (u : E → ℂ))) p volume +
          ENNReal.ofReal (C / ε ^ 3) * eLpNorm (u : E → ℂ) p volume := by
  obtain ⟨C₀, hC₀⟩ := exists_eLpNorm_iteratedFDeriv_le_biharmonic_resolvent_complex (E := E)
    (k := 3) le_rfl (p_ker := 1) le_rfl ENNReal.one_ne_top (Or.inr rfl)
  set C₁ : ℝ≥0 := C₀ + 1
  refine ⟨(C₁ : ℝ) ^ 4, by positivity, fun u {p} hp {ε} hε ↦ ?_⟩
  have hscale : ∀ r : ℝ, 0 < r →
      ENNReal.ofReal (r ^ (-(3 : ℕ) : ℝ)) * eLpNorm (iteratedFDeriv ℝ 3 (u : E → ℂ)) p volume ≤
        (C₁ : ℝ≥0∞) * (eLpNorm (u : E → ℂ) p volume +
          ENNReal.ofReal (r ^ (-(4 : ℕ) : ℝ)) * eLpNorm (Δ (Δ (u : E → ℂ))) p volume) :=
    fun r hr ↦ by
      have hpqr : (1 : ℝ≥0∞)⁻¹ + p⁻¹ = 1 + p⁻¹ := by simp
      have hv := (hC₀ hp hpqr (dilateSchwartz u hr.ne')).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast le_self_add : (C₀ : ℝ≥0∞) ≤ C₁) zero_le)
      rw [coe_dilateSchwartz,
        Measure.eLpNorm_iteratedFDeriv_comp_inv_smul volume ((u.smooth ⊤).of_le (by simp)) hr.ne' p,
        Measure.eLpNorm_comp_inv_smul volume (u : E → ℂ) hr.ne' p,
        eLpNorm_biharmonic_comp_inv_smul ((u.smooth ⊤).of_le (by simp)) hr.ne' p,
        abs_of_pos hr] at hv
      simpa only [Nat.cast_ofNat] using cancel_dilation_jacobian hr hv
  refine (eLpNorm_eps_of_unit_scale (by positivity) (m := 3) (k := 4) (by omega) hscale hε).trans_eq
    ?_
  congr 3; simp only [show (4 - 3 : ℕ) = 1 by rfl, Nat.cast_one, div_one, Real.rpow_one,
    Real.rpow_natCast]

/-- **Endpoint `Lᵖ` biharmonic third-derivative interpolation (real Schwartz functions,
`1 ≤ p ≤ ∞`).** There exists `C > 0` depending only on `E` such that for all `u : 𝓢(E, ℝ)`,
`1 ≤ p ≤ ∞`, and `ε > 0`, `‖D³u‖_p ≤ ε ‖Δ²u‖_p + (C / ε³) ‖u‖_p`. -/
public theorem exists_eLpNorm_iteratedFDeriv_three_le_biharmonic :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : 𝓢(E, ℝ)) {p : ℝ≥0∞}, 1 ≤ p → ∀ {ε : ℝ}, 0 < ε →
      eLpNorm (iteratedFDeriv ℝ 3 (u : E → ℝ)) p volume ≤
        ENNReal.ofReal ε * eLpNorm (Δ (Δ (u : E → ℝ))) p volume +
          ENNReal.ofReal (C / ε ^ 3) * eLpNorm (u : E → ℝ) p volume := by
  obtain ⟨C, hC, h⟩ := exists_eLpNorm_iteratedFDeriv_three_le_biharmonic_complex (E := E)
  refine ⟨C, hC, fun u {p} hp {ε} hε ↦ ?_⟩
  obtain ⟨h0, _, h3, _, hΔ2⟩ := eLpNorm_postcomp_ofReal_norms u 3 p
  simpa only [h0, h3, hΔ2] using h (SchwartzMap.postcompCLM Complex.ofRealCLM u) hp hε

/-- **Sharp multiplicative endpoint `Lᵖ` biharmonic third-derivative interpolation
(`1 ≤ p ≤ ∞`).** There exists `C > 0` depending only on `E` such that for all `u : 𝓢(E, ℝ)` and
`1 ≤ p ≤ ∞`, `‖D³u‖_p ≤ C ‖Δ²u‖_p^{3/4} ‖u‖_p^{1/4}`. -/
public theorem exists_eLpNorm_iteratedFDeriv_three_le_rpow_biharmonic :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : 𝓢(E, ℝ)) {p : ℝ≥0∞}, 1 ≤ p →
      eLpNorm (iteratedFDeriv ℝ 3 (u : E → ℝ)) p volume ≤
        ENNReal.ofReal C * (eLpNorm (Δ (Δ (u : E → ℝ))) p volume) ^ (3 / 4 : ℝ) *
          (eLpNorm (u : E → ℝ) p volume) ^ (1 / 4 : ℝ) := by
  obtain ⟨C, hC, h⟩ := exists_eLpNorm_iteratedFDeriv_three_le_biharmonic (E := E)
  refine ⟨2 * C ^ (1 / 4 : ℝ), by positivity, fun u {p} hp ↦ ?_⟩
  have hΔ2u_fin : eLpNorm (Δ (Δ (u : E → ℝ))) p volume ≠ ⊤ := by
    have hΔR : ∀ w : 𝓢(E, ℝ), (⇑(Δ w : 𝓢(E, ℝ)) : E → ℝ) = Δ (w : E → ℝ) :=
      fun w ↦ funext (SchwartzMap.laplacian_apply w)
    rw [← hΔR u, ← hΔR (Δ u)]; exact ((Δ (Δ u) : 𝓢(E, ℝ)).memLp p volume).eLpNorm_ne_top
  refine (eLpNorm_rpow_of_eps (α := 3) hC (by norm_num) (u.memLp p volume).eLpNorm_ne_top hΔ2u_fin
    fun ε hε ↦ by
      have hpow : ε ^ (3 : ℝ) = ε ^ 3 := by exact_mod_cast Real.rpow_natCast ε 3
      simpa only [hpow] using h u hp hε).trans_eq ?_; norm_num

end EndpointInterpolation

/-! ### Tanabe `L¹ → W^{3,p}` Biharmonic Kernel Embedding -/

section TanabeEmbedding

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Tanabe `L¹ → W^{3,p}` biharmonic kernel embedding (complex Schwartz functions).**
For `k ≤ 3` and `1 ≤ p < ∞` with `(finrank ℝ E - 1) * p.toReal < finrank ℝ E`, there exists
`C > 0` such that `‖Dᵏ u‖_p ≤ C (‖u‖₁ + ‖Δ² u‖₁)` for every `u : 𝓢(E, ℂ)`. -/
public theorem exists_eLpNorm_iteratedFDeriv_le_biharmonic_one_complex
    {k : ℕ} (hk : k ≤ 3) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    (hcond : ((finrank ℝ E : ℝ) - 1) * p.toReal < finrank ℝ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : 𝓢(E, ℂ),
      eLpNorm (iteratedFDeriv ℝ k (u : E → ℂ)) p volume ≤
        ENNReal.ofReal C *
          (eLpNorm (u : E → ℂ) 1 volume + eLpNorm (Δ (Δ (u : E → ℂ))) 1 volume) := by
  obtain ⟨C₀, hC₀⟩ := exists_eLpNorm_iteratedFDeriv_le_biharmonic_resolvent_complex (E := E)
    hk hp hp_top (Or.inl hcond)
  refine ⟨(C₀ : ℝ) + 1, by positivity, fun u ↦ (hC₀ le_rfl (by simp [add_comm]) u).trans ?_⟩
  gcongr; rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **Tanabe `L¹ → W^{3,p}` biharmonic kernel embedding (real Schwartz functions).**
For `k ≤ 3` and `1 ≤ p < ∞` with `(finrank ℝ E - 1) * p.toReal < finrank ℝ E`, there exists
`C > 0` such that `‖Dᵏ u‖_p ≤ C (‖u‖₁ + ‖Δ² u‖₁)` for every `u : 𝓢(E, ℝ)`. -/
public theorem exists_eLpNorm_iteratedFDeriv_le_biharmonic_one
    {k : ℕ} (hk : k ≤ 3) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    (hcond : ((finrank ℝ E : ℝ) - 1) * p.toReal < finrank ℝ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : 𝓢(E, ℝ),
      eLpNorm (iteratedFDeriv ℝ k (u : E → ℝ)) p volume ≤
        ENNReal.ofReal C *
          (eLpNorm (u : E → ℝ) 1 volume + eLpNorm (Δ (Δ (u : E → ℝ))) 1 volume) := by
  obtain ⟨C, hC, h⟩ := exists_eLpNorm_iteratedFDeriv_le_biharmonic_one_complex (E := E)
    hk hp hp_top hcond
  refine ⟨C, hC, fun u ↦ ?_⟩
  obtain ⟨h0, _, _, _, hΔ2⟩ := eLpNorm_postcomp_ofReal_norms u 0 1
  obtain ⟨_, _, hk_eq, _, _⟩ := eLpNorm_postcomp_ofReal_norms u k p
  simpa only [h0, hk_eq, hΔ2] using h (SchwartzMap.postcompCLM Complex.ofRealCLM u)

omit [MeasurableSpace E] [BorelSpace E] in
/-- Pointwise bound `‖Δ² f x‖ ≤ d² ‖D⁴ f x‖` for `C⁴` functions `f : E → ℝ`. -/
private lemma norm_biharmonic_le {f : E → ℝ} (hf : ContDiff ℝ 4 f) (x : E) :
    ‖Δ (Δ f) x‖ ≤ (finrank ℝ E : ℝ) ^ 2 * ‖iteratedFDeriv ℝ 4 f x‖ := by
  have htr_norm : ‖(TauCeti.traceL : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ)‖ ≤ finrank ℝ E :=
    ContinuousLinearMap.opNorm_le_bound _ (Nat.cast_nonneg _) fun H ↦ by
      simpa [TauCeti.traceL_apply] using H.norm_sum_apply_apply_le Finset.univ
        (v := stdOrthonormalBasis ℝ E) fun i _ ↦ ((stdOrthonormalBasis ℝ E).norm_eq_one i).le
  have h2 : ‖fderiv ℝ (fderiv ℝ (Δ f)) x‖ ≤ finrank ℝ E * ‖iteratedFDeriv ℝ 4 f x‖ := by
    have hD2 : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ f)) :=
      (hf.fderiv_right (m := 3) (by norm_num)).fderiv_right (m := 2) (by norm_num)
    rw [← norm_iteratedFDeriv_one (fderiv ℝ (Δ f)), norm_iteratedFDeriv_fderiv,
      show Δ f = TauCeti.traceL ∘ (fderiv ℝ (fderiv ℝ f)) from
        funext (TauCeti.laplacian_eq_traceL f),
      ContinuousLinearMap.iteratedFDeriv_comp_left _ hD2.contDiffAt le_rfl]
    refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
    rw [norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv]
    exact mul_le_mul_of_nonneg_right htr_norm (norm_nonneg _)
  calc ‖Δ (Δ f) x‖ ≤ finrank ℝ E * (finrank ℝ E * ‖iteratedFDeriv ℝ 4 f x‖) :=
        (TauCeti.norm_laplacian_le (Δ f) x).trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
    _ = (finrank ℝ E : ℝ) ^ 2 * ‖iteratedFDeriv ℝ 4 f x‖ := by ring

/-- The `Lᵖ` norm of `Wkp.iteratedGradient j` on an embedded test function equals the `Lᵖ` norm of
its `(j + 1)`-st Fréchet derivative. -/
private lemma eLpNorm_iteratedGradient_ofTestFunctionₗ (j : ℕ) (p : ℝ≥0∞)
    (φ : 𝓓((⊤ : Opens E), ℝ)) :
    eLpNorm (TauCeti.Wkp.iteratedGradient j
      (TauCeti.Wkp.ofTestFunctionₗ (mu := (volume : Measure E)) (p := 1) (j + 1) φ)) p volume =
      eLpNorm (iteratedFDeriv ℝ (j + 1) (φ : E → ℝ)) p volume := by
  have htop : (volume : Measure E).restrict ((⊤ : Opens E) : Set E) = volume := by
    simp [Opens.coe_top]
  have hae : (TauCeti.Wkp.iteratedGradient j
      (TauCeti.Wkp.ofTestFunctionₗ (mu := (volume : Measure E)) (p := 1) (j + 1) φ) :
        E → TauCeti.IteratedGradient E j) =ᵐ[volume]
      TauCeti.iteratedGradientChain (φ : E → ℝ) j := by
    rw [TauCeti.Wkp.iteratedGradient_ofTestFunctionₗ]
    filter_upwards [(TauCeti.iteratedGradientTestFunctionLp_apply_ae (mu := (volume : Measure E))
      (Omega := ⊤) 1 j φ).filter_mono (ae_mono htop.ge)] with x hx
    exact hx.trans (congrFun (TauCeti.iteratedGradientTestFunction_def φ j) x)
  rw [eLpNorm_congr_ae hae]
  exact eLpNorm_congr_norm_ae
    ((TauCeti.contDiff_iteratedGradientTestFunction φ j).continuous.aestronglyMeasurable.congr
      (Eventually.of_forall (congrFun (TauCeti.iteratedGradientTestFunction_def φ j))))
    (φ.contDiff.continuous_iteratedFDeriv (by simp)).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ TauCeti.norm_iteratedGradientChain (φ : E → ℝ) j x)

/-- Transfer a test-function `Lᵖ` bound along a continuous linear map out of `W^{4,1}(E)`. -/
private lemma eLpNorm_clm_le_of_testFunction {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {p : ℝ≥0∞} {M : ℝ}
    (L : TauCeti.Wkp (volume : Measure E) ⊤ 1 4 →L[ℝ]
      Lp G 1 (volume.restrict ((⊤ : Opens E) : Set E)))
    {φ : ℕ → 𝓓((⊤ : Opens E), ℝ)} {u : TauCeti.Wkp (volume : Measure E) ⊤ 1 4}
    (hφ : Tendsto (fun n ↦ TauCeti.Wkp.ofTestFunctionₗ (mu := (volume : Measure E)) (p := 1) 4
      (φ n)) atTop (𝓝 u))
    (hbd : ∀ n, eLpNorm (L (TauCeti.Wkp.ofTestFunctionₗ (mu := (volume : Measure E)) (p := 1) 4
      (φ n))) p volume ≤ ENNReal.ofReal M *
        ‖TauCeti.Wkp.ofTestFunctionₗ (mu := (volume : Measure E)) (p := 1) 4 (φ n)‖ₑ) :
    eLpNorm (L u) p volume ≤ ENNReal.ofReal M * ‖u‖ₑ := by
  obtain ⟨ψ, hψ_strict, hψ_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp ((L.continuous.tendsto u).comp hφ)).exists_seq_tendsto_ae
  have hlim : Tendsto (fun n ↦ ENNReal.ofReal M *
      ‖TauCeti.Wkp.ofTestFunctionₗ (mu := (volume : Measure E)) (p := 1) 4 (φ (ψ n))‖ₑ) atTop
      (𝓝 (ENNReal.ofReal M * ‖u‖ₑ)) :=
    ENNReal.Tendsto.const_mul
      ((continuous_eNorm.continuousAt.tendsto.comp hφ).comp hψ_strict.tendsto_atTop)
      (Or.inr ENNReal.ofReal_ne_top)
  have hm : ∀ w : Lp G 1 (volume.restrict ((⊤ : Opens E) : Set E)),
      AEStronglyMeasurable (w : E → G) volume := fun w ↦ by
    simpa [Opens.coe_top, Measure.restrict_univ] using Lp.aestronglyMeasurable w
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n ↦ hm _) (L u : E → G) (hm (L u))
    (by simpa [Opens.coe_top, Measure.restrict_univ] using hψ_ae)).trans ?_
  exact (Filter.liminf_le_liminf
    (Eventually.of_forall fun n ↦ hbd (ψ n))).trans_eq hlim.liminf_eq

/-- **Tanabe `W^{4,1}(E) → Lᵖ(E)` embedding for whole-space Sobolev functions.**
For `1 ≤ p < ∞` with `(finrank ℝ E - 1) * p.toReal < finrank ℝ E`, there exists `C > 0` such that
every `u ∈ W^{4,1}(E)` has `value 4 u` and its first three weak iterated gradients bounded in
`Lᵖ(E)` by `C ‖u‖_{W^{4,1}(E)}`. -/
public theorem exists_eLpNorm_wkp_le_biharmonic_one
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    (hcond : ((finrank ℝ E : ℝ) - 1) * p.toReal < finrank ℝ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : TauCeti.Wkp (volume : Measure E) ⊤ 1 4,
      eLpNorm (TauCeti.Wkp.value 4 u) p volume ≤ ENNReal.ofReal C * ‖u‖ₑ ∧
      eLpNorm (TauCeti.Wkp.iteratedGradient 0
        (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (TauCeti.Wkp.lowerOrder 3 u)))) p
        volume ≤ ENNReal.ofReal C * ‖u‖ₑ ∧
      eLpNorm (TauCeti.Wkp.iteratedGradient 1
        (TauCeti.Wkp.lowerOrder 2 (TauCeti.Wkp.lowerOrder 3 u))) p volume ≤
        ENNReal.ofReal C * ‖u‖ₑ ∧
      eLpNorm (TauCeti.Wkp.iteratedGradient 2 (TauCeti.Wkp.lowerOrder 3 u)) p volume ≤
        ENNReal.ofReal C * ‖u‖ₑ := by
  choose Ck hCk_pos hCk using fun k : Fin 4 ↦
    exists_eLpNorm_iteratedFDeriv_le_biharmonic_one (E := E) (k := k.1) (by omega) hp hp_top hcond
  set d : ℕ := finrank ℝ E; set Cmax : ℝ := Finset.univ.sup' Finset.univ_nonempty Ck
  have hCmax_pos : 0 < Cmax := lt_of_lt_of_le (hCk_pos 0) (Finset.le_sup' Ck (Finset.mem_univ 0))
  set M : ℝ := Cmax * (1 + (d : ℝ) ^ 2)
  have htest_Dk : ∀ (k : Fin 4) (φ : 𝓓((⊤ : Opens E), ℝ)),
      eLpNorm (iteratedFDeriv ℝ k.1 (φ : E → ℝ)) p volume ≤ ENNReal.ofReal M *
        ‖TauCeti.Wkp.ofTestFunctionₗ (mu := (volume : Measure E)) (p := 1) 4 φ‖ₑ := fun k φ ↦ by
    set uφ := TauCeti.Wkp.ofTestFunctionₗ (mu := (volume : Measure E)) (p := 1) 4 φ
    let s : 𝓢(E, ℝ) := φ.hasCompactSupport.toSchwartzMap (φ.contDiff.of_le (by simp))
    have hs : (s : E → ℝ) = (φ : E → ℝ) := funext (HasCompactSupport.toSchwartzMap_toFun _ _)
    have h0 : eLpNorm (φ : E → ℝ) 1 volume ≤ ‖uφ‖ₑ := by
      rw [← TauCeti.Wkp.enorm_value_ofTestFunctionₗ (mu := (volume : Measure E)) (Omega := ⊤)
        (p := 1) 4 φ]; exact eNorm_le_iff_norm_le.2 (TauCeti.Wkp.norm_value_le 4 uφ)
    have h4 : eLpNorm (iteratedFDeriv ℝ 4 (φ : E → ℝ)) 1 volume ≤ ‖uφ‖ₑ := by
      rw [← TauCeti.Wkp.enorm_iteratedGradient_ofTestFunctionₗ (mu := (volume : Measure E))
        (Omega := ⊤) (p := 1) 3 φ]
      exact eNorm_le_iff_norm_le.2 (TauCeti.Wkp.norm_iteratedGradient_le 3 uφ)
    have hcd4 : ContDiff ℝ (4 : ℕ∞ω) (φ : E → ℝ) := φ.contDiff.of_le (by simp)
    have hΔ2_lp : eLpNorm (Δ (Δ (φ : E → ℝ))) 1 volume ≤
        ENNReal.ofReal ((d : ℝ) ^ 2) * eLpNorm (iteratedFDeriv ℝ 4 (φ : E → ℝ)) 1 volume :=
      eLpNorm_le_mul_eLpNorm_of_ae_le_mul
        ((hcd4.laplacian (m := (2 : ℕ∞ω)) (by norm_num)).laplacian (m := (0 : ℕ∞ω))
          (by norm_num)).continuous.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ norm_biharmonic_le (φ.contDiff.of_le (by simp)) x) 1
    rw [← hs]; refine (hCk k s).trans ?_; rw [hs]
    calc ENNReal.ofReal (Ck k) *
            (eLpNorm (φ : E → ℝ) 1 volume + eLpNorm (Δ (Δ (φ : E → ℝ))) 1 volume)
        ≤ ENNReal.ofReal Cmax * (ENNReal.ofReal (1 + (d : ℝ) ^ 2) * ‖uφ‖ₑ) := by
          gcongr
          · exact Finset.le_sup' Ck (Finset.mem_univ k)
          · calc eLpNorm (φ : E → ℝ) 1 volume + eLpNorm (Δ (Δ (φ : E → ℝ))) 1 volume
                ≤ 1 * ‖uφ‖ₑ + ENNReal.ofReal ((d : ℝ) ^ 2) * ‖uφ‖ₑ := by
                  rw [one_mul]
                  exact add_le_add h0 (hΔ2_lp.trans (mul_le_mul_of_nonneg_left h4 zero_le))
              _ = ENNReal.ofReal (1 + (d : ℝ) ^ 2) * ‖uφ‖ₑ := by
                  rw [← add_mul, ENNReal.ofReal_add zero_le_one (sq_nonneg _), ENNReal.ofReal_one]
      _ = ENNReal.ofReal M * ‖uφ‖ₑ := by rw [← mul_assoc, ← ENNReal.ofReal_mul hCmax_pos.le]
  refine ⟨M, by positivity, fun u ↦ ?_⟩
  obtain ⟨v, hvmem, hvlim⟩ := mem_closure_iff_seq_limit.1
    (TauCeti.Wkp.denseRange_ofTestFunctionₗ_top (mu := (volume : Measure E))
      (p := 1) ENNReal.one_ne_top 4 u)
  choose φ hφ using hvmem
  have hφ_tendsto : Tendsto
      (fun n ↦ TauCeti.Wkp.ofTestFunctionₗ (mu := (volume : Measure E)) (p := 1) 4 (φ n))
      atTop (𝓝 u) := hvlim.congr fun n ↦ (hφ n).symm
  have htop : (volume : Measure E).restrict ((⊤ : Opens E) : Set E) = volume := by
    simp [Opens.coe_top]
  let L0 := TauCeti.Wkp.valueL (mu := (volume : Measure E)) (Omega := ⊤) (p := 1) 4
  let L3 := TauCeti.Wkp.lowerOrderL (mu := (volume : Measure E)) (Omega := ⊤) (p := 1) 3
  let L2 := (TauCeti.Wkp.lowerOrderL (mu := (volume : Measure E)) (Omega := ⊤) (p := 1) 2).comp L3
  let L1 := (TauCeti.Wkp.lowerOrderL (mu := (volume : Measure E)) (Omega := ⊤) (p := 1) 1).comp L2
  let G0 := (TauCeti.Wkp.iteratedGradientL (mu := (volume : Measure E)) (Omega := ⊤) (p := 1)
    0).comp L1
  let G1 := (TauCeti.Wkp.iteratedGradientL (mu := (volume : Measure E)) (Omega := ⊤) (p := 1)
    1).comp L2
  let G2 := (TauCeti.Wkp.iteratedGradientL (mu := (volume : Measure E)) (Omega := ⊤) (p := 1)
    2).comp L3
  have hG0 : ∀ w, G0 w = TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1
      (TauCeti.Wkp.lowerOrder 2 (TauCeti.Wkp.lowerOrder 3 w))) := fun w ↦ by
    change (TauCeti.Wkp.iteratedGradientL 0) ((TauCeti.Wkp.lowerOrderL 1)
      ((TauCeti.Wkp.lowerOrderL 2) ((TauCeti.Wkp.lowerOrderL 3) w))) = _
    rw [TauCeti.Wkp.lowerOrderL_apply, TauCeti.Wkp.lowerOrderL_apply,
      TauCeti.Wkp.lowerOrderL_apply, TauCeti.Wkp.iteratedGradientL_apply]
  have hG1 : ∀ w, G1 w = TauCeti.Wkp.iteratedGradient 1
      (TauCeti.Wkp.lowerOrder 2 (TauCeti.Wkp.lowerOrder 3 w)) := fun w ↦ by
    change (TauCeti.Wkp.iteratedGradientL 1) ((TauCeti.Wkp.lowerOrderL 2)
      ((TauCeti.Wkp.lowerOrderL 3) w)) = _
    rw [TauCeti.Wkp.lowerOrderL_apply, TauCeti.Wkp.lowerOrderL_apply,
      TauCeti.Wkp.iteratedGradientL_apply]
  have hG2 : ∀ w, G2 w = TauCeti.Wkp.iteratedGradient 2 (TauCeti.Wkp.lowerOrder 3 w) := fun w ↦ by
    change (TauCeti.Wkp.iteratedGradientL 2) ((TauCeti.Wkp.lowerOrderL 3) w) = _
    rw [TauCeti.Wkp.lowerOrderL_apply, TauCeti.Wkp.iteratedGradientL_apply]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← TauCeti.Wkp.valueL_apply]
    refine eLpNorm_clm_le_of_testFunction L0 hφ_tendsto fun n ↦ ?_
    have hae : (L0 (TauCeti.Wkp.ofTestFunctionₗ 4 (φ n)) : E → ℝ) =ᵐ[volume] (φ n : E → ℝ) := by
      rw [show L0 (TauCeti.Wkp.ofTestFunctionₗ 4 (φ n)) =
        TauCeti.testFunctionLp (mu := volume) 1 (φ n) from by
          rw [TauCeti.Wkp.valueL_apply, TauCeti.Wkp.value_ofTestFunctionₗ]]
      exact (TauCeti.testFunctionLp_apply_ae (mu := volume) 1 (φ n)).filter_mono (ae_mono htop.ge)
    rw [eLpNorm_congr_ae hae, eLpNorm_congr_norm_ae (φ n).continuous.aestronglyMeasurable
      ((φ n).contDiff.continuous_iteratedFDeriv (by simp)).aestronglyMeasurable
      (Eventually.of_forall fun _ ↦ (norm_iteratedFDeriv_zero).symm)]
    exact htest_Dk 0 (φ n)
  · rw [← hG0 u]; refine eLpNorm_clm_le_of_testFunction G0 hφ_tendsto fun n ↦ ?_
    rw [hG0, TauCeti.Wkp.lowerOrder_ofTestFunctionₗ 3, TauCeti.Wkp.lowerOrder_ofTestFunctionₗ 2,
      TauCeti.Wkp.lowerOrder_ofTestFunctionₗ 1, eLpNorm_iteratedGradient_ofTestFunctionₗ 0 p (φ n)]
    exact htest_Dk 1 (φ n)
  · rw [← hG1 u]; refine eLpNorm_clm_le_of_testFunction G1 hφ_tendsto fun n ↦ ?_
    rw [hG1, TauCeti.Wkp.lowerOrder_ofTestFunctionₗ 3, TauCeti.Wkp.lowerOrder_ofTestFunctionₗ 2,
      eLpNorm_iteratedGradient_ofTestFunctionₗ 1 p (φ n)]
    exact htest_Dk 2 (φ n)
  · rw [← hG2 u]; refine eLpNorm_clm_le_of_testFunction G2 hφ_tendsto fun n ↦ ?_
    rw [hG2, TauCeti.Wkp.lowerOrder_ofTestFunctionₗ 3,
      eLpNorm_iteratedGradient_ofTestFunctionₗ 2 p (φ n)]
    exact htest_Dk 3 (φ n)

end TanabeEmbedding

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` witness in dimension `1`: on `EuclideanSpace ℝ (Fin 1)`, the standard
Gaussian is nonzero and has strictly positive `L¹` norm and `L²` gradient norm. -/
public theorem exists_nontrivial_witness_endpoint_and_tanabe :
    ∃ u : 𝓢(EuclideanSpace ℝ (Fin 1), ℝ),
      0 < eLpNorm (u : EuclideanSpace ℝ (Fin 1) → ℝ) 1 volume ∧
      0 < eLpNorm (fderiv ℝ (u : EuclideanSpace ℝ (Fin 1) → ℝ)) 2 volume := by
  let g : 𝓢(EuclideanSpace ℝ (Fin 1), ℝ) := SchwartzMap.postcompCLM Complex.reCLM
    (SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin 1)) (b := 1) (by simp))
  have hv0 : g 0 = 1 := by simp [g, SchwartzMap.gaussian_apply]
  refine ⟨g, ?_, ?_⟩
  · by_contra h0; push Not at h0
    have h0_eq : g 0 = 0 := congrFun ((g.continuous.ae_eq_iff_eq (volume : Measure _)
      continuous_const).1 ((eLpNorm_eq_zero_iff (p := 1) one_ne_zero).1 (le_antisymm h0 zero_le))) 0
    linarith
  · by_contra h0; push Not at h0
    have hfd0 : fderiv ℝ (g : EuclideanSpace ℝ (Fin 1) → ℝ) = 0 :=
      (((g.smooth ⊤).continuous_fderiv (by simp)).ae_eq_iff_eq (volume : Measure _)
        continuous_const).1 ((eLpNorm_eq_zero_iff (p := 2) two_ne_zero).1 (le_antisymm h0 zero_le))
    have h1 := is_const_of_fderiv_eq_zero ((g.smooth ⊤).differentiable (by simp))
      (fun y ↦ congrFun hfd0 y) (EuclideanSpace.single 0 1) 0
    have hv1 : g (EuclideanSpace.single 0 1) = Real.exp (-1) := by
      have hn : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 := by simp
      simp only [g, SchwartzMap.postcompCLM_apply, SchwartzMap.gaussian_apply, Complex.reCLM_apply,
        hn]
      rw [show -(1 : ℂ) * ((1 : ℝ) : ℂ) ^ 2 = ((-1 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_exp, Complex.ofReal_re]
    rw [hv0, hv1] at h1; linarith [Real.exp_lt_one_iff.2 (neg_lt_zero.2 one_pos)]

/-- Sharpness witness for the Tanabe exponent condition `(d - 1) * p < d`: in dimension `d = 2`,
the critical exponent `p = 2` fails `(2 - 1) * 2 < 2`, while every `1 ≤ p < 2` satisfies it. -/
public theorem tanabe_exponent_sharp_dim_two :
    ¬ (((finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) - 1) * (2 : ℝ≥0∞).toReal <
      finrank ℝ (EuclideanSpace ℝ (Fin 2))) ∧
    ∀ {p : ℝ≥0∞}, 1 ≤ p → p < 2 →
      ((finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) - 1) * p.toReal <
        finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
  simp only [finrank_euclideanSpace_fin, Nat.cast_ofNat]
  refine ⟨by norm_num, fun {p} _ hp2 ↦ ?_⟩
  have : p.toReal < 2 := by simpa using ENNReal.toReal_strict_mono ENNReal.ofNat_ne_top hp2
  linarith

end Witnesses

end TauCeti.PDE
