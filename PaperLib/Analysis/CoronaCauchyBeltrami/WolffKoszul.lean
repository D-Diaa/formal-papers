/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.CircleAverage
public import TauCeti.Analysis.Complex.Wirtinger.Basic
import PaperLib.Analysis.CoronaCauchyBeltrami.WolffGreen
import PaperLib.Analysis.CoronaCauchyBeltrami.WolffCarleson
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic

/-!
# Koszul Partition of Unity and Wolff's `H¹₀`-Duality Estimate

This module implements the Koszul `∂̄` setup and Wolff's `H¹₀`-duality bound for Carleson's corona
theorem on the open unit disc `Metric.ball (0 : ℂ) 1`:

1. **Koszul partition of unity and pointwise Wirtinger bounds**: for a holomorphic tuple `f` on
   `ball 0 R` (`1 < R`) with `max_m ‖f m z‖ ≥ δ`, we define `koszulPhi f j = conj (f j) / S`
   (where `S = ∑ m, ‖f m‖²`), `koszulDbarPhi f k = ∂̄(koszulPhi f k)`, and
   `koszulG f j k = koszulPhi f j * koszulDbarPhi f k`, proving `ContDiffOn ℝ 2` smoothness and
   the sharp pointwise bounds `‖G j k‖ ≤ (2 / δ^3) A` and `‖∂(G j k)‖ ≤ (6 / δ^4) A^2` where
   `A = √(∑ m, ‖f'_m‖²)`.
2. **Wolff's `H¹₀` duality bound (`Complex.norm_circleAverage_mul_le_wolffDualConst`)**: given a
   `C²` solution `a` to `∂̄ a = koszulG f j k` on `closedBall 0 r₁` (`1 < r₁ < R`), combining
   Green's identity (`integral_laplacian_mul_log_inv_eq`), Cauchy–Schwarz, Littlewood–Paley energy
   (`littlewood_paley_energy_le`), and Carleson embedding (`carleson_wolff_embedding`) gives
   `‖circleAverage (a * q) 0 1‖ ≤ wolffDualConst n δ * circleAverage ‖q‖ 0 1` for every entire `q`
   with `q 0 = 0`.
-/

namespace Complex

open MeasureTheory Metric Real Filter Topology Set
open scoped ComplexConjugate ENNReal Laplacian

/-! ### Section 1: Integral Cauchy–Schwarz and Wirtinger derivative helpers -/

/-- Elementary real Cauchy–Schwarz inequality for set integrals via the quadratic discriminant. -/
private theorem integral_mul_le_sqrt_mul_sqrt {F G : ℂ → ℝ} {s : Set ℂ}
    (hF : IntegrableOn (fun z ↦ F z ^ 2) s)
    (hG : IntegrableOn (fun z ↦ G z ^ 2) s)
    (hFG : IntegrableOn (fun z ↦ F z * G z) s) :
    (∫ z in s, F z * G z) ≤
      Real.sqrt (∫ z in s, F z ^ 2) * Real.sqrt (∫ z in s, G z ^ 2) := by
  set A := ∫ z in s, F z ^ 2
  set B := ∫ z in s, F z * G z
  set C := ∫ z in s, G z ^ 2
  have hA_nn : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hC_nn : 0 ≤ C := integral_nonneg fun _ ↦ sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ A - 2 * t * B + t ^ 2 * C := by
    intro t
    have h1 : 0 ≤ ∫ z in s, (F z - t * G z) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : (fun z ↦ (F z - t * G z) ^ 2) =
        fun z ↦ (F z ^ 2 - (2 * t) * (F z * G z)) + t ^ 2 * G z ^ 2 := by
      funext z; ring
    have hsub : IntegrableOn (fun z ↦ F z ^ 2 - (2 * t) * (F z * G z)) s :=
      hF.sub (hFG.const_mul (2 * t))
    rw [hexp, integral_add hsub (hG.const_mul (t ^ 2)),
      integral_sub hF (hFG.const_mul (2 * t)), integral_const_mul, integral_const_mul] at h1
    exact h1
  have hsq : B ^ 2 ≤ A * C := by
    rcases eq_or_lt_of_le hC_nn with hC0 | hCpos
    · have hB0 : B = 0 := by
        by_contra hB
        have h := hquad ((A + 1) / (2 * B))
        rw [← hC0, mul_zero, add_zero] at h
        have hsimp : 2 * ((A + 1) / (2 * B)) * B = A + 1 := by field_simp [hB]
        linarith
      rw [hB0, ← hC0]; norm_num
    · have h := hquad (B / C)
      have hsimp : A - 2 * (B / C) * B + (B / C) ^ 2 * C = A - B ^ 2 / C := by
        field_simp [hCpos.ne']; ring
      rw [hsimp] at h
      have hdiv : B ^ 2 / C ≤ A := by linarith
      exact (div_le_iff₀ hCpos).mp hdiv
  rw [← Real.sqrt_mul hA_nn]
  exact Real.le_sqrt_of_sq_le hsq

private lemma wirtingerDeriv_mul_apply_one {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    TauCeti.wirtingerDeriv (fun w ↦ f w * g w) z 1 =
      f z * TauCeti.wirtingerDeriv g z 1 + TauCeti.wirtingerDeriv f z 1 * g z := by
  simpa only [smul_eq_mul] using TauCeti.wirtingerDeriv_smul_apply hf hg 1

/-- Product rule for `∂̄` applied to `1 : ℂ`. -/
public lemma conjWirtingerDeriv_mul_apply_one {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    TauCeti.conjWirtingerDeriv (fun w ↦ f w * g w) z 1 =
      f z * TauCeti.conjWirtingerDeriv g z 1 + TauCeti.conjWirtingerDeriv f z 1 * g z := by
  simpa only [smul_eq_mul] using TauCeti.conjWirtingerDeriv_smul_apply hf hg 1

private lemma wirtingerDeriv_fun_sum_apply_one {ι : Type*} (s : Finset ι) {g : ι → ℂ → ℂ}
    {z : ℂ} (h : ∀ i ∈ s, DifferentiableAt ℝ (g i) z) :
    TauCeti.wirtingerDeriv (fun w ↦ ∑ i ∈ s, g i w) z 1 =
      ∑ i ∈ s, TauCeti.wirtingerDeriv (g i) z 1 := by
  simp only [TauCeti.wirtingerDeriv_apply, fderiv_fun_sum h, sum_apply,
    Finset.sum_sub_distrib, ← Finset.smul_sum]

private lemma wirtingerDeriv_inv_ofReal {S : ℂ → ℝ} {z : ℂ}
    (hS : DifferentiableAt ℝ S z) (hS0 : S z ≠ 0) :
    TauCeti.wirtingerDeriv (fun w ↦ (((S w)⁻¹ : ℝ) : ℂ)) z 1 =
      -(((S z ^ 2)⁻¹ : ℝ) : ℂ) * TauCeti.wirtingerDeriv (fun w ↦ (S w : ℂ)) z 1 := by
  have hinv : HasDerivAt (fun t : ℝ ↦ t⁻¹) (-(S z ^ 2)⁻¹) (S z) := hasDerivAt_inv hS0
  rw [wirtingerDeriv_ofReal_comp_real hinv.differentiableAt hS, hinv.deriv,
    Complex.ofReal_neg]

private lemma conjWirtingerDeriv_inv_ofReal {S : ℂ → ℝ} {z : ℂ}
    (hS : DifferentiableAt ℝ S z) (hS0 : S z ≠ 0) :
    TauCeti.conjWirtingerDeriv (fun w ↦ (((S w)⁻¹ : ℝ) : ℂ)) z 1 =
      -(((S z ^ 2)⁻¹ : ℝ) : ℂ) * TauCeti.conjWirtingerDeriv (fun w ↦ (S w : ℂ)) z 1 := by
  have hinv : HasDerivAt (fun t : ℝ ↦ t⁻¹) (-(S z ^ 2)⁻¹) (S z) := hasDerivAt_inv hS0
  rw [conjWirtingerDeriv_ofReal_comp_real hinv.differentiableAt hS, hinv.deriv,
    Complex.ofReal_neg]

private lemma wirtingerDeriv_inv_sq_ofReal {S : ℂ → ℝ} {z : ℂ}
    (hS : DifferentiableAt ℝ S z) (hS0 : S z ≠ 0) :
    TauCeti.wirtingerDeriv (fun w ↦ (((S w ^ 2)⁻¹ : ℝ) : ℂ)) z 1 =
      -(((2 * (S z ^ 3)⁻¹ : ℝ) : ℂ)) * TauCeti.wirtingerDeriv (fun w ↦ (S w : ℂ)) z 1 := by
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * S z) (S z) := by
    simpa [pow_one] using hasDerivAt_pow 2 (S z)
  have hinv : HasDerivAt (fun t : ℝ ↦ (t ^ 2)⁻¹) (-(2 * S z) / (S z ^ 2) ^ 2) (S z) :=
    hsq.inv (pow_ne_zero 2 hS0)
  have hval : -(2 * S z) / (S z ^ 2) ^ 2 = -(2 * (S z ^ 3)⁻¹) := by
    field_simp [hS0]
  rw [wirtingerDeriv_ofReal_comp_real hinv.differentiableAt hS, hinv.deriv, hval,
    Complex.ofReal_neg]

/-! ### Section 2: Koszul partition of unity, `G_{j,k}`, smoothness, and pointwise bounds -/

section Koszul

private noncomputable def koszulDenom {n : ℕ} (f : Fin n → ℂ → ℂ) (z : ℂ) : ℝ :=
  ∑ m : Fin n, ‖f m z‖ ^ 2

/-- Koszul partition of unity `φ_j = conj (f_j) / ∑ m, ‖f_m‖²`. -/
public noncomputable def koszulPhi {n : ℕ} (f : Fin n → ℂ → ℂ) (j : Fin n) (z : ℂ) : ℂ :=
  conj (f j z) * (((koszulDenom f z)⁻¹ : ℝ) : ℂ)

private noncomputable def koszulDS {n : ℕ} (f : Fin n → ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑ m : Fin n, deriv (f m) z * conj (f m z)

private noncomputable def koszulDbarS {n : ℕ} (f : Fin n → ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑ m : Fin n, f m z * conj (deriv (f m) z)

/-- Explicit formula for `∂̄(koszulPhi f k)`. -/
public noncomputable def koszulDbarPhi {n : ℕ} (f : Fin n → ℂ → ℂ) (k : Fin n) (z : ℂ) : ℂ :=
  conj (deriv (f k) z) * (((koszulDenom f z)⁻¹ : ℝ) : ℂ) -
    conj (f k z) * koszulDbarS f z * (((koszulDenom f z ^ 2)⁻¹ : ℝ) : ℂ)

/-- Koszul `∂̄`-data `G_{j,k} = φ_j · ∂̄ φ_k`. -/
public noncomputable def koszulG {n : ℕ} (f : Fin n → ℂ → ℂ) (j k : Fin n) (z : ℂ) : ℂ :=
  koszulPhi f j z * koszulDbarPhi f k z

/-- Product characterization of `koszulG`. -/
@[simp] public lemma koszulG_eq_mul {n : ℕ} (f : Fin n → ℂ → ℂ) (j k : Fin n) (z : ℂ) :
    koszulG f j k z = koszulPhi f j z * koszulDbarPhi f k z := by
  unfold koszulG; rfl

private lemma delta_sq_le_koszulDenom {n : ℕ} {δ : ℝ} (hδ : 0 < δ) {f : Fin n → ℂ → ℂ} {z : ℂ}
    (hlow : ∃ m : Fin n, δ ≤ ‖f m z‖) :
    δ ^ 2 ≤ koszulDenom f z := by
  obtain ⟨m, hm⟩ := hlow
  have h1 : δ ^ 2 ≤ ‖f m z‖ ^ 2 := by nlinarith [norm_nonneg (f m z)]
  have h2 : ‖f m z‖ ^ 2 ≤ ∑ i : Fin n, ‖f i z‖ ^ 2 :=
    Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖f i z‖) (Finset.mem_univ m)
  exact h1.trans h2

private lemma koszulDenom_ne_zero {n : ℕ} {δ : ℝ} (hδ : 0 < δ) {f : Fin n → ℂ → ℂ} {z : ℂ}
    (hlow : ∃ m : Fin n, δ ≤ ‖f m z‖) :
    koszulDenom f z ≠ 0 :=
  (lt_of_lt_of_le (sq_pos_of_pos hδ) (delta_sq_le_koszulDenom hδ hlow)).ne'

/-- Partition-of-unity identity `∑ j, f j z * koszulPhi f j z = 1`. -/
public lemma sum_mul_koszulPhi_eq_one {n : ℕ} {δ : ℝ} (hδ : 0 < δ) {f : Fin n → ℂ → ℂ} {z : ℂ}
    (hlow : ∃ m : Fin n, δ ≤ ‖f m z‖) :
    ∑ j : Fin n, f j z * koszulPhi f j z = 1 := by
  have hS : koszulDenom f z ≠ 0 := koszulDenom_ne_zero hδ hlow
  have hterm : ∀ j : Fin n, f j z * koszulPhi f j z =
      (((‖f j z‖ ^ 2 : ℝ) : ℂ)) * (((koszulDenom f z)⁻¹ : ℝ) : ℂ) := fun j ↦ by
    simp only [koszulPhi, ← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [hterm, ← Finset.sum_mul, ← Complex.ofReal_sum]
  change (koszulDenom f z : ℂ) * (((koszulDenom f z)⁻¹ : ℝ) : ℂ) = 1
  rw [← Complex.ofReal_mul, mul_inv_cancel₀ hS, Complex.ofReal_one]

/-- Pointwise bound `‖koszulPhi f j z‖ ≤ δ⁻¹`. -/
public lemma norm_koszulPhi_le_inv_delta {n : ℕ} {δ : ℝ} (hδ : 0 < δ) {f : Fin n → ℂ → ℂ}
    (j : Fin n) {z : ℂ} (hlow : ∃ m : Fin n, δ ≤ ‖f m z‖) :
    ‖koszulPhi f j z‖ ≤ δ⁻¹ := by
  set S := koszulDenom f z
  have hS_ge : δ ^ 2 ≤ S := delta_sq_le_koszulDenom hδ hlow
  have hS_pos : 0 < S := lt_of_lt_of_le (sq_pos_of_pos hδ) hS_ge
  have hs_ge : δ ≤ Real.sqrt S := by
    rw [← Real.sqrt_sq hδ.le]; exact Real.sqrt_le_sqrt hS_ge
  have hfj_le : ‖f j z‖ ≤ Real.sqrt S :=
    Real.le_sqrt_of_sq_le
      (Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖f i z‖) (Finset.mem_univ j))
  rw [koszulPhi, norm_mul, Complex.norm_conj, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr hS_pos.le)]
  calc ‖f j z‖ * S⁻¹
      ≤ Real.sqrt S * (Real.sqrt S ^ 2)⁻¹ := by
        rw [Real.sq_sqrt hS_pos.le]
        exact mul_le_mul_of_nonneg_right hfj_le (inv_nonneg.mpr hS_pos.le)
    _ = (Real.sqrt S)⁻¹ := by
        have hsp : 0 < Real.sqrt S := Real.sqrt_pos.mpr hS_pos
        field_simp [hsp.ne']
    _ ≤ δ⁻¹ := inv_anti₀ hδ hs_ge

private lemma contDiffOn_koszulDenom {n : ℕ} {R : ℝ} {f : Fin n → ℂ → ℂ}
    (hf : ∀ m, DifferentiableOn ℂ (f m) (ball (0 : ℂ) R)) :
    ContDiffOn ℝ 2 (koszulDenom f) (ball (0 : ℂ) R) := by
  have heq : koszulDenom f = fun w ↦ ∑ m : Fin n, Complex.reCLM (f m w * conj (f m w)) := by
    funext w
    simp only [koszulDenom, Complex.reCLM_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_re]
  rw [heq]
  refine ContDiffOn.sum fun m _ ↦ ?_
  have hfm : ContDiffOn ℝ 2 (f m) (ball (0 : ℂ) R) := fun z hz ↦
    ((hf m).analyticOnNhd isOpen_ball z hz).contDiffAt.restrict_scalars ℝ |>.contDiffWithinAt
  exact Complex.reCLM.contDiff.comp_contDiffOn
    (hfm.mul (Complex.conjCLE.contDiff.comp_contDiffOn hfm))

private lemma differentiableAt_koszulDenom {n : ℕ} {R : ℝ} {f : Fin n → ℂ → ℂ}
    (hf : ∀ m, DifferentiableOn ℂ (f m) (ball (0 : ℂ) R)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) R) :
    DifferentiableAt ℝ (koszulDenom f) z :=
  ((contDiffOn_koszulDenom hf).contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by norm_num)

private lemma differentiableAt_inv_koszulDenom {n : ℕ} {δ R : ℝ} (hδ : 0 < δ)
    {f : Fin n → ℂ → ℂ} (hf : ∀ m, DifferentiableOn ℂ (f m) (ball (0 : ℂ) R))
    (hlow : ∀ z ∈ ball (0 : ℂ) R, ∃ m, δ ≤ ‖f m z‖) {z : ℂ} (hz : z ∈ ball (0 : ℂ) R) :
    DifferentiableAt ℝ (fun w ↦ (((koszulDenom f w)⁻¹ : ℝ) : ℂ)) z :=
  Complex.ofRealCLM.differentiableAt.comp z
    ((differentiableAt_koszulDenom hf hz).inv (koszulDenom_ne_zero hδ (hlow z hz)))

private lemma differentiableAt_koszulDbarS {n : ℕ} {R : ℝ} {f : Fin n → ℂ → ℂ}
    (hf : ∀ m, DifferentiableOn ℂ (f m) (ball (0 : ℂ) R)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) R) :
    DifferentiableAt ℝ (koszulDbarS f) z := by
  refine DifferentiableAt.fun_sum fun m _ ↦ ?_
  have hfm : DifferentiableAt ℝ (f m) z :=
    ((hf m).differentiableAt (isOpen_ball.mem_nhds hz)).restrictScalars ℝ
  have hdfm : DifferentiableAt ℝ (deriv (f m)) z :=
    (((hf m).analyticOnNhd isOpen_ball z hz).deriv.differentiableAt).restrictScalars ℝ
  exact hfm.mul (Complex.conjCLE.differentiableAt.comp z hdfm)

/-- Real differentiability of `koszulPhi f j` on `ball 0 R`. -/
public lemma differentiableAt_koszulPhi {n : ℕ} {δ R : ℝ} (hδ : 0 < δ) {f : Fin n → ℂ → ℂ}
    (hf : ∀ m, DifferentiableOn ℂ (f m) (ball (0 : ℂ) R))
    (hlow : ∀ z ∈ ball (0 : ℂ) R, ∃ m, δ ≤ ‖f m z‖) (j : Fin n) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) R) :
    DifferentiableAt ℝ (koszulPhi f j) z := by
  have hfj : DifferentiableAt ℝ (f j) z :=
    ((hf j).differentiableAt (isOpen_ball.mem_nhds hz)).restrictScalars ℝ
  exact (Complex.conjCLE.differentiableAt.comp z hfj).mul
    (differentiableAt_inv_koszulDenom hδ hf hlow hz)

/-- Continuity of `koszulPhi f j` on `closedBall 0 1` when `1 < R`. -/
public lemma continuousOn_koszulPhi {n : ℕ} {δ R : ℝ} (hδ : 0 < δ) (hR : 1 < R)
    {f : Fin n → ℂ → ℂ} (hf : ∀ m, DifferentiableOn ℂ (f m) (ball (0 : ℂ) R))
    (hlow : ∀ z ∈ ball (0 : ℂ) R, ∃ m, δ ≤ ‖f m z‖) (j : Fin n) :
    ContinuousOn (koszulPhi f j) (closedBall (0 : ℂ) 1) := by
  have hcl : closedBall (0 : ℂ) 1 ⊆ ball (0 : ℂ) R := closedBall_subset_ball hR
  have hS_cont := (contDiffOn_koszulDenom hf).continuousOn.mono hcl
  exact (Complex.conjCLE.continuous.comp_continuousOn ((hf j).continuousOn.mono hcl)).mul
    (Complex.ofRealCLM.continuous.comp_continuousOn
      (hS_cont.inv₀ fun w hw ↦ koszulDenom_ne_zero hδ (hlow w (hcl hw))))

/-- `C²` smoothness of `koszulG f j k` on `ball 0 R`. -/
public lemma contDiffOn_koszulG {n : ℕ} {δ R : ℝ} (hδ : 0 < δ) {f : Fin n → ℂ → ℂ}
    (hf : ∀ m, DifferentiableOn ℂ (f m) (ball (0 : ℂ) R))
    (hlow : ∀ z ∈ ball (0 : ℂ) R, ∃ m, δ ≤ ‖f m z‖) (j k : Fin n) :
    ContDiffOn ℝ 2 (koszulG f j k) (ball (0 : ℂ) R) := by
  have hf_cd : ∀ m, ContDiffOn ℝ 2 (f m) (ball (0 : ℂ) R) := fun m z hz ↦
    ((hf m).analyticOnNhd isOpen_ball z hz).contDiffAt.restrict_scalars ℝ |>.contDiffWithinAt
  have hdf_cd : ∀ m, ContDiffOn ℝ 2 (deriv (f m)) (ball (0 : ℂ) R) := fun m z hz ↦
    (((hf m).analyticOnNhd isOpen_ball z hz).deriv.contDiffAt.restrict_scalars ℝ).contDiffWithinAt
  have hS_cd : ContDiffOn ℝ 2 (koszulDenom f) (ball (0 : ℂ) R) := contDiffOn_koszulDenom hf
  have hS_ne : ∀ z ∈ ball (0 : ℂ) R, koszulDenom f z ≠ 0 := fun z hz ↦
    koszulDenom_ne_zero hδ (hlow z hz)
  have hinv_cd : ContDiffOn ℝ 2 (fun w ↦ (((koszulDenom f w)⁻¹ : ℝ) : ℂ)) (ball (0 : ℂ) R) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (hS_cd.inv hS_ne)
  have hinv2_cd :
      ContDiffOn ℝ 2 (fun w ↦ (((koszulDenom f w ^ 2)⁻¹ : ℝ) : ℂ)) (ball (0 : ℂ) R) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((hS_cd.pow 2).inv fun z hz ↦ pow_ne_zero 2 (hS_ne z hz))
  have hphi_cd : ContDiffOn ℝ 2 (koszulPhi f j) (ball (0 : ℂ) R) :=
    (Complex.conjCLE.contDiff.comp_contDiffOn (hf_cd j)).mul hinv_cd
  have hdbarS_cd : ContDiffOn ℝ 2 (koszulDbarS f) (ball (0 : ℂ) R) :=
    ContDiffOn.sum fun m _ ↦
      (hf_cd m).mul (Complex.conjCLE.contDiff.comp_contDiffOn (hdf_cd m))
  have hdbarPhi_cd : ContDiffOn ℝ 2 (koszulDbarPhi f k) (ball (0 : ℂ) R) :=
    ((Complex.conjCLE.contDiff.comp_contDiffOn (hdf_cd k)).mul hinv_cd).sub
      (((Complex.conjCLE.contDiff.comp_contDiffOn (hf_cd k)).mul hdbarS_cd).mul hinv2_cd)
  exact hphi_cd.mul hdbarPhi_cd

private lemma wirtingerDeriv_koszulDenom {n : ℕ} {R : ℝ} {f : Fin n → ℂ → ℂ}
    (hf : ∀ m, DifferentiableOn ℂ (f m) (ball (0 : ℂ) R)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) R) :
    TauCeti.wirtingerDeriv (fun w ↦ (koszulDenom f w : ℂ)) z 1 = koszulDS f z := by
  have heq : (fun w ↦ (koszulDenom f w : ℂ)) = fun w ↦ ∑ m : Fin n, f m w * conj (f m w) := by
    funext w
    simp only [koszulDenom, Complex.ofReal_sum, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [heq, wirtingerDeriv_fun_sum_apply_one]
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hfm : DifferentiableAt ℂ (f m) z := (hf m).differentiableAt (isOpen_ball.mem_nhds hz)
    have hcm : DifferentiableAt ℝ (fun w ↦ conj (f m w)) z :=
      Complex.conjCLE.differentiableAt.comp z (hfm.restrictScalars ℝ)
    have h1 : fderiv ℂ (f m) z 1 = deriv (f m) z := rfl
    rw [wirtingerDeriv_mul_apply_one (hfm.restrictScalars ℝ) hcm,
      wirtingerDeriv_conj_holomorphic hfm, hfm.wirtingerDeriv_eq_fderiv, h1,
      mul_zero, zero_add]
  · intro m _
    have hfm : DifferentiableAt ℝ (f m) z :=
      ((hf m).differentiableAt (isOpen_ball.mem_nhds hz)).restrictScalars ℝ
    exact hfm.mul (Complex.conjCLE.differentiableAt.comp z hfm)

private lemma conjWirtingerDeriv_koszulDenom {n : ℕ} {R : ℝ} {f : Fin n → ℂ → ℂ}
    (hf : ∀ m, DifferentiableOn ℂ (f m) (ball (0 : ℂ) R)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) R) :
    TauCeti.conjWirtingerDeriv (fun w ↦ (koszulDenom f w : ℂ)) z 1 = koszulDbarS f z := by
  have heq : (fun w ↦ (koszulDenom f w : ℂ)) = fun w ↦ ∑ m : Fin n, f m w * conj (f m w) := by
    funext w
    simp only [koszulDenom, Complex.ofReal_sum, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [heq, TauCeti.conjWirtingerDeriv_fun_sum]
  · simp only [sum_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hfm : DifferentiableAt ℂ (f m) z := (hf m).differentiableAt (isOpen_ball.mem_nhds hz)
    have hcm : DifferentiableAt ℝ (fun w ↦ conj (f m w)) z :=
      Complex.conjCLE.differentiableAt.comp z (hfm.restrictScalars ℝ)
    rw [conjWirtingerDeriv_mul_apply_one (hfm.restrictScalars ℝ) hcm,
      conjWirtingerDeriv_conj_holomorphic hfm, hfm.conjWirtingerDeriv_eq_zero]
    simp
  · intro m _
    have hfm : DifferentiableAt ℝ (f m) z :=
      ((hf m).differentiableAt (isOpen_ball.mem_nhds hz)).restrictScalars ℝ
    exact hfm.mul (Complex.conjCLE.differentiableAt.comp z hfm)

/-- `∂̄(koszulPhi f k) = koszulDbarPhi f k` on `ball 0 R`. -/
public lemma conjWirtingerDeriv_koszulPhi {n : ℕ} {δ R : ℝ} (hδ : 0 < δ) {f : Fin n → ℂ → ℂ}
    (hf : ∀ m, DifferentiableOn ℂ (f m) (ball (0 : ℂ) R))
    (hlow : ∀ z ∈ ball (0 : ℂ) R, ∃ m, δ ≤ ‖f m z‖) (k : Fin n) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) R) :
    TauCeti.conjWirtingerDeriv (koszulPhi f k) z 1 = koszulDbarPhi f k z := by
  have hfk : DifferentiableAt ℂ (f k) z := (hf k).differentiableAt (isOpen_ball.mem_nhds hz)
  have hck : DifferentiableAt ℝ (fun w ↦ conj (f k w)) z :=
    Complex.conjCLE.differentiableAt.comp z (hfk.restrictScalars ℝ)
  have hphi_eq : koszulPhi f k = fun w ↦ conj (f k w) * (((koszulDenom f w)⁻¹ : ℝ) : ℂ) := rfl
  rw [hphi_eq, conjWirtingerDeriv_mul_apply_one hck
    (differentiableAt_inv_koszulDenom hδ hf hlow hz),
    conjWirtingerDeriv_inv_ofReal (differentiableAt_koszulDenom hf hz)
      (koszulDenom_ne_zero hδ (hlow z hz)),
    conjWirtingerDeriv_koszulDenom hf hz,
    conjWirtingerDeriv_conj_holomorphic hfk]
  simp only [koszulDbarPhi]
  ring

/-- `∑ k, f k z * koszulDbarPhi f k z = 0` on `ball 0 R`. -/
public lemma sum_mul_koszulDbarPhi_eq_zero {n : ℕ} {δ R : ℝ} (hδ : 0 < δ) {f : Fin n → ℂ → ℂ}
    (hf : ∀ m, DifferentiableOn ℂ (f m) (ball (0 : ℂ) R))
    (hlow : ∀ z ∈ ball (0 : ℂ) R, ∃ m, δ ≤ ‖f m z‖) {z : ℂ} (hz : z ∈ ball (0 : ℂ) R) :
    ∑ k : Fin n, f k z * koszulDbarPhi f k z = 0 := by
  have hf_at : ∀ m, DifferentiableAt ℂ (f m) z := fun m ↦
    (hf m).differentiableAt (isOpen_ball.mem_nhds hz)
  have hphi_at : ∀ m, DifferentiableAt ℝ (koszulPhi f m) z := fun m ↦
    differentiableAt_koszulPhi hδ hf hlow m hz
  have hmul : ∀ k ∈ (Finset.univ : Finset (Fin n)),
      DifferentiableAt ℝ (fun w ↦ f k w * koszulPhi f k w) z := fun k _ ↦
    ((hf_at k).restrictScalars ℝ).mul (hphi_at k)
  have hev : (fun w ↦ ∑ k : Fin n, f k w * koszulPhi f k w) =ᶠ[𝓝 z] fun _ ↦ (1 : ℂ) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact sum_mul_koszulPhi_eq_one hδ (hlow w hw)
  have h0 : TauCeti.conjWirtingerDeriv (fun w ↦ ∑ k : Fin n, f k w * koszulPhi f k w) z 1 = 0 := by
    rw [hev.conjWirtingerDeriv_eq]; simp
  rw [TauCeti.conjWirtingerDeriv_fun_sum hmul] at h0
  simp only [sum_apply] at h0
  rw [← h0]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [conjWirtingerDeriv_mul_apply_one ((hf_at k).restrictScalars ℝ) (hphi_at k),
    (hf_at k).conjWirtingerDeriv_eq_zero, conjWirtingerDeriv_koszulPhi hδ hf hlow k hz]
  simp

private lemma wirtingerDeriv_koszulPhi {n : ℕ} {δ R : ℝ} (hδ : 0 < δ) {f : Fin n → ℂ → ℂ}
    (hf : ∀ m, DifferentiableOn ℂ (f m) (ball (0 : ℂ) R))
    (hlow : ∀ z ∈ ball (0 : ℂ) R, ∃ m, δ ≤ ‖f m z‖) (j : Fin n) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) R) :
    TauCeti.wirtingerDeriv (koszulPhi f j) z 1 =
      -conj (f j z) * koszulDS f z * (((koszulDenom f z ^ 2)⁻¹ : ℝ) : ℂ) := by
  have hfj : DifferentiableAt ℂ (f j) z := (hf j).differentiableAt (isOpen_ball.mem_nhds hz)
  have hcj : DifferentiableAt ℝ (fun w ↦ conj (f j w)) z :=
    Complex.conjCLE.differentiableAt.comp z (hfj.restrictScalars ℝ)
  have hphi_eq : koszulPhi f j = fun w ↦ conj (f j w) * (((koszulDenom f w)⁻¹ : ℝ) : ℂ) := rfl
  rw [hphi_eq, wirtingerDeriv_mul_apply_one hcj
    (differentiableAt_inv_koszulDenom hδ hf hlow hz),
    wirtingerDeriv_inv_ofReal (differentiableAt_koszulDenom hf hz)
      (koszulDenom_ne_zero hδ (hlow z hz)),
    wirtingerDeriv_koszulDenom hf hz,
    wirtingerDeriv_conj_holomorphic hfj]
  ring

private lemma wirtingerDeriv_koszulDbarS {n : ℕ} {R : ℝ} {f : Fin n → ℂ → ℂ}
    (hf : ∀ m, DifferentiableOn ℂ (f m) (ball (0 : ℂ) R)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) R) :
    TauCeti.wirtingerDeriv (koszulDbarS f) z 1 =
      (((∑ m : Fin n, ‖deriv (f m) z‖ ^ 2 : ℝ) : ℂ)) := by
  have hS_eq : koszulDbarS f = fun w ↦ ∑ m : Fin n, f m w * conj (deriv (f m) w) := rfl
  rw [hS_eq, wirtingerDeriv_fun_sum_apply_one, Complex.ofReal_sum]
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hfm : DifferentiableAt ℂ (f m) z := (hf m).differentiableAt (isOpen_ball.mem_nhds hz)
    have hdfm : DifferentiableAt ℂ (deriv (f m)) z :=
      ((hf m).analyticOnNhd isOpen_ball z hz).deriv.differentiableAt
    have hcd : DifferentiableAt ℝ (fun w ↦ conj (deriv (f m) w)) z :=
      Complex.conjCLE.differentiableAt.comp z (hdfm.restrictScalars ℝ)
    have h1 : fderiv ℂ (f m) z 1 = deriv (f m) z := rfl
    rw [wirtingerDeriv_mul_apply_one (hfm.restrictScalars ℝ) hcd,
      wirtingerDeriv_conj_holomorphic hdfm, hfm.wirtingerDeriv_eq_fderiv, h1,
      mul_zero, zero_add, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  · intro m _
    have hfm : DifferentiableAt ℝ (f m) z :=
      ((hf m).differentiableAt (isOpen_ball.mem_nhds hz)).restrictScalars ℝ
    have hdfm : DifferentiableAt ℝ (deriv (f m)) z :=
      (((hf m).analyticOnNhd isOpen_ball z hz).deriv.differentiableAt).restrictScalars ℝ
    exact hfm.mul (Complex.conjCLE.differentiableAt.comp z hdfm)

private lemma wirtingerDeriv_koszulDbarPhi {n : ℕ} {δ R : ℝ} (hδ : 0 < δ) {f : Fin n → ℂ → ℂ}
    (hf : ∀ m, DifferentiableOn ℂ (f m) (ball (0 : ℂ) R))
    (hlow : ∀ z ∈ ball (0 : ℂ) R, ∃ m, δ ≤ ‖f m z‖) (k : Fin n) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) R) :
    TauCeti.wirtingerDeriv (koszulDbarPhi f k) z 1 =
      -conj (deriv (f k) z) * koszulDS f z * (((koszulDenom f z ^ 2)⁻¹ : ℝ) : ℂ) -
        conj (f k z) * (((∑ m : Fin n, ‖deriv (f m) z‖ ^ 2 : ℝ) : ℂ)) *
          (((koszulDenom f z ^ 2)⁻¹ : ℝ) : ℂ) +
        2 * conj (f k z) * koszulDbarS f z * koszulDS f z *
          (((koszulDenom f z ^ 3)⁻¹ : ℝ) : ℂ) := by
  have hS_ne : koszulDenom f z ≠ 0 := koszulDenom_ne_zero hδ (hlow z hz)
  have hS_diff : DifferentiableAt ℝ (koszulDenom f) z := differentiableAt_koszulDenom hf hz
  have hfk : DifferentiableAt ℂ (f k) z := (hf k).differentiableAt (isOpen_ball.mem_nhds hz)
  have hdfk : DifferentiableAt ℂ (deriv (f k)) z :=
    ((hf k).analyticOnNhd isOpen_ball z hz).deriv.differentiableAt
  have hinv_diff := differentiableAt_inv_koszulDenom hδ hf hlow hz
  have hinv2_diff : DifferentiableAt ℝ (fun w ↦ (((koszulDenom f w ^ 2)⁻¹ : ℝ) : ℂ)) z :=
    Complex.ofRealCLM.differentiableAt.comp z ((hS_diff.pow 2).inv (pow_ne_zero 2 hS_ne))
  have hdbarS_diff := differentiableAt_koszulDbarS hf hz
  have hc_fk : DifferentiableAt ℝ (fun w ↦ conj (f k w)) z :=
    Complex.conjCLE.differentiableAt.comp z (hfk.restrictScalars ℝ)
  have hc_dfk : DifferentiableAt ℝ (fun w ↦ conj (deriv (f k) w)) z :=
    Complex.conjCLE.differentiableAt.comp z (hdfk.restrictScalars ℝ)
  have hprod_diff : DifferentiableAt ℝ (fun w ↦ conj (f k w) * koszulDbarS f w) z :=
    hc_fk.mul hdbarS_diff
  have hsub := TauCeti.wirtingerDeriv_sub
    (g₁ := fun w ↦ conj (deriv (f k) w) * (((koszulDenom f w)⁻¹ : ℝ) : ℂ))
    (g₂ := fun w ↦ (conj (f k w) * koszulDbarS f w) * (((koszulDenom f w ^ 2)⁻¹ : ℝ) : ℂ))
    (hc_dfk.mul hinv_diff) (hprod_diff.mul hinv2_diff)
  have hfun : koszulDbarPhi f k =
      (fun w ↦ conj (deriv (f k) w) * (((koszulDenom f w)⁻¹ : ℝ) : ℂ)) -
      (fun w ↦ (conj (f k w) * koszulDbarS f w) * (((koszulDenom f w ^ 2)⁻¹ : ℝ) : ℂ)) := rfl
  have h1 : TauCeti.wirtingerDeriv (koszulDbarPhi f k) z 1 =
      TauCeti.wirtingerDeriv
        (fun w ↦ conj (deriv (f k) w) * (((koszulDenom f w)⁻¹ : ℝ) : ℂ)) z 1 -
      TauCeti.wirtingerDeriv
        (fun w ↦ (conj (f k w) * koszulDbarS f w) * (((koszulDenom f w ^ 2)⁻¹ : ℝ) : ℂ)) z 1 := by
    rw [hfun, hsub, sub_apply]
  rw [h1, wirtingerDeriv_mul_apply_one hc_dfk hinv_diff,
    wirtingerDeriv_mul_apply_one hprod_diff hinv2_diff,
    wirtingerDeriv_mul_apply_one hc_fk hdbarS_diff,
    wirtingerDeriv_conj_holomorphic hdfk,
    wirtingerDeriv_conj_holomorphic hfk,
    wirtingerDeriv_inv_ofReal hS_diff hS_ne,
    wirtingerDeriv_inv_sq_ofReal hS_diff hS_ne,
    wirtingerDeriv_koszulDenom hf hz,
    wirtingerDeriv_koszulDbarS hf hz]
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

/-- Pointwise bounds on `‖koszulG f j k z‖` and `‖∂(koszulG f j k) z 1‖`. -/
private lemma norm_koszulG_and_wirtingerDeriv_le {n : ℕ} {δ R : ℝ} (hδ : 0 < δ)
    {f : Fin n → ℂ → ℂ} (hf : ∀ m, DifferentiableOn ℂ (f m) (ball (0 : ℂ) R))
    (hlow : ∀ z ∈ ball (0 : ℂ) R, ∃ m, δ ≤ ‖f m z‖) (j k : Fin n) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) R) :
    ‖koszulG f j k z‖ ≤ (2 / δ ^ 3) * Real.sqrt (∑ m : Fin n, ‖deriv (f m) z‖ ^ 2) ∧
      ‖TauCeti.wirtingerDeriv (koszulG f j k) z 1‖ ≤
        (6 / δ ^ 4) * ∑ m : Fin n, ‖deriv (f m) z‖ ^ 2 := by
  set S := koszulDenom f z
  set s := Real.sqrt S
  set A2 := ∑ m : Fin n, ‖deriv (f m) z‖ ^ 2
  set A := Real.sqrt A2
  have hS_ge : δ ^ 2 ≤ S := delta_sq_le_koszulDenom hδ (hlow z hz)
  have hS_pos : 0 < S := lt_of_lt_of_le (sq_pos_of_pos hδ) hS_ge
  have hs_ge : δ ≤ s := by
    rw [← Real.sqrt_sq hδ.le]
    exact Real.sqrt_le_sqrt hS_ge
  have hs_pos : 0 < s := lt_of_lt_of_le hδ hs_ge
  have hs_sq : s ^ 2 = S := Real.sq_sqrt hS_pos.le
  have hA2_nn : 0 ≤ A2 := Finset.sum_nonneg fun m _ ↦ sq_nonneg _
  have hA_nn : 0 ≤ A := Real.sqrt_nonneg _
  have hA_sq : A ^ 2 = A2 := Real.sq_sqrt hA2_nn
  have hf_le_s : ∀ m : Fin n, ‖f m z‖ ≤ s := fun m ↦
    Real.le_sqrt_of_sq_le
      (Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖f i z‖) (Finset.mem_univ m))
  have hdf_le_A : ∀ m : Fin n, ‖deriv (f m) z‖ ≤ A := fun m ↦
    Real.le_sqrt_of_sq_le
      (Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖deriv (f i) z‖) (Finset.mem_univ m))
  have hcs : (∑ m : Fin n, ‖deriv (f m) z‖ * ‖f m z‖) ≤ A * s := by
    have h : (∑ i : Fin n, ‖deriv (f i) z‖ * ‖f i z‖) ^ 2 ≤ A2 * S :=
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
        (fun m ↦ ‖deriv (f m) z‖) (fun m ↦ ‖f m z‖)
    have hnn : 0 ≤ ∑ m : Fin n, ‖deriv (f m) z‖ * ‖f m z‖ :=
      Finset.sum_nonneg fun m _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
    rw [← hA_sq, ← hs_sq] at h
    nlinarith [mul_nonneg hA_nn hs_pos.le]
  have hDS_le : ‖koszulDS f z‖ ≤ A * s := by
    calc ‖koszulDS f z‖
        ≤ ∑ m : Fin n, ‖deriv (f m) z * conj (f m z)‖ := norm_sum_le _ _
      _ = ∑ m : Fin n, ‖deriv (f m) z‖ * ‖f m z‖ := by simp
      _ ≤ A * s := hcs
  have hDbarS_le : ‖koszulDbarS f z‖ ≤ A * s := by
    calc ‖koszulDbarS f z‖
        ≤ ∑ m : Fin n, ‖f m z * conj (deriv (f m) z)‖ := norm_sum_le _ _
      _ = ∑ m : Fin n, ‖deriv (f m) z‖ * ‖f m z‖ := by simp [mul_comm]
      _ ≤ A * s := hcs
  have hphi_le : ‖koszulPhi f j z‖ ≤ s⁻¹ := by
    rw [koszulPhi, norm_mul, Complex.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hS_pos.le)]
    calc ‖f j z‖ * S⁻¹ ≤ s * (s ^ 2)⁻¹ := by
          rw [hs_sq]; exact mul_le_mul_of_nonneg_right (hf_le_s j) (inv_nonneg.mpr hS_pos.le)
      _ = s⁻¹ := by field_simp [hs_pos.ne']
  have hdbarPhi_le : ‖koszulDbarPhi f k z‖ ≤ 2 * A / s ^ 2 := by
    have h1 := norm_sub_le
      (conj (deriv (f k) z) * (((S⁻¹ : ℝ) : ℂ)))
      (conj (f k z) * koszulDbarS f z * (((S ^ 2)⁻¹ : ℝ) : ℂ))
    simp only [norm_mul, Complex.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hS_pos.le),
      Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg S))] at h1
    have ht1 : ‖deriv (f k) z‖ * S⁻¹ ≤ A / s ^ 2 := by
      rw [← hs_sq, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (hdf_le_A k) (by positivity)
    have ht2 : ‖f k z‖ * ‖koszulDbarS f z‖ * (S ^ 2)⁻¹ ≤ A / s ^ 2 := by
      have hnum : ‖f k z‖ * ‖koszulDbarS f z‖ ≤ s * (A * s) :=
        mul_le_mul (hf_le_s k) hDbarS_le (norm_nonneg _) hs_pos.le
      calc ‖f k z‖ * ‖koszulDbarS f z‖ * (S ^ 2)⁻¹
          ≤ s * (A * s) * ((s ^ 2) ^ 2)⁻¹ := by
            rw [hs_sq]; exact mul_le_mul_of_nonneg_right hnum (by positivity)
        _ = A / s ^ 2 := by field_simp [hs_pos.ne']
    calc ‖koszulDbarPhi f k z‖
        ≤ ‖deriv (f k) z‖ * S⁻¹ + ‖f k z‖ * ‖koszulDbarS f z‖ * (S ^ 2)⁻¹ := h1
      _ ≤ A / s ^ 2 + A / s ^ 2 := add_le_add ht1 ht2
      _ = 2 * A / s ^ 2 := by ring
  have hG_le : ‖koszulG f j k z‖ ≤ (2 / δ ^ 3) * A := by
    have hs3 : δ ^ 3 ≤ s ^ 3 := pow_le_pow_left₀ hδ.le hs_ge 3
    calc ‖koszulG f j k z‖
        = ‖koszulPhi f j z‖ * ‖koszulDbarPhi f k z‖ := norm_mul _ _
      _ ≤ s⁻¹ * (2 * A / s ^ 2) :=
          mul_le_mul hphi_le hdbarPhi_le (norm_nonneg _) (inv_nonneg.mpr hs_pos.le)
      _ = (2 / s ^ 3) * A := by field_simp [hs_pos.ne']
      _ ≤ (2 / δ ^ 3) * A := by gcongr
  have hdphi_le : ‖TauCeti.wirtingerDeriv (koszulPhi f j) z 1‖ ≤ A / s ^ 2 := by
    rw [wirtingerDeriv_koszulPhi hδ hf hlow j hz, norm_mul, norm_mul, norm_neg, Complex.norm_conj,
      Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg S))]
    have hnum : ‖f j z‖ * ‖koszulDS f z‖ ≤ s * (A * s) :=
      mul_le_mul (hf_le_s j) hDS_le (norm_nonneg _) hs_pos.le
    calc ‖f j z‖ * ‖koszulDS f z‖ * (S ^ 2)⁻¹
        ≤ s * (A * s) * ((s ^ 2) ^ 2)⁻¹ := by
          rw [hs_sq]; exact mul_le_mul_of_nonneg_right hnum (by positivity)
      _ = A / s ^ 2 := by field_simp [hs_pos.ne']
  have hddbarPhi_le : ‖TauCeti.wirtingerDeriv (koszulDbarPhi f k) z 1‖ ≤ 4 * A2 / s ^ 3 := by
    rw [wirtingerDeriv_koszulDbarPhi hδ hf hlow k hz]
    have htri :
        ‖-conj (deriv (f k) z) * koszulDS f z * (((S ^ 2)⁻¹ : ℝ) : ℂ) -
            conj (f k z) * (A2 : ℂ) * (((S ^ 2)⁻¹ : ℝ) : ℂ) +
          2 * conj (f k z) * koszulDbarS f z * koszulDS f z * (((S ^ 3)⁻¹ : ℝ) : ℂ)‖ ≤
        ‖-conj (deriv (f k) z) * koszulDS f z * (((S ^ 2)⁻¹ : ℝ) : ℂ)‖ +
          ‖conj (f k z) * (A2 : ℂ) * (((S ^ 2)⁻¹ : ℝ) : ℂ)‖ +
          ‖2 * conj (f k z) * koszulDbarS f z * koszulDS f z * (((S ^ 3)⁻¹ : ℝ) : ℂ)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    simp only [norm_mul, norm_neg, Complex.norm_conj, Complex.norm_real, Complex.norm_ofNat,
      Real.norm_of_nonneg hA2_nn,
      Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg S)),
      Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg hS_pos.le 3))] at htri
    have ht1 : ‖deriv (f k) z‖ * ‖koszulDS f z‖ * (S ^ 2)⁻¹ ≤ A2 / s ^ 3 := by
      have hnum : ‖deriv (f k) z‖ * ‖koszulDS f z‖ ≤ A * (A * s) :=
        mul_le_mul (hdf_le_A k) hDS_le (norm_nonneg _) hA_nn
      calc ‖deriv (f k) z‖ * ‖koszulDS f z‖ * (S ^ 2)⁻¹
          ≤ A * (A * s) * ((s ^ 2) ^ 2)⁻¹ := by
            rw [hs_sq]; exact mul_le_mul_of_nonneg_right hnum (by positivity)
        _ = A ^ 2 / s ^ 3 := by field_simp [hs_pos.ne']
        _ = A2 / s ^ 3 := by rw [hA_sq]
    have ht2 : ‖f k z‖ * A2 * (S ^ 2)⁻¹ ≤ A2 / s ^ 3 := by
      calc ‖f k z‖ * A2 * (S ^ 2)⁻¹
          ≤ s * A2 * ((s ^ 2) ^ 2)⁻¹ := by
            rw [hs_sq]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hf_le_s k) hA2_nn) (by positivity)
        _ = A2 / s ^ 3 := by field_simp [hs_pos.ne']
    have ht3 : 2 * ‖f k z‖ * ‖koszulDbarS f z‖ * ‖koszulDS f z‖ * (S ^ 3)⁻¹ ≤ 2 * A2 / s ^ 3 := by
      have h1 : ‖f k z‖ * ‖koszulDbarS f z‖ ≤ s * (A * s) :=
        mul_le_mul (hf_le_s k) hDbarS_le (norm_nonneg _) hs_pos.le
      have h2 : ‖f k z‖ * ‖koszulDbarS f z‖ * ‖koszulDS f z‖ ≤ (s * (A * s)) * (A * s) :=
        mul_le_mul h1 hDS_le (norm_nonneg _) (by positivity)
      calc 2 * ‖f k z‖ * ‖koszulDbarS f z‖ * ‖koszulDS f z‖ * (S ^ 3)⁻¹
          = 2 * (‖f k z‖ * ‖koszulDbarS f z‖ * ‖koszulDS f z‖) * (S ^ 3)⁻¹ := by ring
        _ ≤ 2 * ((s * (A * s)) * (A * s)) * ((s ^ 2) ^ 3)⁻¹ := by
            rw [hs_sq]
            exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 2 * A ^ 2 / s ^ 3 := by field_simp [hs_pos.ne']
        _ = 2 * A2 / s ^ 3 := by rw [hA_sq]
    exact htri.trans ((add_le_add (add_le_add ht1 ht2) ht3).trans_eq (by ring))
  have hdG_le : ‖TauCeti.wirtingerDeriv (koszulG f j k) z 1‖ ≤ (6 / δ ^ 4) * A2 := by
    have hphi_diff := differentiableAt_koszulPhi hδ hf hlow j hz
    have hdbarPhi_diff : DifferentiableAt ℝ (koszulDbarPhi f k) z := by
      have hS_diff := differentiableAt_koszulDenom hf hz
      have hfk : DifferentiableAt ℝ (f k) z :=
        ((hf k).differentiableAt (isOpen_ball.mem_nhds hz)).restrictScalars ℝ
      have hdfk : DifferentiableAt ℝ (deriv (f k)) z :=
        (((hf k).analyticOnNhd isOpen_ball z hz).deriv.differentiableAt).restrictScalars ℝ
      exact ((Complex.conjCLE.differentiableAt.comp z hdfk).mul
          (differentiableAt_inv_koszulDenom hδ hf hlow hz)).sub
        (((Complex.conjCLE.differentiableAt.comp z hfk).mul
          (differentiableAt_koszulDbarS hf hz)).mul
          (Complex.ofRealCLM.differentiableAt.comp z
            ((hS_diff.pow 2).inv (pow_ne_zero 2 hS_pos.ne'))))
    have hG_eq : koszulG f j k = fun w ↦ koszulPhi f j w * koszulDbarPhi f k w := rfl
    rw [hG_eq, wirtingerDeriv_mul_apply_one hphi_diff hdbarPhi_diff]
    have htri :
        ‖koszulPhi f j z * TauCeti.wirtingerDeriv (koszulDbarPhi f k) z 1 +
            TauCeti.wirtingerDeriv (koszulPhi f j) z 1 * koszulDbarPhi f k z‖ ≤
          ‖koszulPhi f j z‖ * ‖TauCeti.wirtingerDeriv (koszulDbarPhi f k) z 1‖ +
            ‖TauCeti.wirtingerDeriv (koszulPhi f j) z 1‖ * ‖koszulDbarPhi f k z‖ :=
      (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
    have hs4 : δ ^ 4 ≤ s ^ 4 := pow_le_pow_left₀ hδ.le hs_ge 4
    calc ‖koszulPhi f j z * TauCeti.wirtingerDeriv (koszulDbarPhi f k) z 1 +
            TauCeti.wirtingerDeriv (koszulPhi f j) z 1 * koszulDbarPhi f k z‖
        ≤ ‖koszulPhi f j z‖ * ‖TauCeti.wirtingerDeriv (koszulDbarPhi f k) z 1‖ +
            ‖TauCeti.wirtingerDeriv (koszulPhi f j) z 1‖ * ‖koszulDbarPhi f k z‖ := htri
      _ ≤ s⁻¹ * (4 * A2 / s ^ 3) + (A / s ^ 2) * (2 * A / s ^ 2) :=
          add_le_add
            (mul_le_mul hphi_le hddbarPhi_le (norm_nonneg _) (inv_nonneg.mpr hs_pos.le))
            (mul_le_mul hdphi_le hdbarPhi_le (norm_nonneg _) (by positivity))
      _ = 4 * A2 / s ^ 4 + 2 * A ^ 2 / s ^ 4 := by field_simp [hs_pos.ne']
      _ = (6 / s ^ 4) * A2 := by rw [hA_sq]; ring
      _ ≤ (6 / δ ^ 4) * A2 := by gcongr
  exact ⟨hG_le, hdG_le⟩

end Koszul

/-! ### Section 3: Wolff's `H¹₀` duality bound for smooth `∂̄` solutions -/

/-- The Wolff `H¹₀`-duality constant depending only on `n` and `δ`. -/
public noncomputable def wolffDualConst (n : ℕ) (δ : ℝ) : ℝ :=
  (2 / π) * ((6 / δ ^ 4) * (n : ℝ) * wolffCarlesonConst +
    (2 / δ ^ 3) * Real.sqrt (2 * π * (n : ℝ) * wolffCarlesonConst))

/-- Nonnegativity of `wolffDualConst`. -/
public lemma wolffDualConst_nonneg (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    0 ≤ wolffDualConst n δ := by
  unfold wolffDualConst
  have := wolffCarlesonConst_pos
  positivity

/-- **Wolff's `H¹₀` duality estimate.** If `a` is `C²` on `ℂ` and satisfies
`∂̄ a = koszulG f j k` on `closedBall 0 r₁` (`1 < r₁ < R`), then for every entire function
`q : ℂ → ℂ` with `q 0 = 0`,
`‖circleAverage (a * q) 0 1‖ ≤ wolffDualConst n δ * circleAverage ‖q‖ 0 1`. -/
public theorem norm_circleAverage_mul_le_wolffDualConst {n : ℕ} {δ R r₁ : ℝ}
    (hδ : 0 < δ) (hr₁ : 1 < r₁) (hr₁R : r₁ < R)
    {f : Fin n → ℂ → ℂ} (hf : ∀ m, DifferentiableOn ℂ (f m) (ball (0 : ℂ) R))
    (hbound : ∀ m, ∀ z ∈ closedBall (0 : ℂ) 1, ‖f m z‖ ≤ 1)
    (hlow : ∀ z ∈ ball (0 : ℂ) R, ∃ m, δ ≤ ‖f m z‖)
    {j k : Fin n} {a : ℂ → ℂ} (ha : ContDiff ℝ 2 a)
    (ha_eq : ∀ z ∈ closedBall (0 : ℂ) r₁, TauCeti.conjWirtingerDeriv a z 1 = koszulG f j k z)
    {q : ℂ → ℂ} (hq : Differentiable ℂ q) (hq0 : q 0 = 0) :
    ‖Real.circleAverage (fun ζ ↦ a ζ * q ζ) 0 1‖ ≤
      wolffDualConst n δ * Real.circleAverage (fun ζ ↦ ‖q ζ‖) 0 1 := by
  set Cq := Real.circleAverage (fun ζ ↦ ‖q ζ‖) 0 1
  have hCq_nn : 0 ≤ Cq := by
    have hci : CircleIntegrable (fun ζ ↦ ‖q ζ‖) 0 1 :=
      hq.continuous.norm.continuousOn.circleIntegrable'
    have h0 := Real.circleAverage_mono
      (ContinuousOn.circleIntegrable' (f := fun _ : ℂ ↦ (0 : ℝ)) continuousOn_const) hci
      (fun _ _ ↦ norm_nonneg _)
    rwa [Real.circleAverage_const] at h0
  have hq_an : AnalyticOnNhd ℂ q univ := hq.differentiableOn.analyticOnNhd isOpen_univ
  have hq_cd : ContDiff ℝ 2 q :=
    (contDiffOn_univ.mp (hq_an.contDiffOn uniqueDiffOn_univ)).restrict_scalars ℝ
  have hu_cd : ContDiffOn ℝ 2 (fun w ↦ a w * q w) (ball (0 : ℂ) r₁) :=
    (ha.mul hq_cd).contDiffOn
  have hgreen := integral_laplacian_mul_log_inv_eq hr₁ hu_cd
  simp only [hq0, mul_zero, sub_zero] at hgreen
  -- Compute `Δ (a * q) z = 4 * (∂G z * q z + G z * q' z)` on `ball 0 r₁`
  have hΔ_eq : ∀ z ∈ ball (0 : ℂ) r₁,
      Δ (fun w ↦ a w * q w) z =
        4 * (TauCeti.wirtingerDeriv (koszulG f j k) z 1 * q z +
          koszulG f j k z * deriv q z) := by
    intro z hz
    have hcd_z : ContDiffAt ℝ 2 (fun w ↦ a w * q w) z := (ha.mul hq_cd).contDiffAt
    rw [← four_mul_wirtingerDeriv_conjWirtingerDeriv_eq_laplacian hcd_z]
    have hbar_ev : (fun w ↦ TauCeti.conjWirtingerDeriv (fun y ↦ a y * q y) w 1) =ᶠ[𝓝 z]
        fun w ↦ koszulG f j k w * q w := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      have haw : DifferentiableAt ℝ a w := ha.differentiable (by norm_num) w
      have hqw : DifferentiableAt ℂ q w := hq w
      rw [conjWirtingerDeriv_mul_apply_one haw (hqw.restrictScalars ℝ),
        hqw.conjWirtingerDeriv_eq_zero, ha_eq w (ball_subset_closedBall hw)]
      simp
    rw [hbar_ev.wirtingerDeriv_eq]
    have hG_diff : DifferentiableAt ℝ (koszulG f j k) z :=
      ((contDiffOn_koszulG hδ hf hlow j k).contDiffAt
        (isOpen_ball.mem_nhds (ball_subset_ball hr₁R.le hz))).differentiableAt (by norm_num)
    have h1 : fderiv ℂ q z 1 = deriv q z := rfl
    rw [wirtingerDeriv_mul_apply_one hG_diff ((hq z).restrictScalars ℝ),
      (hq z).wirtingerDeriv_eq_fderiv, h1]
    ring
  have hG_cd : ContDiffOn ℝ 2 (koszulG f j k) (ball (0 : ℂ) R) := contDiffOn_koszulG hδ hf hlow j k
  have hcl_R : closedBall (0 : ℂ) 1 ⊆ ball (0 : ℂ) R := closedBall_subset_ball (hr₁.trans hr₁R)
  have hG_cont : ContinuousOn (koszulG f j k) (closedBall (0 : ℂ) 1) :=
    hG_cd.continuousOn.mono hcl_R
  have hdG_cont : ContinuousOn (fun z ↦ TauCeti.wirtingerDeriv (koszulG f j k) z 1)
      (closedBall (0 : ℂ) 1) := by
    have hfderiv_cont : ContinuousOn (fderiv ℝ (koszulG f j k)) (closedBall (0 : ℂ) 1) := by
      have h1 := (hG_cd.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num))
      exact h1.mono hcl_R
    have hcomp : ContinuousOn (fun z ↦ (2 : ℂ)⁻¹ * (fderiv ℝ (koszulG f j k) z 1 -
        I * fderiv ℝ (koszulG f j k) z I)) (closedBall (0 : ℂ) 1) :=
      continuousOn_const.mul
        ((hfderiv_cont.clm_apply continuousOn_const).sub
          (continuousOn_const.mul (hfderiv_cont.clm_apply continuousOn_const)))
    refine hcomp.congr fun z _ ↦ ?_
    simp [TauCeti.wirtingerDeriv_apply, smul_eq_mul]
  have hdq_cont : Continuous (deriv q) :=
    continuousOn_univ.mp hq_an.deriv.continuousOn
  have hint_t1 : IntegrableOn
      (fun z ↦ ‖TauCeti.wirtingerDeriv (koszulG f j k) z 1‖ * ‖q z‖ * Real.log (1 / ‖z‖))
      (ball (0 : ℂ) 1) := by
    have hc := hdG_cont.norm.mul hq.continuous.norm.continuousOn
    simpa [smul_eq_mul, mul_comm] using integrableOn_log_inv_norm_smul_of_continuousOn hc
  have hint_t2 : IntegrableOn
      (fun z ↦ ‖koszulG f j k z‖ * ‖deriv q z‖ * Real.log (1 / ‖z‖))
      (ball (0 : ℂ) 1) := by
    have hc := hG_cont.norm.mul hdq_cont.norm.continuousOn
    simpa [smul_eq_mul, mul_comm] using integrableOn_log_inv_norm_smul_of_continuousOn hc
  have hlog_nn : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ Real.log (1 / ‖z‖) := fun z hz ↦ by
    rcases eq_or_lt_of_le (norm_nonneg z) with h0 | hpos
    · simp [← h0]
    · exact Real.log_nonneg ((one_le_div hpos).mpr (mem_ball_zero_iff.mp hz).le)
  -- Norm bound from Green's formula
  have hnorm_green :
      2 * π * ‖Real.circleAverage (fun ζ ↦ a ζ * q ζ) 0 1‖ ≤
        4 * ((∫ z in ball (0 : ℂ) 1,
                ‖TauCeti.wirtingerDeriv (koszulG f j k) z 1‖ * ‖q z‖ * Real.log (1 / ‖z‖)) +
             (∫ z in ball (0 : ℂ) 1,
                ‖koszulG f j k z‖ * ‖deriv q z‖ * Real.log (1 / ‖z‖))) := by
    have hlhs : ‖(2 * π) • Real.circleAverage (fun ζ ↦ a ζ * q ζ) 0 1‖ =
        2 * π * ‖Real.circleAverage (fun ζ ↦ a ζ * q ζ) 0 1‖ := by
      rw [norm_smul, Real.norm_of_nonneg two_pi_pos.le]
    rw [← hlhs, ← hgreen]
    have hpt : ∀ z ∈ ball (0 : ℂ) 1,
        ‖Real.log (1 / ‖z‖) • Δ (fun w ↦ a w * q w) z‖ ≤
          4 * (‖TauCeti.wirtingerDeriv (koszulG f j k) z 1‖ * ‖q z‖ * Real.log (1 / ‖z‖) +
            ‖koszulG f j k z‖ * ‖deriv q z‖ * Real.log (1 / ‖z‖)) := by
      intro z hz
      rw [hΔ_eq z (ball_subset_ball hr₁.le hz), norm_smul,
        Real.norm_of_nonneg (hlog_nn z hz), norm_mul, Complex.norm_ofNat]
      have htri :
          ‖TauCeti.wirtingerDeriv (koszulG f j k) z 1 * q z + koszulG f j k z * deriv q z‖ ≤
            ‖TauCeti.wirtingerDeriv (koszulG f j k) z 1‖ * ‖q z‖ +
              ‖koszulG f j k z‖ * ‖deriv q z‖ :=
        (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
      have h4log : 0 ≤ Real.log (1 / ‖z‖) * 4 := mul_nonneg (hlog_nn z hz) (by norm_num)
      have hm := mul_le_mul_of_nonneg_left htri h4log
      linarith
    have hint_lhs : IntegrableOn (fun z ↦ ‖Real.log (1 / ‖z‖) • Δ (fun w ↦ a w * q w) z‖)
        (ball (0 : ℂ) 1) := by
      have hΔ_cont : ContinuousOn (Δ (fun w ↦ a w * q w)) (closedBall (0 : ℂ) 1) := by
        have h4 : ContinuousOn (fun z ↦ 4 * (TauCeti.wirtingerDeriv (koszulG f j k) z 1 * q z +
            koszulG f j k z * deriv q z)) (closedBall (0 : ℂ) 1) :=
          continuousOn_const.mul
            ((hdG_cont.mul hq.continuous.continuousOn).add (hG_cont.mul hdq_cont.continuousOn))
        exact h4.congr fun z hz ↦ hΔ_eq z (closedBall_subset_ball hr₁ hz)
      exact (integrableOn_log_inv_norm_smul_of_continuousOn hΔ_cont).norm
    calc ‖∫ z in ball (0 : ℂ) 1, Real.log (1 / ‖z‖) • Δ (fun w ↦ a w * q w) z‖
        ≤ ∫ z in ball (0 : ℂ) 1, ‖Real.log (1 / ‖z‖) • Δ (fun w ↦ a w * q w) z‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ z in ball (0 : ℂ) 1,
            4 * (‖TauCeti.wirtingerDeriv (koszulG f j k) z 1‖ * ‖q z‖ * Real.log (1 / ‖z‖) +
              ‖koszulG f j k z‖ * ‖deriv q z‖ * Real.log (1 / ‖z‖)) :=
          setIntegral_mono_on hint_lhs ((hint_t1.add hint_t2).const_mul 4) measurableSet_ball hpt
      _ = 4 * ((∫ z in ball (0 : ℂ) 1,
                  ‖TauCeti.wirtingerDeriv (koszulG f j k) z 1‖ * ‖q z‖ * Real.log (1 / ‖z‖)) +
               (∫ z in ball (0 : ℂ) 1,
                  ‖koszulG f j k z‖ * ‖deriv q z‖ * Real.log (1 / ‖z‖))) := by
          rw [integral_const_mul, integral_add hint_t1 hint_t2]
  -- Helper: Carleson sum bound for any holomorphic `p` on `ball 0 R`
  have hcar_sum : ∀ (p : ℂ → ℂ), DifferentiableOn ℂ p (ball (0 : ℂ) R) →
      (∫ z in ball (0 : ℂ) 1,
          (∑ m : Fin n, ‖deriv (f m) z‖ ^ 2) * ‖p z‖ * Real.log (1 / ‖z‖)) ≤
        (n : ℝ) * wolffCarlesonConst * Real.circleAverage (fun ζ ↦ ‖p ζ‖) 0 1 := by
    intro p hp
    have hint_m : ∀ m : Fin n, IntegrableOn
        (fun z ↦ ‖deriv (f m) z‖ ^ 2 * ‖p z‖ * Real.log (1 / ‖z‖)) (ball (0 : ℂ) 1) := fun m ↦ by
      have hc : ContinuousOn (fun z ↦ ‖deriv (f m) z‖ ^ 2 * ‖p z‖) (closedBall (0 : ℂ) 1) :=
        ((((hf m).analyticOnNhd isOpen_ball).deriv.continuousOn.mono hcl_R).norm.pow 2).mul
          ((hp.continuousOn.mono hcl_R).norm)
      simpa [smul_eq_mul, mul_comm] using
        integrableOn_log_inv_norm_smul_of_continuousOn hc
    have hrew : (fun z ↦ (∑ m : Fin n, ‖deriv (f m) z‖ ^ 2) * ‖p z‖ * Real.log (1 / ‖z‖)) =
        fun z ↦ ∑ m : Fin n, ‖deriv (f m) z‖ ^ 2 * ‖p z‖ * Real.log (1 / ‖z‖) := by
      funext z; simp [Finset.sum_mul]
    rw [hrew, integral_finsetSum _ fun m _ ↦ hint_m m]
    calc ∑ m : Fin n, ∫ z in ball (0 : ℂ) 1, ‖deriv (f m) z‖ ^ 2 * ‖p z‖ * Real.log (1 / ‖z‖)
        ≤ ∑ _m : Fin n,
            wolffCarlesonConst * Real.circleAverage (fun ζ ↦ ‖p ζ‖) 0 1 :=
          Finset.sum_le_sum fun m _ ↦
            carleson_wolff_embedding (hr₁.trans hr₁R) (hf m) (hbound m) hp
      _ = (n : ℝ) * wolffCarlesonConst * Real.circleAverage (fun ζ ↦ ‖p ζ‖) 0 1 := by
          simp [mul_assoc]
  -- Bound Term 1
  have hI1 : (∫ z in ball (0 : ℂ) 1,
        ‖TauCeti.wirtingerDeriv (koszulG f j k) z 1‖ * ‖q z‖ * Real.log (1 / ‖z‖)) ≤
      (6 / δ ^ 4) * (n : ℝ) * wolffCarlesonConst * Cq := by
    have hint_rhs : IntegrableOn
        (fun z ↦ (6 / δ ^ 4) * ((∑ m : Fin n, ‖deriv (f m) z‖ ^ 2) * ‖q z‖ * Real.log (1 / ‖z‖)))
        (ball (0 : ℂ) 1) := by
      have hc : ContinuousOn (fun z ↦ (∑ m : Fin n, ‖deriv (f m) z‖ ^ 2) * ‖q z‖)
          (closedBall (0 : ℂ) 1) :=
        (continuousOn_finsetSum _ fun m _ ↦
          (((hf m).analyticOnNhd isOpen_ball).deriv.continuousOn.mono hcl_R).norm.pow 2).mul
          hq.continuous.norm.continuousOn
      exact ((integrableOn_log_inv_norm_smul_of_continuousOn hc).congr_fun
        (fun z _ ↦ by simp only [smul_eq_mul]; ring) measurableSet_ball).const_mul _
    calc (∫ z in ball (0 : ℂ) 1,
            ‖TauCeti.wirtingerDeriv (koszulG f j k) z 1‖ * ‖q z‖ * Real.log (1 / ‖z‖))
        ≤ ∫ z in ball (0 : ℂ) 1,
            (6 / δ ^ 4) * ((∑ m : Fin n, ‖deriv (f m) z‖ ^ 2) * ‖q z‖ * Real.log (1 / ‖z‖)) := by
          refine setIntegral_mono_on hint_t1 hint_rhs measurableSet_ball fun z hz ↦ ?_
          have hbd := (norm_koszulG_and_wirtingerDeriv_le hδ hf hlow j k
            (ball_subset_ball (hr₁.trans hr₁R).le hz)).2
          have hnn : 0 ≤ ‖q z‖ * Real.log (1 / ‖z‖) := mul_nonneg (norm_nonneg _) (hlog_nn z hz)
          calc ‖TauCeti.wirtingerDeriv (koszulG f j k) z 1‖ * ‖q z‖ * Real.log (1 / ‖z‖)
              = ‖TauCeti.wirtingerDeriv (koszulG f j k) z 1‖ * (‖q z‖ * Real.log (1 / ‖z‖)) :=
                by ring
            _ ≤ ((6 / δ ^ 4) * ∑ m : Fin n, ‖deriv (f m) z‖ ^ 2) * (‖q z‖ * Real.log (1 / ‖z‖)) :=
                mul_le_mul_of_nonneg_right hbd hnn
            _ = (6 / δ ^ 4) * ((∑ m : Fin n, ‖deriv (f m) z‖ ^ 2) * ‖q z‖ * Real.log (1 / ‖z‖)) :=
                by ring
      _ = (6 / δ ^ 4) * ∫ z in ball (0 : ℂ) 1,
            (∑ m : Fin n, ‖deriv (f m) z‖ ^ 2) * ‖q z‖ * Real.log (1 / ‖z‖) :=
          integral_const_mul _ _
      _ ≤ (6 / δ ^ 4) * ((n : ℝ) * wolffCarlesonConst * Cq) :=
          mul_le_mul_of_nonneg_left (hcar_sum q hq.differentiableOn) (by positivity)
      _ = (6 / δ ^ 4) * (n : ℝ) * wolffCarlesonConst * Cq := by ring
  -- Bound Term 2 via Cauchy–Schwarz + Littlewood–Paley + Carleson embedding, sending `ε → 0⁺`
  have hI2_eps : ∀ ε : ℝ, 0 < ε →
      (∫ z in ball (0 : ℂ) 1, ‖koszulG f j k z‖ * ‖deriv q z‖ * Real.log (1 / ‖z‖)) ≤
        (2 / δ ^ 3) * Real.sqrt (2 * π * (n : ℝ) * wolffCarlesonConst) *
          Real.sqrt ((Cq + ε) * Cq) := by
    intro ε hε
    let w : ℂ → ℝ := fun z ↦ (‖q z‖ ^ 2 + ε ^ 2) ^ (1 / 4 : ℝ)
    let F : ℂ → ℝ := fun z ↦ ‖koszulG f j k z‖ * w z * Real.sqrt (Real.log (1 / ‖z‖))
    let G : ℂ → ℝ := fun z ↦ ‖deriv q z‖ / w z * Real.sqrt (Real.log (1 / ‖z‖))
    have hw_pos : ∀ z, 0 < w z := fun z ↦
      Real.rpow_pos_of_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε)) _
    have hw_sq : ∀ z, w z ^ 2 = Real.sqrt (‖q z‖ ^ 2 + ε ^ 2) := fun z ↦ by
      simp only [w, Real.sqrt_eq_rpow]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    have hFG_eq : ∀ z ∈ ball (0 : ℂ) 1,
        ‖koszulG f j k z‖ * ‖deriv q z‖ * Real.log (1 / ‖z‖) = F z * G z := fun z hz ↦ by
      simp only [F, G]
      have hsq := Real.mul_self_sqrt (hlog_nn z hz)
      have hw0 := (hw_pos z).ne'
      calc ‖koszulG f j k z‖ * ‖deriv q z‖ * Real.log (1 / ‖z‖)
          = ‖koszulG f j k z‖ * ‖deriv q z‖ *
              (Real.sqrt (Real.log (1 / ‖z‖)) * Real.sqrt (Real.log (1 / ‖z‖))) := by rw [hsq]
        _ = (‖koszulG f j k z‖ * w z * Real.sqrt (Real.log (1 / ‖z‖))) *
              (‖deriv q z‖ / w z * Real.sqrt (Real.log (1 / ‖z‖))) := by field_simp [hw0]
    have hF2_eq : ∀ z ∈ ball (0 : ℂ) 1,
        F z ^ 2 = ‖koszulG f j k z‖ ^ 2 * Real.sqrt (‖q z‖ ^ 2 + ε ^ 2) * Real.log (1 / ‖z‖) :=
      fun z hz ↦ by
        simp only [F, mul_pow, hw_sq, Real.sq_sqrt (hlog_nn z hz)]
    have hG2_eq : ∀ z ∈ ball (0 : ℂ) 1,
        G z ^ 2 = ‖deriv q z‖ ^ 2 / Real.sqrt (‖q z‖ ^ 2 + ε ^ 2) * Real.log (1 / ‖z‖) :=
      fun z hz ↦ by
        simp only [G, mul_pow, div_pow, hw_sq, Real.sq_sqrt (hlog_nn z hz)]
    have hF_int : IntegrableOn (fun z ↦ F z ^ 2) (ball (0 : ℂ) 1) := by
      have hc : ContinuousOn (fun z ↦ ‖koszulG f j k z‖ ^ 2 * Real.sqrt (‖q z‖ ^ 2 + ε ^ 2))
          (closedBall (0 : ℂ) 1) :=
        (hG_cont.norm.pow 2).mul
          (((hq.continuous.norm.pow 2).add continuous_const).sqrt.continuousOn)
      refine (integrableOn_log_inv_norm_smul_of_continuousOn hc).congr_fun
        (fun z hz ↦ ?_) measurableSet_ball
      rw [hF2_eq z hz]; simp only [smul_eq_mul]; ring
    have hG_int : IntegrableOn (fun z ↦ G z ^ 2) (ball (0 : ℂ) 1) := by
      have hc : ContinuousOn (fun z ↦ ‖deriv q z‖ ^ 2 / Real.sqrt (‖q z‖ ^ 2 + ε ^ 2))
          (closedBall (0 : ℂ) 1) :=
        (hdq_cont.norm.pow 2).continuousOn.div
          (((hq.continuous.norm.pow 2).add continuous_const).sqrt.continuousOn) fun z _ ↦
            (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε))).ne'
      refine (integrableOn_log_inv_norm_smul_of_continuousOn hc).congr_fun
        (fun z hz ↦ ?_) measurableSet_ball
      rw [hG2_eq z hz]; simp only [smul_eq_mul]; ring
    have hFG_int : IntegrableOn (fun z ↦ F z * G z) (ball (0 : ℂ) 1) :=
      hint_t2.congr_fun hFG_eq measurableSet_ball
    have hcs := integral_mul_le_sqrt_mul_sqrt hF_int hG_int hFG_int
    have hG2_le : (∫ z in ball (0 : ℂ) 1, G z ^ 2) ≤ 2 * π * Cq := by
      rw [setIntegral_congr_fun measurableSet_ball hG2_eq]
      exact littlewood_paley_energy_le (hr₁.trans hr₁R) hq.differentiableOn hq0 hε
    have hF2_le : (∫ z in ball (0 : ℂ) 1, F z ^ 2) ≤
        (4 / δ ^ 6) * (n : ℝ) * wolffCarlesonConst * (Cq + ε) := by
      have hint_q : IntegrableOn
          (fun z ↦ (∑ m : Fin n, ‖deriv (f m) z‖ ^ 2) * ‖q z‖ * Real.log (1 / ‖z‖))
          (ball (0 : ℂ) 1) := by
        have hc : ContinuousOn (fun z ↦ (∑ m : Fin n, ‖deriv (f m) z‖ ^ 2) * ‖q z‖)
            (closedBall (0 : ℂ) 1) :=
          (continuousOn_finsetSum _ fun m _ ↦
            (((hf m).analyticOnNhd isOpen_ball).deriv.continuousOn.mono hcl_R).norm.pow 2).mul
            hq.continuous.norm.continuousOn
        exact (integrableOn_log_inv_norm_smul_of_continuousOn hc).congr_fun
          (fun z _ ↦ by simp only [smul_eq_mul]; ring) measurableSet_ball
      have hint_1 : IntegrableOn
          (fun z ↦ (∑ m : Fin n, ‖deriv (f m) z‖ ^ 2) * ‖(1 : ℂ)‖ * Real.log (1 / ‖z‖))
          (ball (0 : ℂ) 1) := by
        have hc : ContinuousOn (fun z ↦ (∑ m : Fin n, ‖deriv (f m) z‖ ^ 2) * ‖(1 : ℂ)‖)
            (closedBall (0 : ℂ) 1) :=
          (continuousOn_finsetSum _ fun m _ ↦
            (((hf m).analyticOnNhd isOpen_ball).deriv.continuousOn.mono hcl_R).norm.pow 2).mul
            continuousOn_const
        exact (integrableOn_log_inv_norm_smul_of_continuousOn hc).congr_fun
          (fun z _ ↦ by simp only [smul_eq_mul]; ring) measurableSet_ball
      have hptF : ∀ z ∈ ball (0 : ℂ) 1,
          F z ^ 2 ≤ (4 / δ ^ 6) *
            ((∑ m : Fin n, ‖deriv (f m) z‖ ^ 2) * ‖q z‖ * Real.log (1 / ‖z‖) +
             ε * ((∑ m : Fin n, ‖deriv (f m) z‖ ^ 2) * ‖(1 : ℂ)‖ * Real.log (1 / ‖z‖))) := by
        intro z hz
        rw [hF2_eq z hz]
        have hGbd := (norm_koszulG_and_wirtingerDeriv_le hδ hf hlow j k
          (ball_subset_ball (hr₁.trans hr₁R).le hz)).1
        have hA2_nn : 0 ≤ ∑ m : Fin n, ‖deriv (f m) z‖ ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have hGsq : ‖koszulG f j k z‖ ^ 2 ≤ (4 / δ ^ 6) * ∑ m : Fin n, ‖deriv (f m) z‖ ^ 2 := by
          have h1 := pow_le_pow_left₀ (norm_nonneg _) hGbd 2
          rw [mul_pow, Real.sq_sqrt hA2_nn] at h1
          have hpow : (2 / δ ^ 3) ^ 2 = 4 / δ ^ 6 := by ring
          rwa [hpow] at h1
        have hsqrt_le : Real.sqrt (‖q z‖ ^ 2 + ε ^ 2) ≤ ‖q z‖ + ε := by
          refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
          nlinarith [norm_nonneg (q z), hε.le]
        have hprod := mul_le_mul hGsq hsqrt_le (Real.sqrt_nonneg _) (by positivity)
        have hlog := mul_le_mul_of_nonneg_right hprod (hlog_nn z hz)
        simp only [norm_one, mul_one]
        linarith
      have h1avg : Real.circleAverage (fun _ : ℂ ↦ ‖(1 : ℂ)‖) 0 1 = 1 := by
        simp [Real.circleAverage_const]
      calc (∫ z in ball (0 : ℂ) 1, F z ^ 2)
          ≤ ∫ z in ball (0 : ℂ) 1, (4 / δ ^ 6) *
              ((∑ m : Fin n, ‖deriv (f m) z‖ ^ 2) * ‖q z‖ * Real.log (1 / ‖z‖) +
               ε * ((∑ m : Fin n, ‖deriv (f m) z‖ ^ 2) * ‖(1 : ℂ)‖ * Real.log (1 / ‖z‖))) :=
            setIntegral_mono_on hF_int ((hint_q.add (hint_1.const_mul ε)).const_mul _)
              measurableSet_ball hptF
        _ = (4 / δ ^ 6) *
              ((∫ z in ball (0 : ℂ) 1,
                  (∑ m : Fin n, ‖deriv (f m) z‖ ^ 2) * ‖q z‖ * Real.log (1 / ‖z‖)) +
               ε * ∫ z in ball (0 : ℂ) 1,
                  (∑ m : Fin n, ‖deriv (f m) z‖ ^ 2) * ‖(1 : ℂ)‖ * Real.log (1 / ‖z‖)) := by
            rw [integral_const_mul, integral_add hint_q (hint_1.const_mul ε), integral_const_mul]
        _ ≤ (4 / δ ^ 6) *
              ((n : ℝ) * wolffCarlesonConst * Cq +
               ε * ((n : ℝ) * wolffCarlesonConst * 1)) := by
            refine mul_le_mul_of_nonneg_left (add_le_add (hcar_sum q hq.differentiableOn) ?_)
              (by positivity)
            refine mul_le_mul_of_nonneg_left ?_ hε.le
            simpa only [h1avg] using hcar_sum (fun _ ↦ (1 : ℂ)) (differentiableOn_const 1)
        _ = (4 / δ ^ 6) * (n : ℝ) * wolffCarlesonConst * (Cq + ε) := by ring
    have hcar_nn := wolffCarlesonConst_pos.le
    calc (∫ z in ball (0 : ℂ) 1, ‖koszulG f j k z‖ * ‖deriv q z‖ * Real.log (1 / ‖z‖))
        = ∫ z in ball (0 : ℂ) 1, F z * G z := setIntegral_congr_fun measurableSet_ball hFG_eq
      _ ≤ Real.sqrt (∫ z in ball (0 : ℂ) 1, F z ^ 2) *
            Real.sqrt (∫ z in ball (0 : ℂ) 1, G z ^ 2) := hcs
      _ ≤ Real.sqrt ((4 / δ ^ 6) * (n : ℝ) * wolffCarlesonConst * (Cq + ε)) *
            Real.sqrt (2 * π * Cq) :=
          mul_le_mul (Real.sqrt_le_sqrt hF2_le) (Real.sqrt_le_sqrt hG2_le)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = Real.sqrt ((2 / δ ^ 3) ^ 2 * ((2 * π * (n : ℝ) * wolffCarlesonConst) *
            ((Cq + ε) * Cq))) := by
          rw [← Real.sqrt_mul (by positivity)]
          congr 1; ring
      _ = (2 / δ ^ 3) * Real.sqrt (2 * π * (n : ℝ) * wolffCarlesonConst) *
            Real.sqrt ((Cq + ε) * Cq) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
            Real.sqrt_mul (by positivity), ← mul_assoc]
  have hI2 : (∫ z in ball (0 : ℂ) 1, ‖koszulG f j k z‖ * ‖deriv q z‖ * Real.log (1 / ‖z‖)) ≤
      (2 / δ ^ 3) * Real.sqrt (2 * π * (n : ℝ) * wolffCarlesonConst) * Cq := by
    have hcont : Continuous fun ε : ℝ ↦
        (2 / δ ^ 3) * Real.sqrt (2 * π * (n : ℝ) * wolffCarlesonConst) *
          Real.sqrt ((Cq + ε) * Cq) := by fun_prop
    have htend : Tendsto (fun ε : ℝ ↦
        (2 / δ ^ 3) * Real.sqrt (2 * π * (n : ℝ) * wolffCarlesonConst) *
          Real.sqrt ((Cq + ε) * Cq)) (𝓝[>] 0)
        (𝓝 ((2 / δ ^ 3) * Real.sqrt (2 * π * (n : ℝ) * wolffCarlesonConst) * Cq)) := by
      simpa only [add_zero, Real.sqrt_mul_self hCq_nn] using
        (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    exact ge_of_tendsto htend (eventually_of_mem self_mem_nhdsWithin fun ε hε ↦ hI2_eps ε hε)
  have hcomb : 2 * π * ‖Real.circleAverage (fun ζ ↦ a ζ * q ζ) 0 1‖ ≤
      4 * ((6 / δ ^ 4) * (n : ℝ) * wolffCarlesonConst +
        (2 / δ ^ 3) * Real.sqrt (2 * π * (n : ℝ) * wolffCarlesonConst)) * Cq := by
    linarith
  have hdiv := (le_div_iff₀' two_pi_pos).mpr hcomb
  calc ‖Real.circleAverage (fun ζ ↦ a ζ * q ζ) 0 1‖
      ≤ (4 * ((6 / δ ^ 4) * (n : ℝ) * wolffCarlesonConst +
          (2 / δ ^ 3) * Real.sqrt (2 * π * (n : ℝ) * wolffCarlesonConst)) * Cq) /
          (2 * π) := hdiv
    _ = wolffDualConst n δ * Cq := by unfold wolffDualConst; field_simp [pi_pos.ne']; ring

end Complex
