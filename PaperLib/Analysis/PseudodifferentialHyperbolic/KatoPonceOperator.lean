/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Pseudodifferential.KatoPonceKernel
public import TauCeti.MeasureTheory.Integral.MaximalFunction

/-!
# Dyadic Pseudodifferential Operators, Schur Commutators, and Maximal Majorants

This module develops the `L²` operator machinery built on
`PaperLib.Analysis.Pseudodifferential.KatoPonceKernel`:

1. **Spatially mollified operators `kpOpLo p j r` / `kpOpHi p j r`**: Integral operators on
   `L²(CoordinateSpace n, ℂ)` with uniform Schur bounds and `kpOpLo + kpOpHi = quantizeLp`.
2. **General Schur commutator lemma**: Bounds for `[T_K, a]` on `L²` when `a` is Lipschitz,
   specialized to `kpOpLo` and `kpOpHi`.
3. **Frequency-support expansion `ae_fourier_kpOpLo_eq_zero`**: `kpOpLo p j r` expands Fourier
   supports by at most `closedBall 0 (2^r)`.
4. **Dyadic-shell maximal majorant**: Pointwise control of polynomial-decay convolutions and
   `kpPiece p j` quantizations by the centred Hardy–Littlewood maximal function.
-/

public section

noncomputable section

open MeasureTheory Filter Metric Set Real FourierTransform TemperedDistribution
open scoped ENNReal NNReal SchwartzMap BesselPotentialSpace RealInnerProductSpace ContDiff Pointwise

namespace TauCeti

open PaperLib.Analysis.PseudodifferentialHyperbolic PaperLib.Analysis.Pseudodifferential

/-! ### Kato–Ponce dyadic specializations -/

/-- Enlarged angular-frequency dyadic piece `Ψ_j p` at scale `j` (`L = 4`,
`angularDyadicBump n`). -/
@[expose] def kpPiece {n : ℕ} {s : ℝ} (p : Symbol n ℂ ℂ s) (j : ℕ) :
    Symbol n ℂ ℂ (-(n + 1 : ℝ)) :=
  enlargedDyadicPiece (angularDyadicBump n) 4 p j

theorem kpPiece_isUniform {n : ℕ} {s : ℝ} {p : Symbol n ℂ ℂ s} (hp : p.IsUniform) (j : ℕ) :
    (kpPiece p j).IsUniform :=
  enlargedDyadicPiece_isUniform (angularDyadicBump n) 4 hp j

theorem quantizeLp_kpPiece_eq_toLp_P {n : ℕ} {s : ℝ} (hs : 0 ≤ s)
    {p : Symbol n ℂ ℂ s} (hp : p.IsUniform)
    {P : H^{s}(CoordinateSpace n, ℂ) →L[ℂ] H^{0}(CoordinateSpace n, ℂ)}
    (hP : IsSobolevExtension s 0 p P) (j : ℕ)
    (u : Lp ℂ 2 (volume : Measure (CoordinateSpace n)))
    (hu_hi : ∀ᵐ ζ, (2 : ℝ) ^ (j + 1) < ‖ζ‖ →
      (𝓕 u : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) ζ = 0)
    (hu_lo : 3 ≤ j → ∀ᵐ ζ, ‖ζ‖ < (2 : ℝ) ^ (j - 3) →
      (𝓕 u : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) ζ = 0) :
    (P (ofBandLimited u hu_hi s)).toLp =
      (kpPiece p j).quantizeLp 2 (by linarith) (kpPiece_isUniform hp j) u :=
  quantizeLp_enlargedDyadicPiece_eq_toLp hs hp hP (unitDyadicBump n) (angularDyadicBump n)
    (L' := 3) (L := 4) (by norm_num) (by norm_num)
    (by
      have huOut : (unitDyadicBump n).rOut = 1 := rfl
      have haIn : (angularDyadicBump n).rIn = π := rfl
      rw [huOut, haIn]; norm_num; linarith)
    (by
      have haOut : (angularDyadicBump n).rOut = 2 * π := rfl
      have huIn : (unitDyadicBump n).rIn = 1 / 2 := rfl
      rw [haOut, huIn]; norm_num; linarith)
    j u (R := (2 : ℝ) ^ (j + 1))
    (by
      have huIn : (unitDyadicBump n).rIn = 1 / 2 := rfl
      rw [huIn, show j + 3 - 1 = (j + 1) + 1 by omega, pow_succ]
      ring_nf
      exact le_rfl)
    hu_hi
    (fun hj3 ↦ by
      have huOut : (unitDyadicBump n).rOut = 1 := rfl
      rw [huOut, mul_one]
      exact hu_lo hj3)

/-- Enlarged dyadic integral kernel of `kpPiece p j`. -/
@[expose] def kpKernel {n : ℕ} {s : ℝ} (p : Symbol n ℂ ℂ s) (j : ℕ)
    (x y : CoordinateSpace n) : ℂ →L[ℂ] ℂ :=
  enlargedDyadicKernel (angularDyadicBump n) 4 p j x y

private theorem kpKernel_def {n : ℕ} {s : ℝ} (p : Symbol n ℂ ℂ s) (j : ℕ)
    (x y : CoordinateSpace n) :
    kpKernel p j x y = quantizationKernel (kpPiece p j).coefficient x y :=
  rfl

private theorem continuous_kpKernel {n : ℕ} {s : ℝ} (p : Symbol n ℂ ℂ s) (j : ℕ) :
    Continuous (Function.uncurry (kpKernel p j)) :=
  continuous_enlargedDyadicKernel (angularDyadicBump n) 4 p j

private theorem exists_kpKernel_bounds {n : ℕ} {s : ℝ} {p : Symbol n ℂ ℂ s} (hp : p.IsUniform) :
    ∃ C : ℝ, 0 < C ∧
      (∀ (j : ℕ) (x y : CoordinateSpace n),
        ‖kpKernel p j x y‖ ≤
          C * ((2 : ℝ) ^ j) ^ (s + n) * ((1 + (2 : ℝ) ^ j * ‖x - y‖) ^ (n + 1))⁻¹) ∧
      (∀ (j : ℕ) (x y : CoordinateSpace n),
        ‖x - y‖ * ‖kpKernel p j x y‖ ≤
          C * ((2 : ℝ) ^ j) ^ (s - 1 + n) *
            ((1 + (2 : ℝ) ^ j * ‖x - y‖) ^ (n + 1))⁻¹) :=
  exists_enlargedDyadicKernel_bounds (angularDyadicBump n) 4 hp

/-- Schwartz spatial mollifier `𝓕⁻ (dyadicSymbol (unitDyadicBump n) 0)` with total integral `1`. -/
@[expose] def kpMoll (n : ℕ) : 𝓢(CoordinateSpace n, ℂ) :=
  𝓕⁻ (dyadicSymbol (unitDyadicBump n) 0)

private theorem kpMoll_def (n : ℕ) : kpMoll n = 𝓕⁻ (dyadicSymbol (unitDyadicBump n) 0) :=
  rfl

private theorem integral_kpMoll (n : ℕ) : ∫ z : CoordinateSpace n, kpMoll n z = 1 :=
  integral_fourierInv_schwartz_eq_one (dyadicSymbol (unitDyadicBump n) 0) (by
    have huIn : (unitDyadicBump n).rIn = 1 / 2 := rfl
    rw [dyadicSymbol_apply, ContDiffBump.inhomogeneousLittlewoodPaley_zero,
      (unitDyadicBump n).one_of_mem_closedBall (mem_closedBall_self (by rw [huIn]; norm_num)),
      Complex.ofReal_one])

/-- Low-spatial-frequency mollification of `kpKernel p j` at scale `2^r`. -/
@[expose] def kpKernelLo {n : ℕ} {s : ℝ} (p : Symbol n ℂ ℂ s) (j r : ℕ)
    (x y : CoordinateSpace n) : ℂ →L[ℂ] ℂ :=
  mollifiedDyadicKernelLo (kpMoll n) (angularDyadicBump n) 4 p j r x y

private theorem kpKernelLo_def {n : ℕ} {s : ℝ} (p : Symbol n ℂ ℂ s) (j r : ℕ)
    (x y : CoordinateSpace n) :
    kpKernelLo p j r x y = ∫ z : CoordinateSpace n,
      kpMoll n z •
        kpKernel p j (x - ((2 : ℝ) ^ r)⁻¹ • z) (y - ((2 : ℝ) ^ r)⁻¹ • z) :=
  rfl

/-- High-spatial-frequency remainder of `kpKernel p j` at scale `2^r`. -/
@[expose] def kpKernelHi {n : ℕ} {s : ℝ} (p : Symbol n ℂ ℂ s) (j r : ℕ)
    (x y : CoordinateSpace n) : ℂ →L[ℂ] ℂ :=
  mollifiedDyadicKernelHi (kpMoll n) (angularDyadicBump n) 4 p j r x y

private theorem kpKernelLo_add_kpKernelHi {n : ℕ} {s : ℝ} (p : Symbol n ℂ ℂ s) (j r : ℕ)
    (x y : CoordinateSpace n) :
    kpKernelLo p j r x y + kpKernelHi p j r x y = kpKernel p j x y :=
  mollifiedDyadicKernelLo_add_mollifiedDyadicKernelHi
    (kpMoll n) (angularDyadicBump n) 4 p j r x y

private theorem continuous_kpKernelLo {n : ℕ} {s : ℝ} {p : Symbol n ℂ ℂ s} (hp : p.IsUniform)
    (j r : ℕ) : Continuous (Function.uncurry (kpKernelLo p j r)) :=
  continuous_mollifiedDyadicKernelLo (kpMoll n) (angularDyadicBump n) 4 hp j r

private theorem continuous_kpKernelHi {n : ℕ} {s : ℝ} {p : Symbol n ℂ ℂ s} (hp : p.IsUniform)
    (j r : ℕ) : Continuous (Function.uncurry (kpKernelHi p j r)) :=
  continuous_mollifiedDyadicKernelHi (kpMoll n) (angularDyadicBump n) 4 hp j r

private theorem exists_kpKernelLoHi_bounds {n : ℕ} {s : ℝ} {p : Symbol n ℂ ℂ s}
    (hp : p.IsUniform) :
    ∃ C : ℝ, 0 < C ∧
      (∀ (j r : ℕ) (x y : CoordinateSpace n),
        ‖kpKernelLo p j r x y‖ ≤
          C * ((2 : ℝ) ^ j) ^ (s + n) * ((1 + (2 : ℝ) ^ j * ‖x - y‖) ^ (n + 1))⁻¹) ∧
      (∀ (j r : ℕ) (x y : CoordinateSpace n),
        ‖x - y‖ * ‖kpKernelLo p j r x y‖ ≤
          C * ((2 : ℝ) ^ j) ^ (s - 1 + n) *
            ((1 + (2 : ℝ) ^ j * ‖x - y‖) ^ (n + 1))⁻¹) ∧
      (∀ (j r : ℕ) (x y : CoordinateSpace n),
        ‖kpKernelHi p j r x y‖ ≤
          C * ((2 : ℝ) ^ r)⁻¹ * ((2 : ℝ) ^ j) ^ (s + n) *
            ((1 + (2 : ℝ) ^ j * ‖x - y‖) ^ (n + 1))⁻¹) ∧
      (∀ (j r : ℕ) (x y : CoordinateSpace n),
        ‖x - y‖ * ‖kpKernelHi p j r x y‖ ≤
          C * ((2 : ℝ) ^ r)⁻¹ * ((2 : ℝ) ^ j) ^ (s - 1 + n) *
            ((1 + (2 : ℝ) ^ j * ‖x - y‖) ^ (n + 1))⁻¹) :=
  exists_mollifiedDyadicKernelLoHi_bounds (integral_kpMoll n) (angularDyadicBump n) 4 hp

/-! ### Row/column integrals, `L²` operators `kpOpLo`/`kpOpHi`, and Schur commutator -/

/-- Row and column `lintegral` bound from a rescaled polynomial decay majorant. -/
theorem lintegral_le_of_decay {n : ℕ} {D : ℝ} (hD : 0 ≤ D) (j : ℕ)
    (x₀ : CoordinateSpace n) {f : CoordinateSpace n → ℝ≥0∞}
    (hf : ∀ w, f w ≤ ENNReal.ofReal
      (D * ((2 : ℝ) ^ j) ^ (n : ℝ) * ((1 + (2 : ℝ) ^ j * ‖x₀ - w‖) ^ (n + 1))⁻¹)) :
    ∫⁻ w, f w ∂volume ≤
      ENNReal.ofReal (D * ∫ w : CoordinateSpace n, ((1 + ‖w‖) ^ (n + 1))⁻¹) := by
  have hR : 0 < ((2 : ℝ) ^ j)⁻¹ := by positivity
  have h := lintegral_le_of_le_inv_one_add_norm_div_pow (μ := volume)
    (R := ((2 : ℝ) ^ j)⁻¹) (D := D * ((2 : ℝ) ^ j) ^ (n : ℝ)) hR (by positivity) x₀
    (f := f) fun w ↦ by
      rw [finrank_euclideanSpace_fin, div_inv_eq_mul, mul_comm ‖x₀ - w‖]
      exact hf w
  rw [finrank_euclideanSpace_fin] at h
  refine h.trans_eq ?_
  congr 1
  rw [Real.rpow_natCast, inv_pow]
  have hne : ((2 : ℝ) ^ j) ^ n ≠ 0 := by positivity
  field_simp

/-- The decay constant `∫ (1 + ‖w‖)^{-(n+1)} dw`. -/
def kpDecayInt (n : ℕ) : ℝ :=
  ∫ w : CoordinateSpace n, ((1 + ‖w‖) ^ (n + 1))⁻¹

theorem kpDecayInt_nonneg (n : ℕ) : 0 ≤ kpDecayInt n :=
  integral_nonneg fun _ ↦ by positivity

/-- Low-spatial-frequency piece of `(kpPiece p j).quantizeLp 2` as a bounded operator on `L²`. -/
def kpOpLo {n : ℕ} {s : ℝ} (p : Symbol n ℂ ℂ s) (hp : p.IsUniform) (j r : ℕ) :
    Lp ℂ 2 (volume : Measure (CoordinateSpace n)) →L[ℂ]
      Lp ℂ 2 (volume : Measure (CoordinateSpace n)) :=
  let C := (exists_kpKernelLoHi_bounds hp).choose
  let hC := (exists_kpKernelLoHi_bounds hp).choose_spec
  let B : ℝ≥0 := Real.toNNReal (C * ((2 : ℝ) ^ j) ^ s * kpDecayInt n)
  integralOperatorLp (kpKernelLo p j r) 2 (continuous_kpKernelLo hp j r).aestronglyMeasurable
    (A := B) (B := B)
    (ae_of_all _ fun x ↦ by
      rw [ENNReal.ofNNReal_toNNReal]
      refine lintegral_le_of_decay (D := C * ((2 : ℝ) ^ j) ^ s) (by have := hC.1; positivity)
        j x fun y ↦ ?_
      rw [← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ((hC.2.1 j r x y).trans_eq ?_)
      rw [Real.rpow_add (by positivity)]; ring)
    (ae_of_all _ fun y ↦ by
      rw [ENNReal.ofNNReal_toNNReal]
      refine lintegral_le_of_decay (D := C * ((2 : ℝ) ^ j) ^ s) (by have := hC.1; positivity)
        j y fun x ↦ ?_
      rw [← ofReal_norm, norm_sub_rev]
      refine ENNReal.ofReal_le_ofReal ((hC.2.1 j r x y).trans_eq ?_)
      rw [Real.rpow_add (by positivity)]; ring)

/-- High-spatial-frequency remainder of `(kpPiece p j).quantizeLp 2` as a bounded operator
on `L²`. -/
def kpOpHi {n : ℕ} {s : ℝ} (p : Symbol n ℂ ℂ s) (hp : p.IsUniform) (j r : ℕ) :
    Lp ℂ 2 (volume : Measure (CoordinateSpace n)) →L[ℂ]
      Lp ℂ 2 (volume : Measure (CoordinateSpace n)) :=
  let C := (exists_kpKernelLoHi_bounds hp).choose
  let hC := (exists_kpKernelLoHi_bounds hp).choose_spec
  let B : ℝ≥0 := Real.toNNReal (C * ((2 : ℝ) ^ r)⁻¹ * ((2 : ℝ) ^ j) ^ s * kpDecayInt n)
  integralOperatorLp (kpKernelHi p j r) 2 (continuous_kpKernelHi hp j r).aestronglyMeasurable
    (A := B) (B := B)
    (ae_of_all _ fun x ↦ by
      rw [ENNReal.ofNNReal_toNNReal]
      refine lintegral_le_of_decay (D := C * ((2 : ℝ) ^ r)⁻¹ * ((2 : ℝ) ^ j) ^ s)
        (by have := hC.1; positivity) j x fun y ↦ ?_
      rw [← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ((hC.2.2.2.1 j r x y).trans_eq ?_)
      rw [Real.rpow_add (by positivity)]
      ring)
    (ae_of_all _ fun y ↦ by
      rw [ENNReal.ofNNReal_toNNReal]
      refine lintegral_le_of_decay (D := C * ((2 : ℝ) ^ r)⁻¹ * ((2 : ℝ) ^ j) ^ s)
        (by have := hC.1; positivity) j y fun x ↦ ?_
      rw [← ofReal_norm, norm_sub_rev]
      refine ENNReal.ofReal_le_ofReal ((hC.2.2.2.1 j r x y).trans_eq ?_)
      rw [Real.rpow_add (by positivity)]
      ring)

theorem coeFn_kpOpLo {n : ℕ} {s : ℝ} {p : Symbol n ℂ ℂ s} (hp : p.IsUniform) (j r : ℕ)
    (u : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) :
    kpOpLo p hp j r u =ᵐ[volume] fun x ↦ ∫ y, kpKernelLo p j r x y (u y) :=
  coeFn_integralOperatorLp u

theorem coeFn_kpOpHi {n : ℕ} {s : ℝ} {p : Symbol n ℂ ℂ s} (hp : p.IsUniform) (j r : ℕ)
    (u : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) :
    kpOpHi p hp j r u =ᵐ[volume] fun x ↦ ∫ y, kpKernelHi p j r x y (u y) :=
  coeFn_integralOperatorLp u

/-- `kpOpLo p hp j r + kpOpHi p hp j r = (kpPiece p j).quantizeLp 2`. -/
@[simp]
theorem kpOpLo_add_kpOpHi {n : ℕ} {s : ℝ} {p : Symbol n ℂ ℂ s} (hp : p.IsUniform)
    (j r : ℕ) :
    kpOpLo p hp j r + kpOpHi p hp j r =
      (kpPiece p j).quantizeLp 2 (by linarith) (kpPiece_isUniform hp j) := by
  have hm : -(n + 1 : ℝ) < -(n : ℝ) := by linarith
  have hsub : (kpPiece p j).quantizeLp 2 hm (kpPiece_isUniform hp j) - kpOpLo p hp j r =
      kpOpHi p hp j r := by
    refine ContinuousLinearMap.ext fun u ↦ (integralOperatorLp_eq_iff.2 ?_).symm
    have hlo_int := ae_integrable_apply_of_memLp
      (continuous_kpKernelLo hp j r).aestronglyMeasurable (Lp.memLp u) (by norm_num)
      (A := Real.toNNReal ((exists_kpKernelLoHi_bounds hp).choose * ((2 : ℝ) ^ j) ^ s *
        kpDecayInt n))
      (B := Real.toNNReal ((exists_kpKernelLoHi_bounds hp).choose * ((2 : ℝ) ^ j) ^ s *
        kpDecayInt n))
      (ae_of_all _ fun x ↦ by
        rw [ENNReal.ofNNReal_toNNReal]
        refine lintegral_le_of_decay (D := (exists_kpKernelLoHi_bounds hp).choose *
          ((2 : ℝ) ^ j) ^ s)
          (by have := (exists_kpKernelLoHi_bounds hp).choose_spec.1; positivity)
          j x fun y ↦ ?_
        rw [← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal
          (((exists_kpKernelLoHi_bounds hp).choose_spec.2.1 j r x y).trans_eq ?_)
        rw [Real.rpow_add (by positivity)]; ring)
      (ae_of_all _ fun y ↦ by
        rw [ENNReal.ofNNReal_toNNReal]
        refine lintegral_le_of_decay (D := (exists_kpKernelLoHi_bounds hp).choose *
          ((2 : ℝ) ^ j) ^ s)
          (by have := (exists_kpKernelLoHi_bounds hp).choose_spec.1; positivity)
          j y fun x ↦ ?_
        rw [← ofReal_norm, norm_sub_rev]
        refine ENNReal.ofReal_le_ofReal
          (((exists_kpKernelLoHi_bounds hp).choose_spec.2.1 j r x y).trans_eq ?_)
        rw [Real.rpow_add (by positivity)]; ring)
    obtain ⟨C, hC0, hdec, _⟩ := exists_kpKernel_bounds hp
    have hK_int := ae_integrable_apply_of_memLp
      (continuous_kpKernel p j).aestronglyMeasurable (Lp.memLp u) (by norm_num)
      (A := Real.toNNReal (C * ((2 : ℝ) ^ j) ^ s * kpDecayInt n))
      (B := Real.toNNReal (C * ((2 : ℝ) ^ j) ^ s * kpDecayInt n))
      (ae_of_all _ fun x ↦ by
        rw [ENNReal.ofNNReal_toNNReal]
        refine lintegral_le_of_decay (D := C * ((2 : ℝ) ^ j) ^ s) (by positivity)
          j x fun y ↦ ?_
        rw [← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ((hdec j x y).trans_eq ?_)
        rw [Real.rpow_add (by positivity)]; ring)
      (ae_of_all _ fun y ↦ by
        rw [ENNReal.ofNNReal_toNNReal]
        refine lintegral_le_of_decay (D := C * ((2 : ℝ) ^ j) ^ s) (by positivity)
          j y fun x ↦ ?_
        rw [← ofReal_norm, norm_sub_rev]
        refine ENNReal.ofReal_le_ofReal ((hdec j x y).trans_eq ?_)
        rw [Real.rpow_add (by positivity)]; ring)
    filter_upwards [hK_int, hlo_int,
      Symbol.coeFn_quantizeLp (a := kpPiece p j) (hm := hm) (ha := kpPiece_isUniform hp j) u,
      coeFn_kpOpLo hp j r u,
      Lp.coeFn_sub ((kpPiece p j).quantizeLp 2 hm (kpPiece_isUniform hp j) u)
        (kpOpLo p hp j r u)] with x h1 h2 e1 e2 esub
    rw [sub_apply, esub, Pi.sub_apply, e1, e2]
    simp_rw [← kpKernel_def]
    rw [← integral_sub h1 h2]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    rw [← kpKernelLo_add_kpKernelHi p j r x y, add_apply, add_sub_cancel_left]
  rw [← hsub, add_sub_cancel]

/-- Uniform `L²` and `L^∞` operator bounds for `kpPiece`, `kpOpLo`, and `kpOpHi`. -/
theorem exists_kpOp_bounds {n : ℕ} {s : ℝ} {p : Symbol n ℂ ℂ s} (hp : p.IsUniform) :
    ∃ C : ℝ, 0 < C ∧
      (∀ (j : ℕ), ‖(kpPiece p j).quantizeLp 2 (by linarith)
        (kpPiece_isUniform hp j)‖ ≤ C * ((2 : ℝ) ^ j) ^ s) ∧
      (∀ (j r : ℕ), ‖kpOpLo p hp j r‖ ≤ C * ((2 : ℝ) ^ j) ^ s) ∧
      (∀ (j r : ℕ),
        ‖kpOpHi p hp j r‖ ≤ C * ((2 : ℝ) ^ r)⁻¹ * ((2 : ℝ) ^ j) ^ s) ∧
      (∀ (j : ℕ) (u : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) {M : ℝ},
        (∀ᵐ x, ‖u x‖ ≤ M) →
        ∀ᵐ x, ‖(kpPiece p j).quantizeLp 2 (by linarith)
          (kpPiece_isUniform hp j) u x‖ ≤ C * ((2 : ℝ) ^ j) ^ s * M) ∧
      (∀ (j r : ℕ) (u : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) {M : ℝ},
        (∀ᵐ x, ‖u x‖ ≤ M) →
        ∀ᵐ x, ‖kpOpLo p hp j r u x‖ ≤ C * ((2 : ℝ) ^ j) ^ s * M) ∧
      (∀ (j r : ℕ) (u : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) {M : ℝ},
        (∀ᵐ x, ‖u x‖ ≤ M) →
        ∀ᵐ x, ‖kpOpHi p hp j r u x‖ ≤
          C * ((2 : ℝ) ^ r)⁻¹ * ((2 : ℝ) ^ j) ^ s * M) := by
  have hm : -(n + 1 : ℝ) < -(n : ℝ) := by linarith
  obtain ⟨C₀, hC₀, hdec₀, _⟩ := exists_kpKernel_bounds hp
  set C₁ := (exists_kpKernelLoHi_bounds hp).choose
  have hC₁ := (exists_kpKernelLoHi_bounds hp).choose_spec
  set C : ℝ := max (max C₀ C₁ * kpDecayInt n) 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hC₀_le : C₀ * kpDecayInt n ≤ C :=
    (mul_le_mul_of_nonneg_right (le_max_left C₀ C₁) (kpDecayInt_nonneg n)).trans
      (le_max_left _ _)
  have hC₁_le : C₁ * kpDecayInt n ≤ C :=
    (mul_le_mul_of_nonneg_right (le_max_right C₀ C₁) (kpDecayInt_nonneg n)).trans
      (le_max_left _ _)
  have hlinf :
      ∀ {K : CoordinateSpace n → CoordinateSpace n → ℂ →L[ℂ] ℂ}
        {D : ℝ} (hD : 0 ≤ D) (j : ℕ)
        (hK : ∀ x y, ‖K x y‖ ≤ D * ((2 : ℝ) ^ j) ^ (n : ℝ) *
          ((1 + (2 : ℝ) ^ j * ‖x - y‖) ^ (n + 1))⁻¹)
        {u : Lp ℂ 2 (volume : Measure (CoordinateSpace n))} {M : ℝ}
        (hu : ∀ᵐ y, ‖u y‖ ≤ M) (x : CoordinateSpace n),
        ‖∫ y, K x y (u y)‖ ≤ D * kpDecayInt n * M := by
    intro K D hD j hK u M hu x
    have hM : 0 ≤ M := by
      have : NeZero (volume : Measure (CoordinateSpace n)) :=
        ⟨fun h0 ↦ (Metric.measure_ball_pos volume (0 : CoordinateSpace n) one_pos).ne'
          (by simp [h0])⟩
      obtain ⟨y, hy⟩ := hu.exists
      exact (norm_nonneg (u y)).trans hy
    have hrow : ∫⁻ y, ‖K x y‖ₑ ∂volume ≤ ENNReal.ofReal (D * kpDecayInt n) := by
      refine lintegral_le_of_decay hD j x fun y ↦ ?_
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hK x y)
    have hen : ‖∫ y, K x y (u y)‖ₑ ≤ ENNReal.ofReal (D * kpDecayInt n * M) := by
      calc ‖∫ y, K x y (u y)‖ₑ
          ≤ ∫⁻ y, ‖K x y (u y)‖ₑ ∂volume := eNorm_integral_le_lintegral_eNorm _
        _ ≤ ∫⁻ y, ‖K x y‖ₑ * ENNReal.ofReal M ∂volume := by
            refine lintegral_mono_ae (hu.mono fun y hy ↦ ?_)
            refine ((K x y).le_opENorm (u y)).trans ?_
            gcongr
            rw [← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal hy
        _ = (∫⁻ y, ‖K x y‖ₑ ∂volume) * ENNReal.ofReal M :=
            lintegral_mul_const' _ _ (by simp)
        _ ≤ ENNReal.ofReal (D * kpDecayInt n) * ENNReal.ofReal M := by gcongr
        _ = ENNReal.ofReal (D * kpDecayInt n * M) :=
            (ENNReal.ofReal_mul (mul_nonneg hD (kpDecayInt_nonneg n))).symm
    rw [← ofReal_norm] at hen
    exact (ENNReal.ofReal_le_ofReal_iff (by have := kpDecayInt_nonneg n; positivity)).1 hen
  refine ⟨C, hC_pos, fun j ↦ ?_, fun j r ↦ ?_, fun j r ↦ ?_, fun j u M hu ↦ ?_,
    fun j r u M hu ↦ ?_, fun j r u M hu ↦ ?_⟩
  · have hrow : ∀ x, ∫⁻ y, ‖kpKernel p j x y‖ₑ ∂volume ≤
        Real.toNNReal (C₀ * ((2 : ℝ) ^ j) ^ s * kpDecayInt n) := fun x ↦ by
      rw [ENNReal.ofNNReal_toNNReal]
      refine lintegral_le_of_decay (D := C₀ * ((2 : ℝ) ^ j) ^ s) (by positivity)
        j x fun y ↦ ?_
      rw [← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ((hdec₀ j x y).trans_eq ?_)
      rw [Real.rpow_add (by positivity)]
      ring
    have hcol : ∀ y, ∫⁻ x, ‖kpKernel p j x y‖ₑ ∂volume ≤
        Real.toNNReal (C₀ * ((2 : ℝ) ^ j) ^ s * kpDecayInt n) := fun y ↦ by
      rw [ENNReal.ofNNReal_toNNReal]
      refine lintegral_le_of_decay (D := C₀ * ((2 : ℝ) ^ j) ^ s) (by positivity)
        j y fun x ↦ ?_
      rw [← ofReal_norm, norm_sub_rev]
      refine ENNReal.ofReal_le_ofReal ((hdec₀ j x y).trans_eq ?_)
      rw [Real.rpow_add (by positivity)]
      ring
    have heq : (kpPiece p j).quantizeLp 2 hm (kpPiece_isUniform hp j) =
        integralOperatorLp (kpKernel p j) 2 (continuous_kpKernel p j).aestronglyMeasurable
          (ae_of_all _ hrow) (ae_of_all _ hcol) :=
      ContinuousLinearMap.ext fun u ↦ (integralOperatorLp_eq_iff.2 (by
        filter_upwards [Symbol.coeFn_quantizeLp (a := kpPiece p j) (hm := hm)
          (ha := kpPiece_isUniform hp j) u] with x hx
        rw [hx]
        simp_rw [← kpKernel_def])).symm
    rw [heq]
    refine norm_integralOperatorLp_le_max.trans ?_
    rw [max_self, Real.coe_toNNReal _ (by have := kpDecayInt_nonneg n; positivity)]
    calc C₀ * ((2 : ℝ) ^ j) ^ s * kpDecayInt n
        = C₀ * kpDecayInt n * ((2 : ℝ) ^ j) ^ s := by ring
      _ ≤ C * ((2 : ℝ) ^ j) ^ s := mul_le_mul_of_nonneg_right hC₀_le (by positivity)
  · refine norm_integralOperatorLp_le_max.trans ?_
    rw [max_self, Real.coe_toNNReal _ (by have := hC₁.1; have := kpDecayInt_nonneg n; positivity)]
    calc C₁ * ((2 : ℝ) ^ j) ^ s * kpDecayInt n
        = C₁ * kpDecayInt n * ((2 : ℝ) ^ j) ^ s := by ring
      _ ≤ C * ((2 : ℝ) ^ j) ^ s := mul_le_mul_of_nonneg_right hC₁_le (by positivity)
  · refine norm_integralOperatorLp_le_max.trans ?_
    rw [max_self, Real.coe_toNNReal _ (by have := hC₁.1; have := kpDecayInt_nonneg n; positivity)]
    calc C₁ * ((2 : ℝ) ^ r)⁻¹ * ((2 : ℝ) ^ j) ^ s * kpDecayInt n
        = C₁ * kpDecayInt n * ((2 : ℝ) ^ r)⁻¹ * ((2 : ℝ) ^ j) ^ s := by ring
      _ ≤ C * ((2 : ℝ) ^ r)⁻¹ * ((2 : ℝ) ^ j) ^ s := by gcongr
  · filter_upwards [Symbol.coeFn_quantizeLp (a := kpPiece p j) (hm := hm)
      (ha := kpPiece_isUniform hp j) u] with x hx
    rw [hx]
    simp_rw [← kpKernel_def]
    have hM : 0 ≤ M := by
      have : NeZero (volume : Measure (CoordinateSpace n)) :=
        ⟨fun h0 ↦ (Metric.measure_ball_pos volume (0 : CoordinateSpace n) one_pos).ne'
          (by simp [h0])⟩
      obtain ⟨y, hy⟩ := hu.exists
      exact (norm_nonneg (u y)).trans hy
    refine (hlinf (K := kpKernel p j) (D := C₀ * ((2 : ℝ) ^ j) ^ s) (by positivity) j
      (fun x y ↦ (hdec₀ j x y).trans_eq (by rw [Real.rpow_add (by positivity)]; ring))
      hu x).trans ?_
    calc C₀ * ((2 : ℝ) ^ j) ^ s * kpDecayInt n * M
        = (C₀ * kpDecayInt n) * ((2 : ℝ) ^ j) ^ s * M := by ring
      _ ≤ C * ((2 : ℝ) ^ j) ^ s * M := by gcongr
  · filter_upwards [coeFn_kpOpLo hp j r u] with x hx
    rw [hx]
    have hM : 0 ≤ M := by
      have : NeZero (volume : Measure (CoordinateSpace n)) :=
        ⟨fun h0 ↦ (Metric.measure_ball_pos volume (0 : CoordinateSpace n) one_pos).ne'
          (by simp [h0])⟩
      obtain ⟨y, hy⟩ := hu.exists
      exact (norm_nonneg (u y)).trans hy
    refine (hlinf (K := kpKernelLo p j r) (D := C₁ * ((2 : ℝ) ^ j) ^ s)
      (by have := hC₁.1; positivity) j
      (fun x y ↦ (hC₁.2.1 j r x y).trans_eq
        (by dsimp only [C₁]; rw [Real.rpow_add (by positivity)]; ring))
      hu x).trans ?_
    calc C₁ * ((2 : ℝ) ^ j) ^ s * kpDecayInt n * M
        = (C₁ * kpDecayInt n) * ((2 : ℝ) ^ j) ^ s * M := by ring
      _ ≤ C * ((2 : ℝ) ^ j) ^ s * M := by gcongr
  · filter_upwards [coeFn_kpOpHi hp j r u] with x hx
    rw [hx]
    have hM : 0 ≤ M := by
      have : NeZero (volume : Measure (CoordinateSpace n)) :=
        ⟨fun h0 ↦ (Metric.measure_ball_pos volume (0 : CoordinateSpace n) one_pos).ne'
          (by simp [h0])⟩
      obtain ⟨y, hy⟩ := hu.exists
      exact (norm_nonneg (u y)).trans hy
    refine (hlinf (K := kpKernelHi p j r) (D := C₁ * ((2 : ℝ) ^ r)⁻¹ * ((2 : ℝ) ^ j) ^ s)
      (by have := hC₁.1; positivity) j
      (fun x y ↦ (hC₁.2.2.2.1 j r x y).trans_eq
        (by dsimp only [C₁]; rw [Real.rpow_add (by positivity)]; ring))
      hu x).trans ?_
    calc C₁ * ((2 : ℝ) ^ r)⁻¹ * ((2 : ℝ) ^ j) ^ s * kpDecayInt n * M
        = (C₁ * kpDecayInt n) * ((2 : ℝ) ^ r)⁻¹ * ((2 : ℝ) ^ j) ^ s * M := by ring
      _ ≤ C * ((2 : ℝ) ^ r)⁻¹ * ((2 : ℝ) ^ j) ^ s * M := by gcongr

/-- **General Schur commutator estimate**: if `K` defines a bounded integral operator `T` on `L²`
with first-moment row and column bounds `≤ D`, and `a` is continuous and `L`-Lipschitz, then
`‖T(a · u) - a · T(u)‖₂ ≤ L * D * ‖u‖₂`. -/
theorem norm_commutator_integralOperatorLp_le {n : ℕ}
    {K : CoordinateSpace n → CoordinateSpace n → ℂ →L[ℂ] ℂ}
    (hK : AEStronglyMeasurable (Function.uncurry K) (volume.prod volume))
    {A B D : ℝ≥0}
    (hA : ∀ᵐ x, ∫⁻ y, ‖K x y‖ₑ ∂volume ≤ A)
    (hB : ∀ᵐ y, ∫⁻ x, ‖K x y‖ₑ ∂volume ≤ B)
    (hA1 : ∀ᵐ x, ∫⁻ y, ‖x - y‖ₑ * ‖K x y‖ₑ ∂volume ≤ D)
    (hB1 : ∀ᵐ y, ∫⁻ x, ‖x - y‖ₑ * ‖K x y‖ₑ ∂volume ≤ D)
    {a : CoordinateSpace n → ℂ} {L : ℝ} (hL : 0 ≤ L)
    (ha_cont : Continuous a) (ha_lip : ∀ x y, ‖a x - a y‖ ≤ L * ‖x - y‖)
    {u au aTu : Lp ℂ 2 (volume : Measure (CoordinateSpace n))}
    (hau : (au : CoordinateSpace n → ℂ) =ᵐ[volume] fun x ↦ a x * u x)
    (haTu : (aTu : CoordinateSpace n → ℂ) =ᵐ[volume]
      fun x ↦ a x * integralOperatorLp K 2 hK hA hB u x) :
    ‖integralOperatorLp K 2 hK hA hB au - aTu‖ ≤ L * D * ‖u‖ := by
  let Ka : CoordinateSpace n → CoordinateSpace n → ℂ →L[ℂ] ℂ :=
    fun x y ↦ (a y - a x) • K x y
  have hKa_meas : AEStronglyMeasurable (Function.uncurry Ka) (volume.prod volume) :=
    ((ha_cont.comp continuous_snd).sub
      (ha_cont.comp continuous_fst)).aestronglyMeasurable.smul hK
  have hKa_enorm :
      ∀ x y, ‖Ka x y‖ₑ ≤ ENNReal.ofReal L * (‖x - y‖ₑ * ‖K x y‖ₑ) := fun x y ↦ by
    change ‖(a y - a x) • K x y‖ₑ ≤ _
    rw [eNorm_smul, ← mul_assoc]
    gcongr
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hL]
    refine ENNReal.ofReal_le_ofReal ?_
    simpa [norm_sub_rev] using ha_lip y x
  set E : ℝ≥0 := L.toNNReal * D
  have hKa_row : ∀ᵐ x, ∫⁻ y, ‖Ka x y‖ₑ ∂volume ≤ E := by
    filter_upwards [hA1] with x hx
    calc ∫⁻ y, ‖Ka x y‖ₑ ∂volume
        ≤ ∫⁻ y, ENNReal.ofReal L * (‖x - y‖ₑ * ‖K x y‖ₑ) ∂volume :=
          lintegral_mono fun y ↦ hKa_enorm x y
      _ = ENNReal.ofReal L * ∫⁻ y, ‖x - y‖ₑ * ‖K x y‖ₑ ∂volume :=
          lintegral_const_mul' _ _ (by simp)
      _ ≤ ENNReal.ofReal L * D := by gcongr
      _ = E := by simp [E, ENNReal.ofNNReal_toNNReal]
  have hKa_col : ∀ᵐ y, ∫⁻ x, ‖Ka x y‖ₑ ∂volume ≤ E := by
    filter_upwards [hB1] with y hy
    calc ∫⁻ x, ‖Ka x y‖ₑ ∂volume
        ≤ ∫⁻ x, ENNReal.ofReal L * (‖x - y‖ₑ * ‖K x y‖ₑ) ∂volume :=
          lintegral_mono fun x ↦ hKa_enorm x y
      _ = ENNReal.ofReal L * ∫⁻ x, ‖x - y‖ₑ * ‖K x y‖ₑ ∂volume :=
          lintegral_const_mul' _ _ (by simp)
      _ ≤ ENNReal.ofReal L * D := by gcongr
      _ = E := by simp [E, ENNReal.ofNNReal_toNNReal]
  have hcomm_eq : integralOperatorLp K 2 hK hA hB au - aTu =
      integralOperatorLp Ka 2 hKa_meas hKa_row hKa_col u := by
    refine (integralOperatorLp_eq_iff.2 ?_).symm
    filter_upwards [ae_integrable_apply_of_memLp hK (Lp.memLp au) (by norm_num) hA hB,
      ae_integrable_apply_of_memLp hK (Lp.memLp u) (by norm_num) hA hB,
      coeFn_integralOperatorLp (hK := hK) (hA := hA) (hB := hB) au,
      coeFn_integralOperatorLp (hK := hK) (hA := hA) (hB := hB) u,
      haTu, Lp.coeFn_sub (integralOperatorLp K 2 hK hA hB au) aTu]
      with x hau_i hu_i h1 h2 h3 hsub
    rw [hsub, Pi.sub_apply, h1, h3, h2]
    have h1' : ∫ y, K x y (au y) = ∫ y, K x y (a y * u y) :=
      integral_congr_ae (hau.mono fun y hy ↦ by dsimp only; rw [hy])
    have hau_i' : Integrable (fun y ↦ K x y (a y * u y)) volume :=
      hau_i.congr (hau.mono fun y hy ↦ by dsimp only; rw [hy])
    have h2' : a x * ∫ y, K x y (u y) = ∫ y, a x * K x y (u y) :=
      (integral_const_mul (a x) _).symm
    rw [h1', h2', ← integral_sub hau_i' (hu_i.const_mul (a x))]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    change ((a y - a x) • K x y) (u y) = K x y (a y * u y) - a x * K x y (u y)
    rw [smul_apply, sub_smul, ← smul_eq_mul (a y), map_smul,
      smul_eq_mul, smul_eq_mul]
  rw [hcomm_eq]
  have hnorm := (integralOperatorLp Ka 2 hKa_meas hKa_row hKa_col).le_of_opNorm_le
    norm_integralOperatorLp_le_max u
  refine hnorm.trans_eq ?_
  rw [max_self]
  simp [E, Real.coe_toNNReal L hL]

/-- Uniform `L²` commutator bounds for `kpOpLo p hp j r` and `kpOpHi p hp j r` against Lipschitz
multipliers `a`. -/
theorem exists_kpOp_commutator_bounds {n : ℕ} {s : ℝ} {p : Symbol n ℂ ℂ s}
    (hp : p.IsUniform) :
    ∃ C : ℝ, 0 < C ∧
      (∀ (j r : ℕ) {a : CoordinateSpace n → ℂ} {L : ℝ}, 0 ≤ L →
        Continuous a → (∀ x y, ‖a x - a y‖ ≤ L * ‖x - y‖) →
        ∀ {u au aTu : Lp ℂ 2 (volume : Measure (CoordinateSpace n))},
          ((au : CoordinateSpace n → ℂ) =ᵐ[volume] fun x ↦ a x * u x) →
          ((aTu : CoordinateSpace n → ℂ) =ᵐ[volume] fun x ↦ a x * kpOpLo p hp j r u x) →
          ‖kpOpLo p hp j r au - aTu‖ ≤ C * L * ((2 : ℝ) ^ j) ^ (s - 1) * ‖u‖) ∧
      (∀ (j r : ℕ) {a : CoordinateSpace n → ℂ} {L : ℝ}, 0 ≤ L →
        Continuous a → (∀ x y, ‖a x - a y‖ ≤ L * ‖x - y‖) →
        ∀ {u au aTu : Lp ℂ 2 (volume : Measure (CoordinateSpace n))},
          ((au : CoordinateSpace n → ℂ) =ᵐ[volume] fun x ↦ a x * u x) →
          ((aTu : CoordinateSpace n → ℂ) =ᵐ[volume] fun x ↦ a x * kpOpHi p hp j r u x) →
          ‖kpOpHi p hp j r au - aTu‖ ≤
            C * L * ((2 : ℝ) ^ r)⁻¹ * ((2 : ℝ) ^ j) ^ (s - 1) * ‖u‖) := by
  set C₁ := (exists_kpKernelLoHi_bounds hp).choose
  have hC₁ := (exists_kpKernelLoHi_bounds hp).choose_spec
  refine ⟨C₁ * kpDecayInt n + 1,
    by have := hC₁.1; have := kpDecayInt_nonneg n; positivity,
    fun j r a L hL hcont hlip u au aTu hau haTu ↦ ?_,
    fun j r a L hL hcont hlip u au aTu hau haTu ↦ ?_⟩
  · set D : ℝ≥0 := Real.toNNReal (C₁ * ((2 : ℝ) ^ j) ^ (s - 1) * kpDecayInt n)
    have hD_row :
        ∀ᵐ x, ∫⁻ y, ‖x - y‖ₑ * ‖kpKernelLo p j r x y‖ₑ ∂volume ≤ D :=
      ae_of_all _ fun x ↦ by
        rw [ENNReal.ofNNReal_toNNReal]
        refine lintegral_le_of_decay (D := C₁ * ((2 : ℝ) ^ j) ^ (s - 1))
          (by have := hC₁.1; positivity) j x fun y ↦ ?_
        rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ((hC₁.2.2.1 j r x y).trans_eq ?_)
        dsimp only [C₁]
        rw [Real.rpow_add (by positivity)]
        ring
    have hD_col :
        ∀ᵐ y, ∫⁻ x, ‖x - y‖ₑ * ‖kpKernelLo p j r x y‖ₑ ∂volume ≤ D :=
      ae_of_all _ fun y ↦ by
        rw [ENNReal.ofNNReal_toNNReal]
        refine lintegral_le_of_decay (D := C₁ * ((2 : ℝ) ^ j) ^ (s - 1))
          (by have := hC₁.1; positivity) j y fun x ↦ ?_
        rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
          norm_sub_rev y x]
        refine ENNReal.ofReal_le_ofReal ((hC₁.2.2.1 j r x y).trans_eq ?_)
        dsimp only [C₁]
        rw [Real.rpow_add (by positivity)]
        ring
    have hcomm := norm_commutator_integralOperatorLp_le
      (hK := (continuous_kpKernelLo hp j r).aestronglyMeasurable)
      (hA := _) (hB := _) hD_row hD_col hL hcont hlip hau haTu
    refine hcomm.trans ?_
    rw [Real.coe_toNNReal _ (by have := hC₁.1; have := kpDecayInt_nonneg n; positivity)]
    have hle : C₁ * kpDecayInt n ≤ C₁ * kpDecayInt n + 1 := by linarith
    calc L * (C₁ * ((2 : ℝ) ^ j) ^ (s - 1) * kpDecayInt n) * ‖u‖
        = (C₁ * kpDecayInt n) * L * ((2 : ℝ) ^ j) ^ (s - 1) * ‖u‖ := by ring
      _ ≤ (C₁ * kpDecayInt n + 1) * L * ((2 : ℝ) ^ j) ^ (s - 1) * ‖u‖ := by gcongr
  · set D : ℝ≥0 :=
      Real.toNNReal (C₁ * ((2 : ℝ) ^ r)⁻¹ * ((2 : ℝ) ^ j) ^ (s - 1) * kpDecayInt n)
    have hD_row :
        ∀ᵐ x, ∫⁻ y, ‖x - y‖ₑ * ‖kpKernelHi p j r x y‖ₑ ∂volume ≤ D :=
      ae_of_all _ fun x ↦ by
        rw [ENNReal.ofNNReal_toNNReal]
        refine lintegral_le_of_decay (D := C₁ * ((2 : ℝ) ^ r)⁻¹ * ((2 : ℝ) ^ j) ^ (s - 1))
          (by have := hC₁.1; positivity) j x fun y ↦ ?_
        rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ((hC₁.2.2.2.2 j r x y).trans_eq ?_)
        dsimp only [C₁]
        rw [Real.rpow_add (by positivity)]
        ring
    have hD_col :
        ∀ᵐ y, ∫⁻ x, ‖x - y‖ₑ * ‖kpKernelHi p j r x y‖ₑ ∂volume ≤ D :=
      ae_of_all _ fun y ↦ by
        rw [ENNReal.ofNNReal_toNNReal]
        refine lintegral_le_of_decay (D := C₁ * ((2 : ℝ) ^ r)⁻¹ * ((2 : ℝ) ^ j) ^ (s - 1))
          (by have := hC₁.1; positivity) j y fun x ↦ ?_
        rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
          norm_sub_rev y x]
        refine ENNReal.ofReal_le_ofReal ((hC₁.2.2.2.2 j r x y).trans_eq ?_)
        dsimp only [C₁]
        rw [Real.rpow_add (by positivity)]
        ring
    have hcomm := norm_commutator_integralOperatorLp_le
      (hK := (continuous_kpKernelHi hp j r).aestronglyMeasurable)
      (hA := _) (hB := _) hD_row hD_col hL hcont hlip hau haTu
    refine hcomm.trans ?_
    rw [Real.coe_toNNReal _ (by have := hC₁.1; have := kpDecayInt_nonneg n; positivity)]
    have hle : C₁ * kpDecayInt n ≤ C₁ * kpDecayInt n + 1 := by linarith
    calc L * (C₁ * ((2 : ℝ) ^ r)⁻¹ * ((2 : ℝ) ^ j) ^ (s - 1) * kpDecayInt n) * ‖u‖
        = (C₁ * kpDecayInt n) * L * ((2 : ℝ) ^ r)⁻¹ *
            ((2 : ℝ) ^ j) ^ (s - 1) * ‖u‖ := by ring
      _ ≤ (C₁ * kpDecayInt n + 1) * L * ((2 : ℝ) ^ r)⁻¹ *
            ((2 : ℝ) ^ j) ^ (s - 1) * ‖u‖ := by gcongr

/-! ### Frequency-support expansion of `kpOpLo` -/

/-- Helper: convolution-kernel `L² × L²` integrability for a rescaled decay kernel. -/
private theorem integrable_decay_mul_norm_mul_norm {n : ℕ} (j : ℕ)
    {u v : CoordinateSpace n → ℝ} (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    Integrable (fun q : CoordinateSpace n × CoordinateSpace n ↦
      ((1 + (2 : ℝ) ^ j * ‖q.1 - q.2‖) ^ (n + 1))⁻¹ * (‖u q.1‖ * ‖v q.2‖))
      (volume.prod volume) := by
  have hdec_int : Integrable
      (fun w : CoordinateSpace n ↦ ((1 + (2 : ℝ) ^ j * ‖w‖) ^ (n + 1))⁻¹) volume := by
    have h := (integrable_one_add_norm (μ := (volume : Measure (CoordinateSpace n)))
      (r := n + 1) (by simp)).comp_smul (by positivity : ((2 : ℝ) ^ j) ≠ 0)
    refine h.congr (.of_forall fun w ↦ ?_)
    dsimp only
    rw [norm_smul, Real.norm_of_nonneg (by positivity), Real.rpow_neg (by positivity),
      ← Nat.cast_one, ← Nat.cast_add, Real.rpow_natCast]
  have hmp : MeasurePreserving
      (fun q : CoordinateSpace n × CoordinateSpace n ↦ (q.1, q.1 - q.2))
      (volume.prod volume) (volume.prod volume) := by
    have hm_fun : Measurable
        (fun q : CoordinateSpace n × CoordinateSpace n ↦ (q.1, q.1 - q.2)) :=
      (continuous_fst.prodMk (continuous_fst.sub continuous_snd)).measurable
    refine ⟨hm_fun, ?_⟩
    symm
    refine Measure.prod_eq fun s t hs ht ↦ ?_
    rw [Measure.map_apply hm_fun (hs.prod ht),
      Measure.prod_apply ((hs.prod ht).preimage hm_fun)]
    have heq : ∀ x, volume (Prod.mk x ⁻¹'
        ((fun q : CoordinateSpace n × CoordinateSpace n ↦ (q.1, q.1 - q.2)) ⁻¹' (s ×ˢ t))) =
        s.indicator (fun _ ↦ volume t) x := fun x ↦ by
      by_cases hx : x ∈ s
      · rw [indicator_of_mem hx]
        have hpre : Prod.mk x ⁻¹'
            ((fun q : CoordinateSpace n × CoordinateSpace n ↦
              (q.1, q.1 - q.2)) ⁻¹' (s ×ˢ t)) =
            (fun y ↦ x - y) ⁻¹' t := by
          ext y; simp [hx]
        rw [hpre,
          (Measure.measurePreserving_sub_left volume x).measure_preimage ht.nullMeasurableSet]
      · rw [indicator_of_notMem hx]
        have hpre : Prod.mk x ⁻¹'
            ((fun q : CoordinateSpace n × CoordinateSpace n ↦
              (q.1, q.1 - q.2)) ⁻¹' (s ×ˢ t)) =
            ∅ := by
          ext y; simp [hx]
        rw [hpre, measure_empty]
    simp_rw [heq]
    rw [lintegral_indicator_const hs, mul_comm]
  let ψ : (CoordinateSpace n × CoordinateSpace n) ≃ₜ
      (CoordinateSpace n × CoordinateSpace n) :=
    Homeomorph.mk
      { toFun := fun q : CoordinateSpace n × CoordinateSpace n ↦ (q.1, q.1 - q.2)
        invFun := fun q ↦ (q.1, q.1 - q.2)
        left_inv := fun ⟨a, b⟩ ↦ by simp
        right_inv := fun ⟨a, b⟩ ↦ by simp }
      (continuous_fst.prodMk (continuous_fst.sub continuous_snd))
      (continuous_fst.prodMk (continuous_fst.sub continuous_snd))
  have hterm1 : Integrable (fun q : CoordinateSpace n × CoordinateSpace n ↦
      ((1 + (2 : ℝ) ^ j * ‖q.1 - q.2‖) ^ (n + 1))⁻¹ * ‖u q.1‖ ^ 2)
      (volume.prod volume) := by
    have hprod : Integrable (fun q : CoordinateSpace n × CoordinateSpace n ↦
        ‖u q.1‖ ^ 2 * ((1 + (2 : ℝ) ^ j * ‖q.2‖) ^ (n + 1))⁻¹) (volume.prod volume) :=
      hu.norm.integrable_sq.mul_prod hdec_int
    refine ((hmp.integrable_comp_emb ψ.measurableEmbedding).2 hprod).congr
      (.of_forall fun q ↦ by dsimp only [Function.comp_apply, ψ]; ring)
  have hterm2 : Integrable (fun q : CoordinateSpace n × CoordinateSpace n ↦
      ((1 + (2 : ℝ) ^ j * ‖q.1 - q.2‖) ^ (n + 1))⁻¹ * ‖v q.2‖ ^ 2)
      (volume.prod volume) := by
    have hprod : Integrable (fun q : CoordinateSpace n × CoordinateSpace n ↦
        ‖v q.1‖ ^ 2 * ((1 + (2 : ℝ) ^ j * ‖q.2‖) ^ (n + 1))⁻¹) (volume.prod volume) :=
      hv.norm.integrable_sq.mul_prod hdec_int
    have hswap : Integrable (fun q : CoordinateSpace n × CoordinateSpace n ↦
        ((1 + (2 : ℝ) ^ j * ‖q.1 - q.2‖) ^ (n + 1))⁻¹ * ‖v q.1‖ ^ 2)
        (volume.prod volume) :=
      ((hmp.integrable_comp_emb ψ.measurableEmbedding).2 hprod).congr
        (.of_forall fun q ↦ by dsimp only [Function.comp_apply, ψ]; ring)
    refine hswap.swap.congr (.of_forall fun q ↦ ?_)
    dsimp only [Function.comp_apply, Prod.swap]
    rw [norm_sub_rev]
  refine (hterm1.add hterm2).mono' ?_ (.of_forall fun q ↦ ?_)
  · have h1_cont : Continuous fun q : CoordinateSpace n × CoordinateSpace n ↦
        ((1 + (2 : ℝ) ^ j * ‖q.1 - q.2‖) ^ (n + 1))⁻¹ :=
      ((continuous_const.add
        (continuous_const.mul (continuous_fst.sub continuous_snd).norm)).pow (n + 1)).inv₀
        fun q ↦ (by positivity : (0 : ℝ) < (1 + (2 : ℝ) ^ j * ‖q.1 - q.2‖) ^ (n + 1)).ne'
    exact h1_cont.aestronglyMeasurable.mul
      (hu.aestronglyMeasurable.norm.comp_fst.mul hv.aestronglyMeasurable.norm.comp_snd)
  · rw [Real.norm_of_nonneg (by positivity), Pi.add_apply, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    nlinarith [sq_nonneg (‖u q.1‖ - ‖v q.2‖)]

/-- Spatial mollification at scale `2^r` expands the Fourier support of `u` by at most
`closedBall 0 (2^r)`. -/
theorem ae_fourier_kpOpLo_eq_zero {n : ℕ} {s : ℝ} {p : Symbol n ℂ ℂ s} (hp : p.IsUniform)
    (j r : ℕ) {u : Lp ℂ 2 (volume : Measure (CoordinateSpace n))}
    {B : Set (CoordinateSpace n)} (hB : IsCompact B)
    (hu : ∀ᵐ ζ, ζ ∉ B →
      (𝓕 u : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) ζ = 0) :
    ∀ᵐ ζ, ζ ∉ B + closedBall (0 : CoordinateSpace n) ((2 : ℝ) ^ r) →
      (𝓕 (kpOpLo p hp j r u) : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) ζ = 0 := by
  set fu : Lp ℂ 2 (volume : Measure (CoordinateSpace n)) := 𝓕 u
  have hu1 : Integrable (fu : CoordinateSpace n → ℂ) volume :=
    integrable_fourier_of_compact_support hB hu
  have hu_inv : (u : CoordinateSpace n → ℂ) =ᵐ[volume]
      𝓕⁻ (fu : CoordinateSpace n → ℂ) :=
    ae_eq_fourierInv_of_compact_support hB hu
  refine ae_fourier_eq_zero_of_forall_inner_eq_zero
    (hB.add (isCompact_closedBall 0 ((2 : ℝ) ^ r))).isClosed fun w hw ↦ ?_
  rw [L2.inner_def]
  suffices h0 : ∫ x, kpOpLo p hp j r u x * starRingEnd ℂ (w x) = 0 by
    have hconj := congrArg (starRingEnd ℂ) h0
    rw [map_zero, ← integral_conj] at hconj
    refine (integral_congr_ae ?_).trans hconj
    filter_upwards [w.coeFn_toLp 2 volume] with x hx
    simp only [RCLike.inner_apply, hx, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    ring
  obtain ⟨C₀, hC₀, hdec₀, _⟩ := exists_kpKernel_bounds hp
  set c : ℝ := ((2 : ℝ) ^ r)⁻¹
  set Mw : ℝ := SchwartzMap.seminorm ℝ 0 0 w
  have hMw : ∀ x, ‖w x‖ ≤ Mw := fun x ↦ SchwartzMap.norm_le_seminorm ℝ w x
  -- Replace `kpOpLo u x` by its double integral and build the global `(z, (x, y))` majorant.
  have hxy_dom : Integrable (fun q : CoordinateSpace n × CoordinateSpace n ↦
      ((1 + (2 : ℝ) ^ j * ‖q.1 - q.2‖) ^ (n + 1))⁻¹ * (‖w q.1‖ * ‖u q.2‖))
      (volume.prod volume) := by
    have hw2 : MemLp (fun x ↦ ‖w x‖) 2 volume := (w.memLp 2 volume).norm
    have hu2 : MemLp (fun y ↦ ‖u y‖) 2 volume := (Lp.memLp u).norm
    simpa only [Real.norm_of_nonneg (norm_nonneg _)] using
      integrable_decay_mul_norm_mul_norm j hw2 hu2
  have htriple : Integrable
      (fun t : (CoordinateSpace n × CoordinateSpace n) × CoordinateSpace n ↦
        kpMoll n t.2 * (kpKernel p j (t.1.1 - c • t.2) (t.1.2 - c • t.2) (u t.1.2)) *
          starRingEnd ℂ (w t.1.1))
      ((volume.prod volume).prod volume) := by
    have hdom : Integrable
        (fun t : (CoordinateSpace n × CoordinateSpace n) × CoordinateSpace n ↦
          (C₀ * ((2 : ℝ) ^ j) ^ (s + n) *
            (((1 + (2 : ℝ) ^ j * ‖t.1.1 - t.1.2‖) ^ (n + 1))⁻¹ *
              (‖w t.1.1‖ * ‖u t.1.2‖))) * ‖kpMoll n t.2‖)
        ((volume.prod volume).prod volume) :=
      (hxy_dom.const_mul (C₀ * ((2 : ℝ) ^ j) ^ (s + n))).mul_prod (kpMoll n).integrable.norm
    refine hdom.mono' ?_ (.of_forall fun t ↦ ?_)
    · have hK_m : AEStronglyMeasurable
          (fun t : (CoordinateSpace n × CoordinateSpace n) × CoordinateSpace n ↦
            kpKernel p j (t.1.1 - c • t.2) (t.1.2 - c • t.2))
          ((volume.prod volume).prod volume) :=
        ((continuous_kpKernel p j).comp
          (((continuous_fst.comp continuous_fst).sub (continuous_snd.const_smul c)).prodMk
            ((continuous_snd.comp continuous_fst).sub
              (continuous_snd.const_smul c)))).aestronglyMeasurable
      have hu_m : AEStronglyMeasurable
          (fun t : (CoordinateSpace n × CoordinateSpace n) × CoordinateSpace n ↦ u t.1.2)
          ((volume.prod volume).prod volume) :=
        (Lp.aestronglyMeasurable u).comp_snd.comp_fst
      have h1 : AEStronglyMeasurable
          (fun t : (CoordinateSpace n × CoordinateSpace n) × CoordinateSpace n ↦
            kpMoll n t.2) ((volume.prod volume).prod volume) :=
        ((kpMoll n).continuous.comp continuous_snd).aestronglyMeasurable
      have h3 : AEStronglyMeasurable
          (fun t : (CoordinateSpace n × CoordinateSpace n) × CoordinateSpace n ↦
            starRingEnd ℂ (w t.1.1)) ((volume.prod volume).prod volume) :=
        (Continuous.aestronglyMeasurable (by fun_prop))
      exact (h1.mul (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable₂
        hK_m hu_m)).mul h3
    · have hdisp : (t.1.1 - c • t.2) - (t.1.2 - c • t.2) = t.1.1 - t.1.2 := by abel
      rw [norm_mul, norm_mul, Complex.norm_conj]
      have hle := (kpKernel p j (t.1.1 - c • t.2) (t.1.2 - c • t.2)).le_opNorm (u t.1.2)
      have hdec := hdec₀ j (t.1.1 - c • t.2) (t.1.2 - c • t.2)
      rw [hdisp] at hdec
      calc ‖kpMoll n t.2‖ * ‖kpKernel p j _ _ (u t.1.2)‖ * ‖w t.1.1‖
          ≤ ‖kpMoll n t.2‖ * (C₀ * ((2 : ℝ) ^ j) ^ (s + n) *
              ((1 + (2 : ℝ) ^ j * ‖t.1.1 - t.1.2‖) ^ (n + 1))⁻¹ * ‖u t.1.2‖) *
              ‖w t.1.1‖ := by
            gcongr
            exact hle.trans (mul_le_mul_of_nonneg_right hdec (norm_nonneg _))
        _ = C₀ * ((2 : ℝ) ^ j) ^ (s + n) *
              (((1 + (2 : ℝ) ^ j * ‖t.1.1 - t.1.2‖) ^ (n + 1))⁻¹ *
                (‖w t.1.1‖ * ‖u t.1.2‖)) * ‖kpMoll n t.2‖ := by ring
  -- Rewrite the pairing as the triple integral and swap `(x, y)` with `z`.
  have hstep1 : ∫ x, kpOpLo p hp j r u x * starRingEnd ℂ (w x) =
      ∫ z, ∫ q : CoordinateSpace n × CoordinateSpace n,
        kpMoll n z * (kpKernel p j (q.1 - c • z) (q.2 - c • z) (u q.2)) *
          starRingEnd ℂ (w q.1) := by
    have heq_inner : ∫ x, kpOpLo p hp j r u x * starRingEnd ℂ (w x) =
        ∫ q : CoordinateSpace n × CoordinateSpace n, ∫ z,
          kpMoll n z * (kpKernel p j (q.1 - c • z) (q.2 - c • z) (u q.2)) *
            starRingEnd ℂ (w q.1) := by
      have hprod_int : Integrable (fun q : CoordinateSpace n × CoordinateSpace n ↦
          ∫ z, kpMoll n z * (kpKernel p j (q.1 - c • z) (q.2 - c • z) (u q.2)) *
            starRingEnd ℂ (w q.1))
          (volume.prod volume) := htriple.integral_prod_left
      rw [Measure.volume_eq_prod, integral_prod _ hprod_int]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_kpOpLo hp j r u] with x hx
      rw [hx, ← integral_mul_const]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      have hclm : kpKernelLo p j r x y (u y) =
          ∫ z, kpMoll n z * (kpKernel p j (x - c • z) (y - c • z) (u y)) := by
        have hint_z : Integrable (fun z : CoordinateSpace n ↦
            kpMoll n z • kpKernel p j (x - c • z) (y - c • z)) volume := by
          have hcont : Continuous fun z : CoordinateSpace n ↦
              kpMoll n z • kpKernel p j (x - c • z) (y - c • z) :=
            (kpMoll n).continuous.smul ((continuous_kpKernel p j).comp
              ((continuous_const.sub (continuous_id.const_smul c)).prodMk
                (continuous_const.sub (continuous_id.const_smul c))))
          refine ((kpMoll n).integrable.norm.mul_const
            (C₀ * ((2 : ℝ) ^ j) ^ (s + n))).mono' hcont.aestronglyMeasurable
            (.of_forall fun z ↦ ?_)
          rw [norm_smul]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          have hdisp : (x - c • z) - (y - c • z) = x - y := by abel
          have hinv : ((1 + (2 : ℝ) ^ j * ‖x - y‖) ^ (n + 1))⁻¹ ≤ 1 := by
            rw [inv_le_one₀ (by positivity)]
            have hnn : 0 ≤ (2 : ℝ) ^ j * ‖x - y‖ := by positivity
            exact one_le_pow₀ (by linarith)
          have hle := hdec₀ j (x - c • z) (y - c • z)
          rw [hdisp] at hle
          exact hle.trans (mul_le_of_le_one_right (by positivity) hinv)
        rw [kpKernelLo_def]
        dsimp only [c] at hint_z ⊢
        rw [ContinuousLinearMap.integral_apply hint_z (u y)]
        rfl
      dsimp only
      rw [hclm, ← integral_mul_const]
    rw [heq_inner, Measure.volume_eq_prod, integral_integral_swap htriple]
  rw [hstep1]
  -- Shift `(q.1, q.2) ↦ (q.1 + c • z, q.2 + c • z)` for each `z`, then swap `z` back inside.
  have hshift_eq : ∀ z : CoordinateSpace n,
      (∫ q : CoordinateSpace n × CoordinateSpace n,
        kpMoll n z * (kpKernel p j (q.1 - c • z) (q.2 - c • z) (u q.2)) *
          starRingEnd ℂ (w q.1)) =
      ∫ q : CoordinateSpace n × CoordinateSpace n,
        kpMoll n z * (kpKernel p j q.1 q.2 (u (q.2 + c • z))) *
          starRingEnd ℂ (w (q.1 + c • z)) := fun z ↦ by
    have hmp_add : MeasurePreserving
        (fun q : CoordinateSpace n × CoordinateSpace n ↦ (q.1 + c • z, q.2 + c • z))
        (volume.prod volume) (volume.prod volume) :=
      (measurePreserving_add_right volume (c • z)).prod
        (measurePreserving_add_right volume (c • z))
    let e_add : (CoordinateSpace n × CoordinateSpace n) ≃ₜ
        (CoordinateSpace n × CoordinateSpace n) :=
      (Homeomorph.addRight (c • z)).prodCongr (Homeomorph.addRight (c • z))
    rw [Measure.volume_eq_prod, ← hmp_add.integral_comp e_add.measurableEmbedding]
    refine integral_congr_ae (.of_forall fun q ↦ ?_)
    dsimp only [Function.comp_apply]
    simp
  simp_rw [hshift_eq]
  -- Show the shifted integrand is jointly integrable on `(z, q)` so we can swap `z` inside `q`.
  have htriple_shift : Integrable
      (fun t : CoordinateSpace n × (CoordinateSpace n × CoordinateSpace n) ↦
        kpMoll n t.1 * (kpKernel p j t.2.1 t.2.2 (u (t.2.2 + c • t.1))) *
          starRingEnd ℂ (w (t.2.1 + c • t.1)))
      (volume.prod (volume.prod volume)) := by
    let φ : CoordinateSpace n × (CoordinateSpace n × CoordinateSpace n) ≃ₜ
        (CoordinateSpace n × CoordinateSpace n) × CoordinateSpace n :=
      { toFun := fun t ↦ ((t.2.1 + c • t.1, t.2.2 + c • t.1), t.1)
        invFun := fun t ↦ (t.2, (t.1.1 - c • t.2, t.1.2 - c • t.2))
        left_inv := fun ⟨z, ⟨x, y⟩⟩ ↦ by simp
        right_inv := fun ⟨⟨x, y⟩, z⟩ ↦ by simp
        continuous_toFun :=
          (((continuous_fst.comp continuous_snd).add (continuous_fst.const_smul c)).prodMk
            ((continuous_snd.comp continuous_snd).add
              (continuous_fst.const_smul c))).prodMk continuous_fst
        continuous_invFun := continuous_snd.prodMk
          (((continuous_fst.comp continuous_fst).sub (continuous_snd.const_smul c)).prodMk
            ((continuous_snd.comp continuous_fst).sub (continuous_snd.const_smul c))) }
    have hmp : MeasurePreserving φ
        (volume.prod (volume.prod volume)) ((volume.prod volume).prod volume) := by
      refine ⟨φ.continuous.measurable, ?_⟩
      symm
      refine Measure.prod_eq fun s t hs ht ↦ ?_
      rw [Measure.map_apply φ.continuous.measurable (hs.prod ht),
        Measure.prod_apply ((hs.prod ht).preimage φ.continuous.measurable)]
      have heq : ∀ z, (volume.prod volume) (Prod.mk z ⁻¹' (φ ⁻¹' (s ×ˢ t))) =
          t.indicator (fun _ ↦ (volume.prod volume) s) z := fun z ↦ by
        by_cases hz : z ∈ t
        · rw [indicator_of_mem hz]
          have hpre : Prod.mk z ⁻¹' (φ ⁻¹' (s ×ˢ t)) =
              (fun q : CoordinateSpace n × CoordinateSpace n ↦
                (q.1 + c • z, q.2 + c • z)) ⁻¹' s := by
            ext q; simp [φ, hz]
          have hmp_add : MeasurePreserving
              (fun q : CoordinateSpace n × CoordinateSpace n ↦ (q.1 + c • z, q.2 + c • z))
              (volume.prod volume) (volume.prod volume) :=
            (measurePreserving_add_right volume (c • z)).prod
              (measurePreserving_add_right volume (c • z))
          rw [hpre, hmp_add.measure_preimage hs.nullMeasurableSet]
        · rw [indicator_of_notMem hz]
          have hpre : Prod.mk z ⁻¹' (φ ⁻¹' (s ×ˢ t)) = ∅ := by
            ext q; simp [φ, hz]
          rw [hpre, measure_empty]
      simp_rw [heq]
      rw [lintegral_indicator_const ht, mul_comm]
    refine ((hmp.integrable_comp_emb φ.measurableEmbedding).2 htriple).congr
      (.of_forall fun t ↦ ?_)
    simp [φ]
  have htriple_shift' : Integrable
      (fun t : CoordinateSpace n × (CoordinateSpace n × CoordinateSpace n) ↦
        kpMoll n t.1 * (kpKernel p j t.2.1 t.2.2 (u (t.2.2 + c • t.1))) *
          starRingEnd ℂ (w (t.2.1 + c • t.1)))
      (volume.prod volume) := by
    rwa [Measure.volume_eq_prod (α := CoordinateSpace n) (β := CoordinateSpace n)]
  rw [integral_integral_swap htriple_shift']
  refine integral_eq_zero_of_ae (.of_forall fun q ↦ ?_)
  dsimp only
  simp only [Pi.zero_apply]
  -- For every fixed `q = (x', y')`, the inner `z`-integral vanishes!
  have hqmp : QuasiMeasurePreserving
      (fun z : CoordinateSpace n ↦ q.2 + c • z) volume volume :=
    (measurePreserving_add_left volume q.2).quasiMeasurePreserving.comp
      (Measure.quasiMeasurePreserving_smul volume (by positivity : c ≠ 0))
  have hae_u : (fun z : CoordinateSpace n ↦ u (q.2 + c • z)) =ᵐ[volume]
      fun z ↦ 𝓕⁻ (fu : CoordinateSpace n → ℂ) (q.2 + c • z) :=
    hqmp.ae hu_inv
  have hinner_eq : (∫ z, kpMoll n z * (kpKernel p j q.1 q.2 (u (q.2 + c • z))) *
        starRingEnd ℂ (w (q.1 + c • z))) =
      kpKernel p j q.1 q.2 (∫ z, kpMoll n z * u (q.2 + c • z) *
        starRingEnd ℂ (w (q.1 + c • z))) := by
    have hrew : ∀ z, kpMoll n z * (kpKernel p j q.1 q.2 (u (q.2 + c • z))) *
        starRingEnd ℂ (w (q.1 + c • z)) =
        kpKernel p j q.1 q.2 (kpMoll n z * u (q.2 + c • z) *
          starRingEnd ℂ (w (q.1 + c • z))) := fun z ↦ by
      have hm1 := (kpKernel p j q.1 q.2).map_smul
        (kpMoll n z * starRingEnd ℂ (w (q.1 + c • z))) (u (q.2 + c • z))
      simp only [smul_eq_mul] at hm1
      calc kpMoll n z * (kpKernel p j q.1 q.2 (u (q.2 + c • z))) *
            starRingEnd ℂ (w (q.1 + c • z))
          = (kpMoll n z * starRingEnd ℂ (w (q.1 + c • z))) *
              kpKernel p j q.1 q.2 (u (q.2 + c • z)) := by ring
        _ = kpKernel p j q.1 q.2 ((kpMoll n z * starRingEnd ℂ (w (q.1 + c • z))) *
              u (q.2 + c • z)) := hm1.symm
        _ = kpKernel p j q.1 q.2 (kpMoll n z * u (q.2 + c • z) *
              starRingEnd ℂ (w (q.1 + c • z))) := by congr 1; ring
    simp_rw [hrew]
    have hint_u : Integrable (fun z : CoordinateSpace n ↦
        kpMoll n z * u (q.2 + c • z) * starRingEnd ℂ (w (q.1 + c • z))) volume := by
      have hfu_bdd :
          ∀ x, ‖𝓕⁻ (fu : CoordinateSpace n → ℂ) x‖ ≤ ∫ η, ‖fu η‖ := fun x ↦ by
        rw [Real.fourierInv_eq]
        exact (norm_integral_le_integral_norm _).trans_eq (by simp_rw [Circle.norm_smul])
      have hdom : Integrable (fun z : CoordinateSpace n ↦
          ‖kpMoll n z‖ * ((∫ η, ‖fu η‖) * Mw)) volume :=
        (kpMoll n).integrable.norm.mul_const _
      refine hdom.mono' ?_ ?_
      · exact (((kpMoll n).continuous.aestronglyMeasurable).mul
          ((Lp.aestronglyMeasurable u).comp_quasiMeasurePreserving hqmp)).mul
          (Continuous.aestronglyMeasurable (by fun_prop))
      · filter_upwards [hae_u] with z hz
        rw [norm_mul, norm_mul, Complex.norm_conj, hz]
        calc ‖kpMoll n z‖ * ‖𝓕⁻ (fu : CoordinateSpace n → ℂ) (q.2 + c • z)‖ *
              ‖w (q.1 + c • z)‖
            ≤ ‖kpMoll n z‖ * (∫ η, ‖fu η‖) * Mw := by
              gcongr
              · exact hfu_bdd _
              · exact hMw _
          _ = ‖kpMoll n z‖ * ((∫ η, ‖fu η‖) * Mw) := by ring
    exact (kpKernel p j q.1 q.2).integral_comp_comm hint_u
  rw [hinner_eq]
  suffices hzero : ∫ z, kpMoll n z * u (q.2 + c • z) *
      starRingEnd ℂ (w (q.1 + c • z)) = 0 by
    rw [hzero, map_zero]
  -- Substitute `u = 𝓕⁻(fu)` a.e. and swap `∫ z` with `∫ η`.
  have hsub_u : (∫ z, kpMoll n z * u (q.2 + c • z) * starRingEnd ℂ (w (q.1 + c • z))) =
      ∫ z, kpMoll n z * 𝓕⁻ (fu : CoordinateSpace n → ℂ) (q.2 + c • z) *
        starRingEnd ℂ (w (q.1 + c • z)) :=
    integral_congr_ae (hae_u.mono fun z hz ↦ by dsimp only at hz ⊢; rw [hz])
  rw [hsub_u]
  have hswap1 : Integrable (fun p : CoordinateSpace n × CoordinateSpace n ↦
      kpMoll n p.1 * (𝐞 ⟪p.2, q.2 + c • p.1⟫ • fu p.2) *
        starRingEnd ℂ (w (q.1 + c • p.1))) (volume.prod volume) := by
    have hdom : Integrable (fun p : CoordinateSpace n × CoordinateSpace n ↦
        (‖kpMoll n p.1‖ * Mw) * ‖fu p.2‖) (volume.prod volume) :=
      ((kpMoll n).integrable.norm.mul_const _).mul_prod hu1.norm
    refine hdom.mono' ?_ (.of_forall fun p ↦ ?_)
    · have hc : Continuous fun p : CoordinateSpace n × CoordinateSpace n ↦
          kpMoll n p.1 * (𝐞 ⟪p.2, q.2 + c • p.1⟫ : ℂ) *
            starRingEnd ℂ (w (q.1 + c • p.1)) := by fun_prop
      have hrew : (fun p : CoordinateSpace n × CoordinateSpace n ↦
          kpMoll n p.1 * (𝐞 ⟪p.2, q.2 + c • p.1⟫ • fu p.2) *
            starRingEnd ℂ (w (q.1 + c • p.1))) =
          fun p ↦ (kpMoll n p.1 * (𝐞 ⟪p.2, q.2 + c • p.1⟫ : ℂ) *
            starRingEnd ℂ (w (q.1 + c • p.1))) * fu p.2 := by
        ext p; simp only [Circle.smul_def, smul_eq_mul]; ring
      rw [hrew]
      exact hc.aestronglyMeasurable.mul hu1.aestronglyMeasurable.comp_snd
    · rw [norm_mul, norm_mul, Circle.norm_smul, Complex.norm_conj]
      calc ‖kpMoll n p.1‖ * ‖fu p.2‖ * ‖w (q.1 + c • p.1)‖
          ≤ ‖kpMoll n p.1‖ * ‖fu p.2‖ * Mw := by
            gcongr; exact hMw _
        _ = ‖kpMoll n p.1‖ * Mw * ‖fu p.2‖ := by ring
  have h1 : (∫ z, kpMoll n z * 𝓕⁻ (fu : CoordinateSpace n → ℂ) (q.2 + c • z) *
        starRingEnd ℂ (w (q.1 + c • z))) =
      ∫ z, ∫ η, kpMoll n z * (𝐞 ⟪η, q.2 + c • z⟫ • fu η) *
        starRingEnd ℂ (w (q.1 + c • z)) := by
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only
    rw [Real.fourierInv_eq, ← integral_const_mul, ← integral_mul_const]
  rw [h1, integral_integral_swap hswap1]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hu] with η hη
  simp only [Pi.zero_apply]
  by_cases hηB : η ∈ B
  · -- Expand `kpMoll n z = ∫ θ, 𝐞 ⟪θ, z⟫ • dyadicSymbol (unitDyadicBump n) 0 θ` and swap `z` & `θ`.
    have hfactor : (∫ z, kpMoll n z * (𝐞 ⟪η, q.2 + c • z⟫ • fu η) *
          starRingEnd ℂ (w (q.1 + c • z))) =
        (𝐞 ⟪η, q.2⟫ • fu η) *
          ∫ z, kpMoll n z * (𝐞 ⟪η, c • z⟫ : ℂ) *
            starRingEnd ℂ (w (q.1 + c • z)) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, inner_add_right, mul_add,
        Complex.ofReal_add, add_mul, Complex.exp_add]
      ring
    rw [hfactor]
    suffices hJ : ∫ z, kpMoll n z * (𝐞 ⟪η, c • z⟫ : ℂ) *
        starRingEnd ℂ (w (q.1 + c • z)) = 0 by
      rw [hJ, mul_zero]
    have hswap2 : Integrable (fun p : CoordinateSpace n × CoordinateSpace n ↦
        (𝐞 ⟪p.2, p.1⟫ • dyadicSymbol (unitDyadicBump n) 0 p.2) * (𝐞 ⟪η, c • p.1⟫ : ℂ) *
          starRingEnd ℂ (w (q.1 + c • p.1))) (volume.prod volume) := by
      have hw_int : Integrable (fun z : CoordinateSpace n ↦
          ‖w (q.1 + c • z)‖) volume :=
        (w.integrable.norm.comp_add_left q.1).comp_smul (by positivity : c ≠ 0)
      refine (hw_int.mul_prod (dyadicSymbol (unitDyadicBump n) 0).integrable.norm).mono'
        (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun p ↦ ?_)
      rw [norm_mul, norm_mul, Circle.norm_smul, Circle.norm_coe, Complex.norm_conj, mul_one,
        mul_comm]
    have h2 : (∫ z, kpMoll n z * (𝐞 ⟪η, c • z⟫ : ℂ) *
          starRingEnd ℂ (w (q.1 + c • z))) =
        ∫ z, ∫ θ, (𝐞 ⟪θ, z⟫ • dyadicSymbol (unitDyadicBump n) 0 θ) * (𝐞 ⟪η, c • z⟫ : ℂ) *
          starRingEnd ℂ (w (q.1 + c • z)) := by
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      dsimp only
      rw [kpMoll_def, congrFun (SchwartzMap.fourierInv_coe (dyadicSymbol (unitDyadicBump n) 0)) z,
        Real.fourierInv_eq, ← integral_mul_const, ← integral_mul_const]
    rw [h2, integral_integral_swap hswap2]
    refine integral_eq_zero_of_ae (.of_forall fun θ ↦ ?_)
    dsimp only
    simp only [Pi.zero_apply]
    by_cases hθ : dyadicSymbol (unitDyadicBump n) 0 θ = 0
    · simp [hθ]
    · have hθ_ball :
          (2 : ℝ) ^ r • θ ∈ closedBall (0 : CoordinateSpace n) ((2 : ℝ) ^ r) := by
        have hlt : ‖θ‖ < 1 := by
          by_contra hge
          push Not at hge
          apply hθ
          have hrOut : (unitDyadicBump n).rOut = 1 := rfl
          rw [dyadicSymbol_apply, ContDiffBump.inhomogeneousLittlewoodPaley_zero,
            (unitDyadicBump n).zero_of_le_dist (by rw [dist_zero_right, hrOut]; exact hge),
            Complex.ofReal_zero]
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
        nlinarith [show (0 : ℝ) < (2 : ℝ) ^ r by positivity]
      have hmem_sum :
          η + (2 : ℝ) ^ r • θ ∈ B + closedBall (0 : CoordinateSpace n) ((2 : ℝ) ^ r) :=
        Set.add_mem_add hηB hθ_ball
      -- Substitute `u = q.1 + c • z` to recover `conj(𝓕 w (η + 2^r θ)) = 0`.
      have hpull : (∫ z, (𝐞 ⟪θ, z⟫ • dyadicSymbol (unitDyadicBump n) 0 θ) *
            (𝐞 ⟪η, c • z⟫ : ℂ) * starRingEnd ℂ (w (q.1 + c • z))) =
          dyadicSymbol (unitDyadicBump n) 0 θ * ∫ z, (𝐞 ⟪η + (2 : ℝ) ^ r • θ, c • z⟫ : ℂ) *
            starRingEnd ℂ (w (q.1 + c • z)) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun z ↦ ?_)
        dsimp only
        have hinner : ⟪η + (2 : ℝ) ^ r • θ, c • z⟫ =
            ⟪η, c • z⟫ + ⟪θ, z⟫ := by
          rw [inner_add_left, inner_smul_left, inner_smul_right, inner_smul_right]
          simp only [RCLike.conj_to_real, c]
          have hne : (2 : ℝ) ^ r ≠ 0 := by positivity
          field_simp
        rw [hinner]
        simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, mul_add,
          Complex.ofReal_add, add_mul, Complex.exp_add]
        ring
      rw [hpull]
      suffices hfw0 : ∫ z, (𝐞 ⟪η + (2 : ℝ) ^ r • θ, c • z⟫ : ℂ) *
          starRingEnd ℂ (w (q.1 + c • z)) = 0 by
        rw [hfw0, mul_zero]
      have hsmul := Measure.integral_comp_smul volume
        (fun y : CoordinateSpace n ↦
          (𝐞 ⟪η + (2 : ℝ) ^ r • θ, y⟫ : ℂ) * starRingEnd ℂ (w (q.1 + y))) c
      rw [hsmul]
      suffices hshift : ∫ y : CoordinateSpace n,
          (𝐞 ⟪η + (2 : ℝ) ^ r • θ, y⟫ : ℂ) * starRingEnd ℂ (w (q.1 + y)) = 0 by
        rw [hshift, smul_zero]
      have hadd := MeasureTheory.integral_add_left_eq_self
        (μ := (volume : Measure (CoordinateSpace n)))
        (fun y : CoordinateSpace n ↦
          (𝐞 ⟪η + (2 : ℝ) ^ r • θ, y - q.1⟫ : ℂ) * starRingEnd ℂ (w y)) q.1
      have hrew_y : (fun y : CoordinateSpace n ↦
          (𝐞 ⟪η + (2 : ℝ) ^ r • θ, y⟫ : ℂ) * starRingEnd ℂ (w (q.1 + y))) =
          fun y ↦ (𝐞 ⟪η + (2 : ℝ) ^ r • θ, (q.1 + y) - q.1⟫ : ℂ) *
            starRingEnd ℂ (w (q.1 + y)) := by
        ext y; simp
      rw [hrew_y, hadd]
      have hphase : (∫ y : CoordinateSpace n,
          (𝐞 ⟪η + (2 : ℝ) ^ r • θ, y - q.1⟫ : ℂ) * starRingEnd ℂ (w y)) =
          (𝐞 (-⟪η + (2 : ℝ) ^ r • θ, q.1⟫) : ℂ) *
            starRingEnd ℂ (𝓕 (w : CoordinateSpace n → ℂ) (η + (2 : ℝ) ^ r • θ)) := by
        rw [Real.fourier_eq, ← integral_conj, ← integral_const_mul]
        refine integral_congr_ae (.of_forall fun y ↦ ?_)
        dsimp only
        rw [inner_sub_right, real_inner_comm y (η + (2 : ℝ) ^ r • θ)]
        simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, map_mul,
          ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I]
        rw [← mul_assoc, ← Complex.exp_add]
        congr 2
        push_cast
        ring
      rw [hphase, ← congrFun (SchwartzMap.fourier_coe w) (η + (2 : ℝ) ^ r • θ),
        hw _ hmem_sum, map_zero, mul_zero]
  · simp [hη hηB]

/-! ### Dyadic-shell maximal majorant -/

/-- **Dyadic-shell maximal majorant**: integrating
`((1 + ‖x - y‖ / R) ^ (n + 1))⁻¹ * ‖u y‖ₑ` over `ℝⁿ` is bounded by
`2^(n+2) * R^n * vol(B(0, 1)) * M u x`. -/
theorem lintegral_inv_one_add_norm_div_pow_mul_le_maximalFunction {n : ℕ}
    {R : ℝ} (hR : 0 < R) (u : CoordinateSpace n → ℂ) (x : CoordinateSpace n) :
    ∫⁻ y : CoordinateSpace n,
        ENNReal.ofReal (((1 + ‖x - y‖ / R) ^ (n + 1))⁻¹) * ‖u y‖ₑ ∂volume ≤
      2 ^ (n + 2) * ENNReal.ofReal (R ^ n) * volume (ball (0 : CoordinateSpace n) 1) *
        maximalFunction volume u x := by
  let S : ℕ → Set (CoordinateSpace n) := fun m ↦
    match m with
    | 0 => ball x R
    | m + 1 => ball x ((2 : ℝ) ^ (m + 1) * R) \ ball x ((2 : ℝ) ^ m * R)
  have hcover : (Set.univ : Set (CoordinateSpace n)) ⊆ ⋃ m : ℕ, S m := fun y _ ↦ by
    by_cases h0 : dist y x < R
    · exact Set.mem_iUnion.2 ⟨0, h0⟩
    · have hex : ∃ k : ℕ, dist y x < (2 : ℝ) ^ k * R := by
        obtain ⟨k, hk⟩ := exists_nat_gt (dist y x / R)
        refine ⟨k, ?_⟩
        rw [div_lt_iff₀ hR] at hk
        exact hk.trans_le (mul_le_mul_of_nonneg_right
          (by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le) hR.le)
      let k := Nat.find hex
      have hk_lt : dist y x < (2 : ℝ) ^ k * R := Nat.find_spec hex
      have hk_ne : k ≠ 0 := by
        intro hk0
        rw [hk0, pow_zero, one_mul] at hk_lt
        exact h0 hk_lt
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne
      refine Set.mem_iUnion.2 ⟨m + 1, ?_, ?_⟩
      · simpa [S, mem_ball, hm] using hk_lt
      · intro hlt
        exact Nat.find_min hex (by omega : m < k) (by simpa [mem_ball] using hlt)
  have hsplit :
      ∫⁻ y, ENNReal.ofReal (((1 + ‖x - y‖ / R) ^ (n + 1))⁻¹) * ‖u y‖ₑ ∂volume ≤
      ∑' m : ℕ, ∫⁻ y in S m,
        ENNReal.ofReal (((1 + ‖x - y‖ / R) ^ (n + 1))⁻¹) * ‖u y‖ₑ ∂volume := by
    calc ∫⁻ y, ENNReal.ofReal (((1 + ‖x - y‖ / R) ^ (n + 1))⁻¹) * ‖u y‖ₑ ∂volume
        = ∫⁻ y in Set.univ,
            ENNReal.ofReal (((1 + ‖x - y‖ / R) ^ (n + 1))⁻¹) * ‖u y‖ₑ ∂volume :=
          (setLIntegral_univ _).symm
      _ ≤ ∫⁻ y in ⋃ m : ℕ, S m,
            ENNReal.ofReal (((1 + ‖x - y‖ / R) ^ (n + 1))⁻¹) * ‖u y‖ₑ ∂volume :=
          lintegral_mono_set hcover
      _ ≤ ∑' m : ℕ, ∫⁻ y in S m,
            ENNReal.ofReal (((1 + ‖x - y‖ / R) ^ (n + 1))⁻¹) * ‖u y‖ₑ ∂volume :=
          lintegral_iUnion_le _ _
  have hS0 : ∫⁻ y in S 0,
        ENNReal.ofReal (((1 + ‖x - y‖ / R) ^ (n + 1))⁻¹) * ‖u y‖ₑ ∂volume ≤
      ENNReal.ofReal (R ^ n) * volume (ball (0 : CoordinateSpace n) 1) *
        maximalFunction volume u x := by
    calc ∫⁻ y in ball x R,
          ENNReal.ofReal (((1 + ‖x - y‖ / R) ^ (n + 1))⁻¹) * ‖u y‖ₑ ∂volume
        ≤ ∫⁻ y in ball x R, ‖u y‖ₑ ∂volume := by
          refine setLIntegral_mono' measurableSet_ball fun y _ ↦ ?_
          have hle : ((1 + ‖x - y‖ / R) ^ (n + 1))⁻¹ ≤ 1 := by
            rw [inv_le_one₀ (by positivity)]
            exact one_le_pow₀ (by linarith [div_nonneg (norm_nonneg (x - y)) hR.le])
          calc ENNReal.ofReal (((1 + ‖x - y‖ / R) ^ (n + 1))⁻¹) * ‖u y‖ₑ
              ≤ 1 * ‖u y‖ₑ := by gcongr; exact ENNReal.ofReal_le_one.2 hle
            _ = ‖u y‖ₑ := one_mul _
      _ ≤ volume (ball x R) * maximalFunction volume u x :=
          setLIntegral_ball_le_measure_mul_maximalFunction hR
            (measure_ball_lt_top (μ := volume) (x := x) (r := R)).ne
      _ = ENNReal.ofReal (R ^ n) * volume (ball (0 : CoordinateSpace n) 1) *
            maximalFunction volume u x := by
          rw [Measure.addHaar_ball_of_pos volume x hR, finrank_euclideanSpace_fin]
  have hSm : ∀ m : ℕ, ∫⁻ y in S (m + 1),
        ENNReal.ofReal (((1 + ‖x - y‖ / R) ^ (n + 1))⁻¹) * ‖u y‖ₑ ∂volume ≤
      (2 : ℝ≥0∞) ^ n * (2⁻¹ : ℝ≥0∞) ^ m *
        (ENNReal.ofReal (R ^ n) * volume (ball (0 : CoordinateSpace n) 1) *
          maximalFunction volume u x) := fun m ↦ by
    have hdec : ∀ y ∈ S (m + 1),
        ENNReal.ofReal (((1 + ‖x - y‖ / R) ^ (n + 1))⁻¹) ≤
          ENNReal.ofReal ((((2 : ℝ) ^ m) ^ (n + 1))⁻¹) := fun y hy ↦ by
      refine ENNReal.ofReal_le_ofReal ?_
      have hge : (2 : ℝ) ^ m * R ≤ ‖x - y‖ := by
        have hnot := hy.2
        rw [mem_ball, dist_eq_norm, norm_sub_rev, not_lt] at hnot
        exact hnot
      have hdiv : (2 : ℝ) ^ m ≤ ‖x - y‖ / R := (le_div_iff₀ hR).2 hge
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) (n + 1))
    calc ∫⁻ y in S (m + 1),
          ENNReal.ofReal (((1 + ‖x - y‖ / R) ^ (n + 1))⁻¹) * ‖u y‖ₑ ∂volume
        ≤ ∫⁻ y in S (m + 1),
            ENNReal.ofReal ((((2 : ℝ) ^ m) ^ (n + 1))⁻¹) * ‖u y‖ₑ ∂volume :=
          setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball)
            fun y hy ↦ mul_le_mul_left (hdec y hy) _
      _ = ENNReal.ofReal ((((2 : ℝ) ^ m) ^ (n + 1))⁻¹) *
            ∫⁻ y in S (m + 1), ‖u y‖ₑ ∂volume :=
          lintegral_const_mul' _ _ (by simp)
      _ ≤ ENNReal.ofReal ((((2 : ℝ) ^ m) ^ (n + 1))⁻¹) *
            ∫⁻ y in ball x ((2 : ℝ) ^ (m + 1) * R), ‖u y‖ₑ ∂volume :=
          mul_le_mul_right (lintegral_mono_set Set.sdiff_subset) _
      _ ≤ ENNReal.ofReal ((((2 : ℝ) ^ m) ^ (n + 1))⁻¹) *
            (volume (ball x ((2 : ℝ) ^ (m + 1) * R)) * maximalFunction volume u x) :=
          mul_le_mul_right (setLIntegral_ball_le_measure_mul_maximalFunction (by positivity)
            (measure_ball_lt_top (μ := volume)).ne) _
      _ = (2 : ℝ≥0∞) ^ n * (2⁻¹ : ℝ≥0∞) ^ m *
            (ENNReal.ofReal (R ^ n) * volume (ball (0 : CoordinateSpace n) 1) *
              maximalFunction volume u x) := by
          rw [Measure.addHaar_ball_of_pos volume x (by positivity), finrank_euclideanSpace_fin,
            mul_pow, ENNReal.ofReal_mul (by positivity)]
          have hcoeff : ENNReal.ofReal ((((2 : ℝ) ^ m) ^ (n + 1))⁻¹) *
              ENNReal.ofReal (((2 : ℝ) ^ (m + 1)) ^ n) =
              (2 : ℝ≥0∞) ^ n * (2⁻¹ : ℝ≥0∞) ^ m := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            have hreal : ((((2 : ℝ) ^ m) ^ (n + 1))⁻¹) * ((2 : ℝ) ^ (m + 1)) ^ n =
                (2 : ℝ) ^ n * (2⁻¹ : ℝ) ^ m := by
              rw [pow_succ, pow_succ, mul_pow, inv_pow]
              have h1 : ((2 : ℝ) ^ m) ^ n ≠ 0 := by positivity
              have h2 : (2 : ℝ) ^ m ≠ 0 := by positivity
              field_simp
            rw [hreal, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
              ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_ofNat,
              ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
          calc ENNReal.ofReal ((((2 : ℝ) ^ m) ^ (n + 1))⁻¹) *
                (ENNReal.ofReal (((2 : ℝ) ^ (m + 1)) ^ n) * ENNReal.ofReal (R ^ n) *
                  volume (ball (0 : CoordinateSpace n) 1) * maximalFunction volume u x)
              = (ENNReal.ofReal ((((2 : ℝ) ^ m) ^ (n + 1))⁻¹) *
                  ENNReal.ofReal (((2 : ℝ) ^ (m + 1)) ^ n)) *
                (ENNReal.ofReal (R ^ n) * volume (ball (0 : CoordinateSpace n) 1) *
                  maximalFunction volume u x) := by ring
            _ = (2 : ℝ≥0∞) ^ n * (2⁻¹ : ℝ≥0∞) ^ m *
                (ENNReal.ofReal (R ^ n) * volume (ball (0 : CoordinateSpace n) 1) *
                  maximalFunction volume u x) := by rw [hcoeff]
  have hgeom : ∑' m : ℕ, (2⁻¹ : ℝ≥0∞) ^ m = 2 := by
    rw [ENNReal.tsum_geometric]
    have h1 : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ :=
      ENNReal.sub_eq_of_eq_add (by simp)
        (by rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)])
    rw [h1, inv_inv]
  set M_x := ENNReal.ofReal (R ^ n) * volume (ball (0 : CoordinateSpace n) 1) *
    maximalFunction volume u x
  calc ∫⁻ y, ENNReal.ofReal (((1 + ‖x - y‖ / R) ^ (n + 1))⁻¹) * ‖u y‖ₑ ∂volume
      ≤ ∑' m : ℕ, ∫⁻ y in S m,
          ENNReal.ofReal (((1 + ‖x - y‖ / R) ^ (n + 1))⁻¹) * ‖u y‖ₑ ∂volume := hsplit
    _ = (∫⁻ y in S 0,
          ENNReal.ofReal (((1 + ‖x - y‖ / R) ^ (n + 1))⁻¹) * ‖u y‖ₑ ∂volume) +
          ∑' m : ℕ, ∫⁻ y in S (m + 1),
            ENNReal.ofReal (((1 + ‖x - y‖ / R) ^ (n + 1))⁻¹) * ‖u y‖ₑ ∂volume :=
        tsum_eq_zero_add' CompleteLattice.summable
    _ ≤ M_x + ∑' m : ℕ, (2 : ℝ≥0∞) ^ n * (2⁻¹ : ℝ≥0∞) ^ m * M_x :=
        add_le_add hS0 (tsum_le_tsum hSm)
    _ = M_x + (2 : ℝ≥0∞) ^ n * (∑' m : ℕ, (2⁻¹ : ℝ≥0∞) ^ m) * M_x := by
        simp_rw [mul_assoc, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    _ = (1 + (2 : ℝ≥0∞) ^ (n + 1)) * M_x := by
        rw [hgeom, pow_succ]
        ring
    _ ≤ (2 : ℝ≥0∞) ^ (n + 2) * M_x := by
        gcongr
        have h1 : (1 : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ (n + 1) := one_le_pow₀ (by norm_num)
        calc (1 : ℝ≥0∞) + (2 : ℝ≥0∞) ^ (n + 1)
            ≤ (2 : ℝ≥0∞) ^ (n + 1) + (2 : ℝ≥0∞) ^ (n + 1) := add_le_add_left h1 _
          _ = (2 : ℝ≥0∞) ^ (n + 2) := by rw [← mul_two, ← pow_succ]
    _ = 2 ^ (n + 2) * ENNReal.ofReal (R ^ n) * volume (ball (0 : CoordinateSpace n) 1) *
          maximalFunction volume u x := by ring

/-- Pointwise a.e. maximal majorant for `(kpPiece p j).quantizeLp 2 u`. -/
theorem exists_ae_enorm_quantizeLp_kpPiece_le_maximalFunction {n : ℕ} {s : ℝ}
    {p : Symbol n ℂ ℂ s} (hp : p.IsUniform) :
    ∃ C : ℝ≥0, ∀ (j : ℕ) (u : Lp ℂ 2 (volume : Measure (CoordinateSpace n))),
      ∀ᵐ x, ‖(kpPiece p j).quantizeLp 2 (by linarith)
          (kpPiece_isUniform hp j) u x‖ₑ ≤
        (C : ℝ≥0∞) * ENNReal.ofReal (((2 : ℝ) ^ j) ^ s) *
          maximalFunction volume (u : CoordinateSpace n → ℂ) x := by
  have hm : -(n + 1 : ℝ) < -(n : ℝ) := by linarith
  obtain ⟨C₀, hC₀, hdec₀, _⟩ := exists_kpKernel_bounds hp
  set v : ℝ := volume.real (ball (0 : CoordinateSpace n) 1)
  have hv_eq : volume (ball (0 : CoordinateSpace n) 1) = ENNReal.ofReal v :=
    (ENNReal.ofReal_toReal (measure_ball_lt_top (μ := volume)).ne).symm
  refine ⟨Real.toNNReal (C₀ * (2 : ℝ) ^ (n + 2) * v), fun j u ↦ ?_⟩
  filter_upwards [Symbol.coeFn_quantizeLp (a := kpPiece p j) (hm := hm)
    (ha := kpPiece_isUniform hp j) u] with x hx
  rw [hx]
  simp_rw [← kpKernel_def]
  have h1 : ‖∫ y, kpKernel p j x y (u y)‖ₑ ≤
      ENNReal.ofReal (C₀ * ((2 : ℝ) ^ j) ^ (s + n)) *
        ∫⁻ y, ENNReal.ofReal (((1 + ‖x - y‖ / ((2 : ℝ) ^ j)⁻¹) ^ (n + 1))⁻¹) *
          ‖u y‖ₑ ∂volume := by
    calc ‖∫ y, kpKernel p j x y (u y)‖ₑ
        ≤ ∫⁻ y, ‖kpKernel p j x y (u y)‖ₑ ∂volume :=
          eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ y, ENNReal.ofReal (C₀ * ((2 : ℝ) ^ j) ^ (s + n)) *
            (ENNReal.ofReal (((1 + ‖x - y‖ / ((2 : ℝ) ^ j)⁻¹) ^ (n + 1))⁻¹) *
              ‖u y‖ₑ) ∂volume := by
          refine lintegral_mono fun y ↦ ?_
          refine ((kpKernel p j x y).le_opENorm (u y)).trans ?_
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          gcongr
          rw [← ofReal_norm]
          refine ENNReal.ofReal_le_ofReal ((hdec₀ j x y).trans_eq ?_)
          rw [div_inv_eq_mul, mul_comm ‖x - y‖]
      _ = ENNReal.ofReal (C₀ * ((2 : ℝ) ^ j) ^ (s + n)) *
            ∫⁻ y, ENNReal.ofReal (((1 + ‖x - y‖ / ((2 : ℝ) ^ j)⁻¹) ^ (n + 1))⁻¹) *
              ‖u y‖ₑ ∂volume := lintegral_const_mul' _ _ (by simp)
  refine h1.trans ?_
  have hmax := lintegral_inv_one_add_norm_div_pow_mul_le_maximalFunction
    (R := ((2 : ℝ) ^ j)⁻¹) (by positivity) (u : CoordinateSpace n → ℂ) x
  have h2 : ENNReal.ofReal (C₀ * ((2 : ℝ) ^ j) ^ (s + n)) *
        ∫⁻ y, ENNReal.ofReal (((1 + ‖x - y‖ / ((2 : ℝ) ^ j)⁻¹) ^ (n + 1))⁻¹) *
          ‖u y‖ₑ ∂volume ≤
      ENNReal.ofReal (C₀ * ((2 : ℝ) ^ j) ^ (s + n)) *
        (2 ^ (n + 2) * ENNReal.ofReal ((((2 : ℝ) ^ j)⁻¹) ^ n) *
          volume (ball (0 : CoordinateSpace n) 1) *
          maximalFunction volume (u : CoordinateSpace n → ℂ) x) := by gcongr
  refine h2.trans_eq ?_
  rw [hv_eq, ENNReal.ofNNReal_toNNReal]
  have h2pow : (2 : ℝ≥0∞) ^ (n + 2) = ENNReal.ofReal ((2 : ℝ) ^ (n + 2)) := by
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_ofNat]
  rw [h2pow]
  have hcoeff : ENNReal.ofReal (C₀ * ((2 : ℝ) ^ j) ^ (s + n)) *
      (ENNReal.ofReal ((2 : ℝ) ^ (n + 2)) * ENNReal.ofReal ((((2 : ℝ) ^ j)⁻¹) ^ n) *
        ENNReal.ofReal v) =
      ENNReal.ofReal (C₀ * (2 : ℝ) ^ (n + 2) * v) * ENNReal.ofReal (((2 : ℝ) ^ j) ^ s) := by
    have hv0 : 0 ≤ v := ENNReal.toReal_nonneg
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.rpow_add (by positivity), Real.rpow_natCast, inv_pow]
    have hne : ((2 : ℝ) ^ j) ^ n ≠ 0 := by positivity
    field_simp
  calc ENNReal.ofReal (C₀ * ((2 : ℝ) ^ j) ^ (s + n)) *
        (ENNReal.ofReal ((2 : ℝ) ^ (n + 2)) * ENNReal.ofReal ((((2 : ℝ) ^ j)⁻¹) ^ n) *
          ENNReal.ofReal v * maximalFunction volume (u : CoordinateSpace n → ℂ) x)
      = (ENNReal.ofReal (C₀ * ((2 : ℝ) ^ j) ^ (s + n)) *
          (ENNReal.ofReal ((2 : ℝ) ^ (n + 2)) * ENNReal.ofReal ((((2 : ℝ) ^ j)⁻¹) ^ n) *
            ENNReal.ofReal v)) * maximalFunction volume (u : CoordinateSpace n → ℂ) x := by ring
    _ = ENNReal.ofReal (C₀ * (2 : ℝ) ^ (n + 2) * v) * ENNReal.ofReal (((2 : ℝ) ^ j) ^ s) *
          maximalFunction volume (u : CoordinateSpace n → ℂ) x := by rw [hcoeff]

end TauCeti
