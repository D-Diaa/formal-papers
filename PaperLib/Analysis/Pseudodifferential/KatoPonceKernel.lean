/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PseudodifferentialHyperbolic.KatoPonceDyadic
public import PaperLib.Analysis.PseudodifferentialHyperbolic.SobolevOperators
public import TauCeti.Analysis.Pseudodifferential.Lp
public import TauCeti.Analysis.Pseudodifferential.Symbol.Dyadic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Enlarged Dyadic Symbol Pieces, Kernel Decay, and Spatial Mollification

This module develops enlarged dyadic frequency truncations for uniform Kohn–Nirenberg
pseudodifferential symbols `p ∈ S^s_{\mathrm{unif}}(ℝⁿ; 𝓛(V, W))`, establishes exact
frequency-band agreement with Sobolev extensions, proves uniform off-diagonal kernel decay of
arbitrary polynomial order together with a spatial translation fundamental-theorem-of-calculus
identity, and decomposes the resulting dyadic integral kernels at spatial scale `2^r` via
convolution with a Schwartz mollifier of unit integral.

All results in this module are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Analysis.Pseudodifferential.enlargedDyadicPiece`: enlarged dyadic frequency piece
  `p_{φ, L, j} ∈ S^{-(n + 1)}(ℝⁿ; 𝓛(V, W))` formed from a smooth bump `φ` and radius `L`.
* `PaperLib.Analysis.Pseudodifferential.lpSchwartzBump`: inhomogeneous Littlewood–Paley cutoff
  packaged as a complex Schwartz function.
* `PaperLib.Analysis.Pseudodifferential.enlargedDyadicCut`: enlarged Schwartz frequency cutoff
  `∑_{m ∈ [j + 1 - L, j + L)} ψ_{ψ, m}`.
* `PaperLib.Analysis.Pseudodifferential.enlargedDyadicKernel`: integral kernel of
  `enlargedDyadicPiece φ L p j`.
* `PaperLib.Analysis.Pseudodifferential.schwartzFirstMoment`: first moment
  `∫ ‖z‖ · ‖η z‖ dz` of a complex Schwartz function `η`.
* `PaperLib.Analysis.Pseudodifferential.mollifiedDyadicKernelLo` and
  `PaperLib.Analysis.Pseudodifferential.mollifiedDyadicKernelHi`: low- and high-spatial-frequency
  pieces of `enlargedDyadicKernel` at scale `2^r`.

## Main results

* `PaperLib.Analysis.Pseudodifferential.enlargedDyadicPiece_isUniform` and
  `PaperLib.Analysis.Pseudodifferential.exists_integral_norm_mixedDeriv_enlargedDyadicPiece_le`:
  uniformity and `L¹_ξ` derivative estimates for enlarged dyadic symbol pieces.
* `PaperLib.Analysis.Pseudodifferential.enlargedDyadicCut_eq_one`,
  `PaperLib.Analysis.Pseudodifferential.quantizeLp_enlargedDyadicPiece_eq_toLp`, and
  `PaperLib.Analysis.Pseudodifferential.enlargedLittlewoodPaley_eq_one_of_enlargedDyadicCut_ne_zero`
  establish cutoff plateau, overlap, and exact agreement between Sobolev extensions of `Op(p)` and
  `Op(p_{φ, L, j})` on band-limited `L²` functions.
* `PaperLib.Analysis.Pseudodifferential.exists_one_add_mul_norm_enlargedDyadicKernel_le`,
  `PaperLib.Analysis.Pseudodifferential.exists_enlargedDyadicKernel_bounds`, and
  `PaperLib.Analysis.Pseudodifferential.enlargedDyadicKernel_sub_translate`:
  uniform off-diagonal kernel decay of every polynomial order, first-moment decay, and spatial
  difference representation.
* `PaperLib.Analysis.Pseudodifferential.integral_fourierInv_schwartz_eq_one`,
  `PaperLib.Analysis.Pseudodifferential.continuous_mollifiedDyadicKernelLo`,
  `PaperLib.Analysis.Pseudodifferential.continuous_mollifiedDyadicKernelHi`, and
  `PaperLib.Analysis.Pseudodifferential.exists_mollifiedDyadicKernelLoHi_bounds`:
  continuity and uniform decay / first-moment estimates for spatially mollified dyadic kernels,
  gaining `2^{-r}` on the high-spatial-frequency remainder.

## References

* Tosio Kato and Gustavo Ponce, *Commutator estimates and the Euler and Navier–Stokes equations*,
  Communications on Pure and Applied Mathematics **41** (1988), no. 7, 891–907.
  `doi:10.1002/cpa.3160410704`
* J. J. Kohn and L. Nirenberg, *An algebra of pseudo-differential operators*,
  Communications on Pure and Applied Mathematics **18** (1965), no. 1–2, 269–305.
  `doi:10.1002/cpa.3160180121`
* Hajer Bahouri, Jean-Yves Chemin, and Raphaël Danchin, *Fourier Analysis and Nonlinear Partial
  Differential Equations*, Grundlehren der mathematischen Wissenschaften **343**, Springer, 2011.
  `doi:10.1007/978-3-642-16830-7`
* Elias M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Princeton Mathematical Series **43**, Princeton University Press, 1993.
  `doi:10.1515/9781400883929`
-/

noncomputable section

open MeasureTheory Filter Metric Set Real FourierTransform TemperedDistribution
open scoped ENNReal NNReal SchwartzMap BesselPotentialSpace RealInnerProductSpace ContDiff
  Pointwise

namespace PaperLib.Analysis.Pseudodifferential

open TauCeti

/-! ### Enlarged dyadic symbol pieces -/

/-- Enlarged dyadic piece of a symbol `p ∈ S^s(ℝⁿ; 𝓛(V, W))` obtained by multiplying with the
enlarged inhomogeneous Littlewood–Paley cutoff `Ψ_{φ, L, j} = ∑_{m ∈ [j + 1 - L, j + L)} ψ_{φ, m}`,
packaged as a smoothing symbol of order `-(n + 1)`. -/
@[expose] public def enlargedDyadicPiece {n : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    {s : ℝ} (φ : ContDiffBump (0 : CoordinateSpace n)) (L : ℕ)
    (p : Symbol n V W s) (j : ℕ) : Symbol n V W (-(n + 1 : ℝ)) :=
  Symbol.ofBoundedFrequencySupport
    (fun q : CoordinateSpace n × CoordinateSpace n ↦
      φ.enlargedLittlewoodPaley L j q.snd • p.coefficient q)
    (((φ.contDiff_enlargedLittlewoodPaley (n := (⊤ : ℕ∞)) L j).comp
      contDiff_snd).smul p.contDiff_coefficient)
    ((2 : ℝ) ^ (j + L) * φ.rOut)
    (fun _ ξ hξ ↦ by
      have h0 : φ.enlargedLittlewoodPaley L j ξ = 0 :=
        φ.enlargedLittlewoodPaley_eq_zero_of_le_norm (L := L) (j := j) hξ
      simp [h0])

/-- Pointwise coefficient formula for `enlargedDyadicPiece`. -/
@[simp] public theorem enlargedDyadicPiece_coefficient {n : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    {s : ℝ} (φ : ContDiffBump (0 : CoordinateSpace n)) (L : ℕ)
    (p : Symbol n V W s) (j : ℕ) (q : CoordinateSpace n × CoordinateSpace n) :
    (enlargedDyadicPiece φ L p j).coefficient q =
      φ.enlargedLittlewoodPaley L j q.snd • p.coefficient q := by
  rw [enlargedDyadicPiece, Symbol.coefficient_ofBoundedFrequencySupport]

/-- The coefficient of `enlargedDyadicPiece φ L p j` is the finite sum of the Littlewood–Paley
pieces over `m ∈ [j + 1 - L, j + L)`. -/
public theorem enlargedDyadicPiece_coefficient_eq_sum {n : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    {s : ℝ} (φ : ContDiffBump (0 : CoordinateSpace n)) (L : ℕ)
    (p : Symbol n V W s) (j : ℕ) :
    (enlargedDyadicPiece φ L p j).coefficient =
      ∑ m ∈ Finset.Ico (j + 1 - L) (j + L), (p.littlewoodPaleyPiece φ m).coefficient := by
  funext q
  rw [enlargedDyadicPiece_coefficient, Finset.sum_apply, ContDiffBump.enlargedLittlewoodPaley_apply,
    Finset.sum_smul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Symbol.coefficient_littlewoodPaleyPiece]

/-- Spatial derivatives commute with forming `enlargedDyadicPiece`. -/
public theorem enlargedDyadicPiece_spatialDeriv {n : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    {s : ℝ} (φ : ContDiffBump (0 : CoordinateSpace n)) (L : ℕ)
    (p : Symbol n V W s) (j : ℕ) (l : Fin n) :
    (enlargedDyadicPiece φ L p j).spatialDeriv l =
      enlargedDyadicPiece φ L (p.spatialDeriv l) j := by
  ext1
  funext ⟨x, ξ⟩
  rw [Symbol.coefficient_spatialDeriv, enlargedDyadicPiece_coefficient,
    Symbol.coefficient_spatialDeriv]
  have hfn : (fun y ↦ (enlargedDyadicPiece φ L p j).coefficient (y, ξ)) =
      φ.enlargedLittlewoodPaley L j ξ • fun y ↦ p.coefficient (y, ξ) := by
    funext y
    exact enlargedDyadicPiece_coefficient φ L p j (y, ξ)
  rw [hfn]
  exact congrFun (coordinateDeriv_const_smul [l] (fun y ↦ p.coefficient (y, ξ))
    (φ.enlargedLittlewoodPaley L j ξ)) x

/-- `enlargedDyadicPiece φ L p j` is uniform whenever `p` is uniform. -/
public theorem enlargedDyadicPiece_isUniform {n : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    {s : ℝ} (φ : ContDiffBump (0 : CoordinateSpace n)) (L : ℕ)
    {p : Symbol n V W s} (hp : p.IsUniform) (j : ℕ) :
    (enlargedDyadicPiece φ L p j).IsUniform := by
  rw [Symbol.isUniform_iff]
  intro α β
  have hrOut : 0 < φ.rOut := φ.rIn_pos.trans φ.rIn_lt_rOut
  set R : ℝ := (2 : ℝ) ^ (j + L) * φ.rOut
  obtain ⟨C, hC0, hC⟩ :=
    hp.exists_norm_mixedDeriv_littlewoodPaleyPiece_le_two_pow φ α β
  set wMin : ℝ := (1 + R ^ 2) ^ ((-(n + 1 : ℝ) - β.length) / 2)
  have hwMin_pos : 0 < wMin := by positivity
  set B : ℝ := ∑ m ∈ Finset.Ico (j + 1 - L) (j + L), C * ((2 : ℝ) ^ m) ^ (s - β.length)
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun m _ ↦ by positivity
  refine ⟨B / wMin, div_nonneg hB0 hwMin_pos.le, fun x ξ ↦ ?_⟩
  rw [enlargedDyadicPiece_coefficient_eq_sum,
    mixedDeriv_sum (fun m _ ↦ (p.littlewoodPaleyPiece φ m).contDiff_coefficient)]
  rcases le_or_gt ‖ξ‖ R with hξ | hξ
  · have hsum_le : ‖∑ m ∈ Finset.Ico (j + 1 - L) (j + L),
        mixedDeriv α β (p.littlewoodPaleyPiece φ m).coefficient x ξ‖ ≤ B :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ hC m x ξ)
    have hw_le : wMin ≤ (1 + ‖ξ‖ ^ 2) ^ ((-(n + 1 : ℝ) - β.length) / 2) := by
      have hexp : (-(n + 1 : ℝ) - β.length) / 2 ≤ 0 := by
        have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        have hb : (0 : ℝ) ≤ β.length := Nat.cast_nonneg _
        linarith
      have hbase : 1 + ‖ξ‖ ^ 2 ≤ 1 + R ^ 2 := by
        have hR0 : 0 ≤ R := by positivity
        nlinarith [norm_nonneg ξ]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hbase hexp
    calc ‖∑ m ∈ Finset.Ico (j + 1 - L) (j + L),
          mixedDeriv α β (p.littlewoodPaleyPiece φ m).coefficient x ξ‖
        ≤ B := hsum_le
      _ = B / wMin * wMin := by field_simp
      _ ≤ B / wMin * (1 + ‖ξ‖ ^ 2) ^ ((-(n + 1 : ℝ) - β.length) / 2) :=
          mul_le_mul_of_nonneg_left hw_le (div_nonneg hB0 hwMin_pos.le)
  · have hzero : ∑ m ∈ Finset.Ico (j + 1 - L) (j + L),
        mixedDeriv α β (p.littlewoodPaleyPiece φ m).coefficient x ξ = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      refine p.mixedDeriv_littlewoodPaleyPiece_eq_zero_of_notMem_tsupport φ α β x ?_
      intro hmem
      have hsub := φ.tsupport_inhomogeneousLittlewoodPaley_subset_closedBall m hmem
      rw [mem_closedBall_zero_iff] at hsub
      have hmle : (2 : ℝ) ^ m * φ.rOut ≤ R := by
        have hlt : m ≤ j + L := (Finset.mem_Ico.mp hm).right.le
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hlt) hrOut.le
      linarith
    rw [hzero, norm_zero]
    positivity

/-- Power comparison for nearby dyadic scales: if `m ∈ [j + 1 - L, j + L)`, then
`(2^m)^r ≤ 2^(L * |r|) * (2^j)^r`. -/
private theorem two_pow_rpow_le_of_mem_Ico {L j m : ℕ}
    (hm : m ∈ Finset.Ico (j + 1 - L) (j + L)) (r : ℝ) :
    ((2 : ℝ) ^ m) ^ r ≤ ((2 : ℝ) ^ (L : ℝ)) ^ |r| * ((2 : ℝ) ^ j) ^ r := by
  have hm1 : j + 1 - L ≤ m := (Finset.mem_Ico.mp hm).left
  have hm2 : m < j + L := (Finset.mem_Ico.mp hm).right
  have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have h2j : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  rcases le_or_gt 0 r with hr | hr
  · rw [abs_of_nonneg hr]
    have hpow : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ L * (2 : ℝ) ^ j := by
      rw [← pow_add]
      exact pow_le_pow_right₀ one_le_two (by omega)
    calc ((2 : ℝ) ^ m) ^ r
        ≤ ((2 : ℝ) ^ L * (2 : ℝ) ^ j) ^ r := Real.rpow_le_rpow h2m.le hpow hr
      _ = ((2 : ℝ) ^ (L : ℝ)) ^ r * ((2 : ℝ) ^ j) ^ r := by
          rw [Real.mul_rpow (by positivity) h2j.le, Real.rpow_natCast]
  · rw [abs_of_neg hr]
    have hpow : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ L * (2 : ℝ) ^ m := by
      rw [← pow_add]
      exact pow_le_pow_right₀ one_le_two (by omega)
    have hinv : ((2 : ℝ) ^ m) ^ r = (((2 : ℝ) ^ m) ^ (-r))⁻¹ := by
      rw [Real.rpow_neg h2m.le, inv_inv]
    have hinvj : ((2 : ℝ) ^ j) ^ r = (((2 : ℝ) ^ j) ^ (-r))⁻¹ := by
      rw [Real.rpow_neg h2j.le, inv_inv]
    have hpos : 0 < -r := neg_pos.mpr hr
    have hle : ((2 : ℝ) ^ j) ^ (-r) ≤
        ((2 : ℝ) ^ (L : ℝ)) ^ (-r) * ((2 : ℝ) ^ m) ^ (-r) := by
      calc ((2 : ℝ) ^ j) ^ (-r)
          ≤ ((2 : ℝ) ^ L * (2 : ℝ) ^ m) ^ (-r) :=
            Real.rpow_le_rpow h2j.le hpow hpos.le
        _ = ((2 : ℝ) ^ (L : ℝ)) ^ (-r) * ((2 : ℝ) ^ m) ^ (-r) := by
            rw [Real.mul_rpow (by positivity) h2m.le, Real.rpow_natCast]
    rw [hinv, hinvj, inv_le_iff_one_le_mul₀ (by positivity)]
    have hmul : ((2 : ℝ) ^ j) ^ (-r) * (((2 : ℝ) ^ j) ^ (-r))⁻¹ = 1 :=
      mul_inv_cancel₀ (by positivity)
    calc 1 = ((2 : ℝ) ^ j) ^ (-r) * (((2 : ℝ) ^ j) ^ (-r))⁻¹ := hmul.symm
      _ ≤ (((2 : ℝ) ^ (L : ℝ)) ^ (-r) * ((2 : ℝ) ^ m) ^ (-r)) *
            (((2 : ℝ) ^ j) ^ (-r))⁻¹ :=
          mul_le_mul_of_nonneg_right hle (by positivity)
      _ = ((2 : ℝ) ^ (L : ℝ)) ^ (-r) * (((2 : ℝ) ^ j) ^ (-r))⁻¹ *
            ((2 : ℝ) ^ m) ^ (-r) := by
          ring

/-- Uniform `L¹_ξ` derivative bounds for `enlargedDyadicPiece φ L p j`. -/
public theorem exists_integral_norm_mixedDeriv_enlargedDyadicPiece_le {n : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    {s : ℝ} (φ : ContDiffBump (0 : CoordinateSpace n)) (L : ℕ)
    {p : Symbol n V W s} (hp : p.IsUniform) (α β : List (Fin n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℕ) (x : CoordinateSpace n),
      ∫ ξ, ‖mixedDeriv α β (enlargedDyadicPiece φ L p j).coefficient x ξ‖ ≤
        C * ((2 : ℝ) ^ j) ^ (s - β.length + n) := by
  obtain ⟨C, hC0, hC⟩ :=
    hp.exists_integral_norm_mixedDeriv_littlewoodPaleyPiece_le φ α β
  set r : ℝ := s - β.length + n
  refine ⟨(2 * L : ℝ) * C * ((2 : ℝ) ^ (L : ℝ)) ^ |r|, by positivity, fun j x ↦ ?_⟩
  have hint_m : ∀ m : ℕ, Integrable (fun ξ ↦
      ‖mixedDeriv α β (p.littlewoodPaleyPiece φ m).coefficient x ξ‖) := by
    intro m
    have hcont : Continuous (fun ξ ↦
        ‖mixedDeriv α β (p.littlewoodPaleyPiece φ m).coefficient x ξ‖) :=
      (((p.littlewoodPaleyPiece φ m).contDiff_coefficient.mixedDeriv α
        β).continuous.comp (continuous_const.prodMk continuous_id)).norm
    refine hcont.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : CoordinateSpace n) ((2 : ℝ) ^ m * φ.rOut)) fun ξ hξ ↦ ?_
    by_contra hnot
    apply hξ
    rw [norm_eq_zero]
    exact p.mixedDeriv_littlewoodPaleyPiece_eq_zero_of_notMem_tsupport φ α β x
      fun hm ↦ hnot (φ.tsupport_inhomogeneousLittlewoodPaley_subset_closedBall m hm)
  have hsum_int : Integrable (fun ξ ↦ ∑ m ∈ Finset.Ico (j + 1 - L) (j + L),
      ‖mixedDeriv α β (p.littlewoodPaleyPiece φ m).coefficient x ξ‖) :=
    integrable_finsetSum _ fun m _ ↦ hint_m m
  have hle_pt : ∀ ξ, ‖mixedDeriv α β (enlargedDyadicPiece φ L p j).coefficient x ξ‖ ≤
      ∑ m ∈ Finset.Ico (j + 1 - L) (j + L),
        ‖mixedDeriv α β (p.littlewoodPaleyPiece φ m).coefficient x ξ‖ :=
    fun ξ ↦ by
    rw [enlargedDyadicPiece_coefficient_eq_sum,
      mixedDeriv_sum (fun m _ ↦ (p.littlewoodPaleyPiece φ m).contDiff_coefficient)]
    exact norm_sum_le _ _
  calc ∫ ξ, ‖mixedDeriv α β (enlargedDyadicPiece φ L p j).coefficient x ξ‖
      ≤ ∫ ξ, ∑ m ∈ Finset.Ico (j + 1 - L) (j + L),
          ‖mixedDeriv α β (p.littlewoodPaleyPiece φ m).coefficient x ξ‖ :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hsum_int
          (ae_of_all _ hle_pt)
    _ = ∑ m ∈ Finset.Ico (j + 1 - L) (j + L),
          ∫ ξ, ‖mixedDeriv α β (p.littlewoodPaleyPiece φ m).coefficient x ξ‖ :=
        integral_finsetSum _ fun m _ ↦ hint_m m
    _ ≤ ∑ m ∈ Finset.Ico (j + 1 - L) (j + L),
          C * (((2 : ℝ) ^ (L : ℝ)) ^ |r| * ((2 : ℝ) ^ j) ^ r) := by
        refine Finset.sum_le_sum fun m hm ↦ (hC m x).trans ?_
        exact mul_le_mul_of_nonneg_left (two_pow_rpow_le_of_mem_Ico hm r) hC0
    _ = ((Finset.Ico (j + 1 - L) (j + L)).card : ℝ) *
          (C * (((2 : ℝ) ^ (L : ℝ)) ^ |r| * ((2 : ℝ) ^ j) ^ r)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * L : ℝ) * (C * (((2 : ℝ) ^ (L : ℝ)) ^ |r| * ((2 : ℝ) ^ j) ^ r)) := by
        have hcard : ((Finset.Ico (j + 1 - L) (j + L)).card : ℝ) ≤ (2 * L : ℝ) := by
          rw [Nat.card_Ico]
          exact_mod_cast (by omega : j + L - (j + 1 - L) ≤ 2 * L)
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (2 * L : ℝ) * C * ((2 : ℝ) ^ (L : ℝ)) ^ |r| * ((2 : ℝ) ^ j) ^ (s - β.length + n) := by
        ring

/-! ### Frequency-band agreement with Sobolev extensions -/

/-- The `j`-th inhomogeneous Littlewood–Paley cutoff associated with a smooth bump `ψ` centered at
`0`, packaged as a complex Schwartz function. -/
@[expose] public def lpSchwartzBump {n : ℕ} (ψ : ContDiffBump (0 : CoordinateSpace n))
    (j : ℕ) : 𝓢(CoordinateSpace n, ℂ) :=
  ((ψ.hasCompactSupport_inhomogeneousLittlewoodPaley j).comp_left
    Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (ψ.contDiff_inhomogeneousLittlewoodPaley j))

/-- Pointwise evaluation of `lpSchwartzBump`. -/
@[simp] public theorem lpSchwartzBump_apply {n : ℕ} (ψ : ContDiffBump (0 : CoordinateSpace n))
    (j : ℕ) (ζ : CoordinateSpace n) :
    lpSchwartzBump ψ j ζ = (ψ.inhomogeneousLittlewoodPaley j ζ : ℂ) :=
  HasCompactSupport.toSchwartzMap_toFun _ _ ζ

/-- Enlarged Schwartz frequency cutoff `∑_{m ∈ [j + 1 - L, j + L)} ψ_{ψ, m}` associated with a
smooth bump `ψ` centered at `0`. -/
@[expose] public def enlargedDyadicCut {n : ℕ} (ψ : ContDiffBump (0 : CoordinateSpace n))
    (L j : ℕ) : 𝓢(CoordinateSpace n, ℂ) :=
  ∑ m ∈ Finset.Ico (j + 1 - L) (j + L), lpSchwartzBump ψ m

/-- Pointwise evaluation of `enlargedDyadicCut`. -/
public theorem enlargedDyadicCut_apply {n : ℕ} (ψ : ContDiffBump (0 : CoordinateSpace n))
    (L j : ℕ) (ζ : CoordinateSpace n) :
    enlargedDyadicCut ψ L j ζ = (ψ.enlargedLittlewoodPaley L j ζ : ℂ) := by
  rw [enlargedDyadicCut, sum_apply, ContDiffBump.enlargedLittlewoodPaley_apply]
  simp [lpSchwartzBump_apply]

/-- On the support of `enlargedDyadicCut ψ L' j`, the angular enlarged cutoff
`φ.enlargedLittlewoodPaley L j ((2 * π) • ζ)` equals `1` under the radius compatibility
conditions. -/
public theorem enlargedLittlewoodPaley_eq_one_of_enlargedDyadicCut_ne_zero {n : ℕ}
    (ψ φ : ContDiffBump (0 : CoordinateSpace n)) {L' L : ℕ}
    (hL' : 1 ≤ L') (hL : L' ≤ L)
    (hhi_rad : (2 * π) * (2 : ℝ) ^ (L' - 1) * ψ.rOut ≤ (2 : ℝ) ^ (L - 1) * φ.rIn)
    (hlo_rad : φ.rOut ≤ (2 * π) * (2 : ℝ) ^ (L - L') * ψ.rIn)
    (j : ℕ) {ζ : CoordinateSpace n} (hζ : enlargedDyadicCut ψ L' j ζ ≠ 0) :
    φ.enlargedLittlewoodPaley L j ((2 * π) • ζ) = 1 := by
  rw [enlargedDyadicCut, sum_apply] at hζ
  obtain ⟨m, hm, hmne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hζ
  have hm_real : ψ.inhomogeneousLittlewoodPaley m ζ ≠ 0 := by
    rw [lpSchwartzBump_apply] at hmne
    exact_mod_cast hmne
  have hm1 : j + 1 - L' ≤ m := (Finset.mem_Ico.mp hm).left
  have hm2 : m < j + L' := (Finset.mem_Ico.mp hm).right
  have hrOut_ψ : 0 < ψ.rOut := ψ.rIn_pos.trans ψ.rIn_lt_rOut
  have hnorm_lt : ‖ζ‖ < (2 : ℝ) ^ (j + L' - 1) * ψ.rOut := by
    have hlt : ‖ζ‖ < (2 : ℝ) ^ m * ψ.rOut :=
      lt_of_not_ge fun hge ↦
        hm_real (ψ.inhomogeneousLittlewoodPaley_eq_zero_of_le_norm hge)
    have hpow : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (j + L' - 1) :=
      pow_le_pow_right₀ one_le_two (by omega)
    exact lt_of_lt_of_le hlt (mul_le_mul_of_nonneg_right hpow hrOut_ψ.le)
  rw [ContDiffBump.enlargedLittlewoodPaley_apply,
    Finset.sum_Ico_eq_sub _ (by omega : j + 1 - L ≤ j + L)]
  have hhi : ∑ k ∈ Finset.range (j + L),
      φ.inhomogeneousLittlewoodPaley k ((2 * π) • ζ) = 1 := by
    rw [show j + L = (j + L - 1) + 1 by omega, φ.sum_inhomogeneousLittlewoodPaley_range]
    refine φ.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr ?_)
    rw [norm_smul, norm_smul, norm_inv, norm_pow, Real.norm_two,
      Real.norm_of_nonneg two_pi_pos.le, inv_mul_le_iff₀ (by positivity)]
    have hpowL' : (2 : ℝ) ^ (j + L' - 1) = (2 : ℝ) ^ j * (2 : ℝ) ^ (L' - 1) := by
      rw [← pow_add, show j + (L' - 1) = j + L' - 1 by omega]
    have hpowL : (2 : ℝ) ^ (j + L - 1) = (2 : ℝ) ^ j * (2 : ℝ) ^ (L - 1) := by
      rw [← pow_add, show j + (L - 1) = j + L - 1 by omega]
    calc 2 * π * ‖ζ‖
        ≤ 2 * π * ((2 : ℝ) ^ (j + L' - 1) * ψ.rOut) :=
          mul_le_mul_of_nonneg_left hnorm_lt.le two_pi_pos.le
      _ = (2 : ℝ) ^ j * (2 * π * (2 : ℝ) ^ (L' - 1) * ψ.rOut) := by rw [hpowL']; ring
      _ ≤ (2 : ℝ) ^ j * ((2 : ℝ) ^ (L - 1) * φ.rIn) :=
          mul_le_mul_of_nonneg_left hhi_rad (by positivity)
      _ = (2 : ℝ) ^ (j + L - 1) * φ.rIn := by rw [hpowL]; ring
  have hlo : ∑ k ∈ Finset.range (j + 1 - L),
      φ.inhomogeneousLittlewoodPaley k ((2 * π) • ζ) = 0 := by
    by_cases hj : j < L
    · have h0 : j + 1 - L = 0 := by omega
      simp [h0]
    · push Not at hj
      rw [show j + 1 - L = (j - L) + 1 by omega, φ.sum_inhomogeneousLittlewoodPaley_range]
      refine φ.zero_of_le_dist ?_
      rw [dist_zero_right, norm_smul, norm_smul, norm_inv, norm_pow, Real.norm_two,
        Real.norm_of_nonneg two_pi_pos.le, le_inv_mul_iff₀ (by positivity)]
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := Nat.exists_eq_add_one.mpr (by omega)
      have hgt : (2 : ℝ) ^ m' * ψ.rIn < ‖ζ‖ :=
        lt_of_not_ge fun hle ↦
          hm_real (ψ.inhomogeneousLittlewoodPaley_succ_eq_zero_of_norm_le hle)
      have hpow_m' : (2 : ℝ) ^ (j - L') ≤ (2 : ℝ) ^ m' :=
        pow_le_pow_right₀ one_le_two (by omega)
      have hpow_split : (2 : ℝ) ^ (j - L) * (2 : ℝ) ^ (L - L') = (2 : ℝ) ^ (j - L') := by
        rw [← pow_add, show j - L + (L - L') = j - L' by omega]
      have hle_ζ : (2 : ℝ) ^ (j - L') * ψ.rIn ≤ ‖ζ‖ :=
        (mul_le_mul_of_nonneg_right hpow_m' ψ.rIn_pos.le).trans hgt.le
      calc (2 : ℝ) ^ (j - L) * φ.rOut
          ≤ (2 : ℝ) ^ (j - L) * (2 * π * (2 : ℝ) ^ (L - L') * ψ.rIn) :=
            mul_le_mul_of_nonneg_left hlo_rad (by positivity)
        _ = 2 * π * ((2 : ℝ) ^ (j - L) * (2 : ℝ) ^ (L - L') * ψ.rIn) := by ring
        _ = 2 * π * ((2 : ℝ) ^ (j - L') * ψ.rIn) := by rw [hpow_split]
        _ ≤ 2 * π * ‖ζ‖ := mul_le_mul_of_nonneg_left hle_ζ two_pi_pos.le
  rw [hhi, hlo, sub_zero]

/-- `enlargedDyadicCut ψ L' j ζ = 1` on `{‖ζ‖ ≤ 2^{j + L' - 1} rIn(ψ)}`
(and `{2^{j - L'} rOut(ψ) ≤ ‖ζ‖}` when `L' ≤ j`). -/
public theorem enlargedDyadicCut_eq_one {n : ℕ}
    (ψ : ContDiffBump (0 : CoordinateSpace n)) {L' : ℕ} (hL' : 1 ≤ L')
    (j : ℕ) {ζ : CoordinateSpace n}
    (hhi : ‖ζ‖ ≤ (2 : ℝ) ^ (j + L' - 1) * ψ.rIn)
    (hlo : L' ≤ j → (2 : ℝ) ^ (j - L') * ψ.rOut ≤ ‖ζ‖) :
    enlargedDyadicCut ψ L' j ζ = 1 := by
  rw [enlargedDyadicCut_apply]
  suffices h : ψ.enlargedLittlewoodPaley L' j ζ = 1 by rw [h, Complex.ofReal_one]
  rw [ContDiffBump.enlargedLittlewoodPaley_apply,
    Finset.sum_Ico_eq_sub _ (by omega : j + 1 - L' ≤ j + L')]
  have h1 : ∑ k ∈ Finset.range (j + L'), ψ.inhomogeneousLittlewoodPaley k ζ = 1 := by
    rw [show j + L' = (j + L' - 1) + 1 by omega, ψ.sum_inhomogeneousLittlewoodPaley_range]
    refine ψ.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr ?_)
    rw [norm_smul, norm_inv, norm_pow, Real.norm_two, inv_mul_le_iff₀ (by positivity)]
    exact hhi
  have h2 : ∑ k ∈ Finset.range (j + 1 - L'), ψ.inhomogeneousLittlewoodPaley k ζ = 0 := by
    by_cases hj : L' ≤ j
    · rw [show j + 1 - L' = (j - L') + 1 by omega, ψ.sum_inhomogeneousLittlewoodPaley_range]
      refine ψ.zero_of_le_dist ?_
      rw [dist_zero_right, norm_smul, norm_inv, norm_pow, Real.norm_two,
        le_inv_mul_iff₀ (by positivity)]
      exact hlo hj
    · have h0 : j + 1 - L' = 0 := by omega
      simp [h0]
  rw [h1, h2, sub_zero]

section BandAgreement

open PaperLib.Analysis.PseudodifferentialHyperbolic

/-- On any `L²` function whose Fourier support lies in `{‖ζ‖ ≤ R}` with
`R ≤ 2^{j + L' - 1} rIn(ψ)` (and `{2^{j - L'} rOut(ψ) ≤ ‖ζ‖}` when `L' ≤ j`), a Sobolev
extension `P` of `Op(p)` agrees with `(enlargedDyadicPiece φ L p j).quantizeLp 2`. -/
public theorem quantizeLp_enlargedDyadicPiece_eq_toLp {n : ℕ} {s : ℝ} (hs : 0 ≤ s)
    {p : Symbol n ℂ ℂ s} (hp : p.IsUniform)
    {P : H^{s}(CoordinateSpace n, ℂ) →L[ℂ] H^{0}(CoordinateSpace n, ℂ)}
    (hP : IsSobolevExtension s 0 p P)
    (ψ φ : ContDiffBump (0 : CoordinateSpace n)) {L' L : ℕ}
    (hL' : 1 ≤ L') (hL : L' ≤ L)
    (hhi_rad : (2 * π) * (2 : ℝ) ^ (L' - 1) * ψ.rOut ≤ (2 : ℝ) ^ (L - 1) * φ.rIn)
    (hlo_rad : φ.rOut ≤ (2 * π) * (2 : ℝ) ^ (L - L') * ψ.rIn)
    (j : ℕ) (u : Lp ℂ 2 (volume : Measure (CoordinateSpace n)))
    {R : ℝ} (hR_le : R ≤ (2 : ℝ) ^ (j + L' - 1) * ψ.rIn)
    (hu_hi : ∀ᵐ ζ, R < ‖ζ‖ →
      (𝓕 u : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) ζ = 0)
    (hu_lo : L' ≤ j → ∀ᵐ ζ, ‖ζ‖ < (2 : ℝ) ^ (j - L') * ψ.rOut →
      (𝓕 u : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) ζ = 0) :
    (P (ofBandLimited u hu_hi s)).toLp =
      (enlargedDyadicPiece φ L p j).quantizeLp 2 (by linarith)
        (enlargedDyadicPiece_isUniform φ L hp j) u := by
  have hm : -(n + 1 : ℝ) < -(n : ℝ) := by linarith
  have hrOut_ψ : 0 < ψ.rOut := ψ.rIn_pos.trans ψ.rIn_lt_rOut
  set σ : 𝓢(CoordinateSpace n, ℂ) := enlargedDyadicCut ψ L' j
  set Rσ : ℝ := (2 : ℝ) ^ (j + L' - 1) * ψ.rOut
  have hR_le_Rσ : R ≤ Rσ :=
    hR_le.trans (mul_le_mul_of_nonneg_left ψ.rIn_lt_rOut.le (by positivity))
  have hσ_supp : ∀ ζ, Rσ < ‖ζ‖ → σ ζ = 0 := fun ζ hζ ↦ by
    rw [enlargedDyadicCut_apply]
    have h0 : ψ.enlargedLittlewoodPaley L' j ζ = 0 := by
      rw [ContDiffBump.enlargedLittlewoodPaley_apply]
      refine Finset.sum_eq_zero fun m hm' ↦
        ψ.inhomogeneousLittlewoodPaley_eq_zero_of_le_norm ?_
      have hpow : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (j + L' - 1) :=
        pow_le_pow_right₀ one_le_two (by have := (Finset.mem_Ico.mp hm').right; omega)
      exact (mul_le_mul_of_nonneg_right hpow hrOut_ψ.le).trans hζ.le
    rw [h0, Complex.ofReal_zero]
  -- Step 1: Agreement on Schwartz functions cut off by `σ`.
  have hfv_all : ∀ (w : 𝓢(CoordinateSpace n, ℂ)) (ζ : CoordinateSpace n),
      𝓕 (SchwartzMap.fourierMultiplierCLM ℂ (σ : _ → ℂ) w) ζ =
        σ ζ * 𝓕 w ζ := fun w ζ ↦ by
    have h := congrFun (congrArg (fun f : 𝓢(CoordinateSpace n, ℂ) ↦ (f : _ → ℂ))
      (show 𝓕 (SchwartzMap.fourierMultiplierCLM ℂ (σ : _ → ℂ) w) =
          SchwartzMap.smulLeftCLM ℂ (σ : _ → ℂ) (𝓕 w) by
        rw [SchwartzMap.fourierMultiplierCLM_apply, fourier_fourierInv_eq])) ζ
    simpa [SchwartzMap.smulLeftCLM_apply_apply σ.hasTemperateGrowth, smul_eq_mul] using h
  have hschwartz : ∀ w : 𝓢(CoordinateSpace n, ℂ),
      let v : 𝓢(CoordinateSpace n, ℂ) :=
        SchwartzMap.fourierMultiplierCLM ℂ (σ : _ → ℂ) w
      (P (SchwartzMap.toBesselPotentialSpaceCLM s 2 v)).toLp =
        (enlargedDyadicPiece φ L p j).quantizeLp 2 hm
          (enlargedDyadicPiece_isUniform φ L hp j) (v.toLp 2 volume) := by
    intro w
    dsimp only
    set v : 𝓢(CoordinateSpace n, ℂ) := SchwartzMap.fourierMultiplierCLM ℂ (σ : _ → ℂ) w
    have hq_eq : quantizeSchwartzValue (enlargedDyadicPiece φ L p j).coefficient v =
        quantizeSchwartzValue p.coefficient v := by
      funext x
      rw [quantizeSchwartzValue_def, quantizeSchwartzValue_def]
      refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
      by_cases h0 : σ ζ = 0
      · have hv0 : 𝓕 v ζ = 0 := by rw [hfv_all w ζ, h0, zero_mul]
        simp [hv0]
      · have h1 := enlargedLittlewoodPaley_eq_one_of_enlargedDyadicCut_ne_zero
          ψ φ hL' hL hhi_rad hlo_rad j h0
        simp [enlargedDyadicPiece_coefficient, h1]
    have htoD_eq : ((P (SchwartzMap.toBesselPotentialSpaceCLM s 2 v)).toLp :
        𝓢'(CoordinateSpace n, ℂ)) =
        ((p.quantizeUniformCLM hp v).toLp 2 volume : 𝓢'(CoordinateSpace n, ℂ)) := by
      have h1 : ((P (SchwartzMap.toBesselPotentialSpaceCLM s 2 v)).toLp :
          𝓢'(CoordinateSpace n, ℂ)) =
          (P (SchwartzMap.toBesselPotentialSpaceCLM s 2 v)).toDistr := by
        rw [← (P _).bessel_toDistr_eq_toLp, besselPotential_zero, ContinuousLinearMap.id_apply]
      rw [h1, (isSobolevExtension_iff_quantizeUniformCLM (ha := hp)).mp hP v,
        Lp.toTemperedDistribution_toLp_eq]
    have htoD_inj : ∀ {g₁ g₂ : Lp ℂ 2 (volume : Measure (CoordinateSpace n))},
        (g₁ : 𝓢'(CoordinateSpace n, ℂ)) = (g₂ : 𝓢'(CoordinateSpace n, ℂ)) →
          g₁ = g₂ :=
      fun {g₁ g₂} h ↦ by
        have htoD : ∀ z : Lp ℂ 2 (volume : Measure (CoordinateSpace n)),
            ((BesselPotentialSpace.toLpₗᵢ (CoordinateSpace n) ℂ 0 2).symm z).toDistr =
              (z : 𝓢'(CoordinateSpace n, ℂ)) := fun z ↦ by
          have hb := ((BesselPotentialSpace.toLpₗᵢ (CoordinateSpace n) ℂ 0 2).symm
            z).bessel_toDistr_eq_toLp
          rwa [besselPotential_zero, ContinuousLinearMap.id_apply,
            ← BesselPotentialSpace.toLpₗᵢ_apply, LinearIsometryEquiv.apply_symm_apply] at hb
        exact (BesselPotentialSpace.toLpₗᵢ (CoordinateSpace n) ℂ 0 2).symm.injective
          (BesselPotentialSpace.ext (by rw [htoD, htoD, h]))
    have hP_toLp : (P (SchwartzMap.toBesselPotentialSpaceCLM s 2 v)).toLp =
        (p.quantizeUniformCLM hp v).toLp 2 volume := htoD_inj htoD_eq
    rw [hP_toLp]
    refine Lp.ext ?_
    filter_upwards [(p.quantizeUniformCLM hp v).coeFn_toLp 2 volume,
      Symbol.coeFn_quantizeLp_toLp (p := 2) (a := enlargedDyadicPiece φ L p j) (hm := hm)
        (ha := enlargedDyadicPiece_isUniform φ L hp j) v] with x hx1 hx2
    rw [hx1, hx2, hq_eq, p.quantizeUniformCLM_apply]
  -- Step 2: Approximate `u` in `L²` by Schwartz functions `w_k`, apply `σ` to stay band-limited.
  have hMu : Lp.fourierMultiplierCLM ℂ (σ.toLp ∞ volume) u = u := by
    have hf_eq : 𝓕 (Lp.fourierMultiplierCLM ℂ (σ.toLp ∞ volume) u) = 𝓕 u := by
      rw [Lp.fourier_fourierMultiplierCLM]
      refine Lp.ext ?_
      by_cases hjL' : L' ≤ j
      · filter_upwards [Lp.coeFn_lpSMul (r := 2) (σ.toLp ∞ volume) (𝓕 u : Lp ℂ 2 volume),
          σ.coeFn_toLp ∞ volume, hu_hi, hu_lo hjL'] with ζ h1 h2 hhi hlo
        rw [h1, Pi.smul_apply', h2, smul_eq_mul]
        by_cases hle : ‖ζ‖ ≤ R
        · by_cases hge : (2 : ℝ) ^ (j - L') * ψ.rOut ≤ ‖ζ‖
          · rw [enlargedDyadicCut_eq_one ψ hL' j (hle.trans hR_le) (fun _ ↦ hge), one_mul]
          · rw [hlo (lt_of_not_ge hge), mul_zero]
        · rw [hhi (lt_of_not_ge hle), mul_zero]
      · filter_upwards [Lp.coeFn_lpSMul (r := 2) (σ.toLp ∞ volume) (𝓕 u : Lp ℂ 2 volume),
          σ.coeFn_toLp ∞ volume, hu_hi] with ζ h1 h2 hhi
        rw [h1, Pi.smul_apply', h2, smul_eq_mul]
        by_cases hle : ‖ζ‖ ≤ R
        · rw [enlargedDyadicCut_eq_one ψ hL' j (hle.trans hR_le) (fun h ↦ absurd h hjL'),
            one_mul]
        · rw [hhi (lt_of_not_ge hle), mul_zero]
    have hinv := congrArg 𝓕⁻ hf_eq
    rwa [fourierInv_fourier_eq, fourierInv_fourier_eq] at hinv
  have hdense : DenseRange (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure (CoordinateSpace n))) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  obtain ⟨uSeq, huSeq_mem, huSeq_tend⟩ := mem_closure_iff_seq_limit.mp (hdense u)
  choose w hw_eq using huSeq_mem
  have hw_tend : Tendsto (fun k ↦ (w k).toLp 2 volume) atTop (nhds u) := by
    convert huSeq_tend using 1
    funext k
    exact hw_eq k
  let v : ℕ → 𝓢(CoordinateSpace n, ℂ) := fun k ↦
    SchwartzMap.fourierMultiplierCLM ℂ (σ : _ → ℂ) (w k)
  have hv_toLp : ∀ k, (v k).toLp 2 volume =
      Lp.fourierMultiplierCLM ℂ (σ.toLp ∞ volume) ((w k).toLp 2 volume) := fun k ↦ by
    have hf_eq : 𝓕 ((v k).toLp 2 volume) =
        𝓕 (Lp.fourierMultiplierCLM ℂ (σ.toLp ∞ volume) ((w k).toLp 2 volume)) := by
      rw [SchwartzMap.toLp_fourier_eq, Lp.fourier_fourierMultiplierCLM]
      refine Lp.ext ?_
      filter_upwards [(𝓕 (v k)).coeFn_toLp 2 volume,
        Lp.coeFn_lpSMul (r := 2) (σ.toLp ∞ volume)
          (𝓕 ((w k).toLp 2 volume) : Lp ℂ 2 volume),
        σ.coeFn_toLp ∞ volume,
        (SchwartzMap.toLp_fourier_eq (w k) ▸ (𝓕 (w k)).coeFn_toLp 2 volume)]
        with ζ h1 h2 h3 h4
      rw [h1, h2, Pi.smul_apply', h3, smul_eq_mul, hfv_all (w k) ζ]
      congr 1
      simpa [SchwartzMap.toLp_fourier_eq] using h4.symm
    have hinv := congrArg 𝓕⁻ hf_eq
    rwa [fourierInv_fourier_eq, fourierInv_fourier_eq] at hinv
  have hv_tend_L2 : Tendsto (fun k ↦ (v k).toLp 2 volume) atTop (nhds u) := by
    simp_rw [hv_toLp]
    rw [← hMu]
    exact (Lp.fourierMultiplierCLM ℂ (σ.toLp ∞ volume)).continuous.tendsto u |>.comp hw_tend
  have hv_tend_Hs : Tendsto (fun k ↦ SchwartzMap.toBesselPotentialSpaceCLM s 2 (v k))
      atTop (nhds (ofBandLimited u hu_hi s)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set C_s : ℝ := (1 + Rσ ^ 2) ^ (s / 2)
    have hCs_pos : 0 < C_s := by positivity
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hv_tend_L2) (ε / C_s) (div_pos hε hCs_pos)
    refine ⟨K, fun k hk ↦ ?_⟩
    have hdiff_supp : ∀ᵐ ζ, Rσ < ‖ζ‖ →
        (𝓕 ((v k).toLp 2 volume - u) :
          Lp ℂ 2 (volume : Measure (CoordinateSpace n))) ζ = 0 := by
      have hvf : ∀ᵐ ζ, Rσ < ‖ζ‖ →
          (𝓕 ((v k).toLp 2 volume) :
            Lp ℂ 2 (volume : Measure (CoordinateSpace n))) ζ = 0 := by
        rw [SchwartzMap.toLp_fourier_eq]
        filter_upwards [(𝓕 (v k)).coeFn_toLp 2 volume] with ζ hζ hgt
        rw [hζ, hfv_all (w k) ζ, hσ_supp ζ hgt, zero_mul]
      have hsub : (𝓕 ((v k).toLp 2 volume - u) :
          Lp ℂ 2 (volume : Measure (CoordinateSpace n))) =
          𝓕 ((v k).toLp 2 volume) - 𝓕 u :=
        map_sub (fourierCLM ℂ (Lp ℂ 2 (volume : Measure (CoordinateSpace n))))
          ((v k).toLp 2 volume) u
      filter_upwards [Lp.coeFn_sub (𝓕 ((v k).toLp 2 volume) : Lp ℂ 2 volume)
          (𝓕 u : Lp ℂ 2 volume), hvf, hu_hi] with ζ hsub_pt h1 h2 hgt
      rw [hsub, hsub_pt, Pi.sub_apply, h1 hgt]
      rw [h2 (lt_of_le_of_lt hR_le_Rσ hgt), sub_zero]
    have hdiff_eq : SchwartzMap.toBesselPotentialSpaceCLM s 2 (v k) - ofBandLimited u hu_hi s =
        ofBandLimited ((v k).toLp 2 volume - u) hdiff_supp s := by
      refine BesselPotentialSpace.eq_of_inclusion_toLp_ae_eq hs ?_
      rw [map_sub, BesselPotentialSpace.toLp_sub,
        BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM,
        SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero,
        toLp_inclusion_ofBandLimited, toLp_inclusion_ofBandLimited]
    rw [dist_eq_norm, hdiff_eq]
    calc ‖ofBandLimited ((v k).toLp 2 volume - u) hdiff_supp s‖
        ≤ C_s * ‖(v k).toLp 2 volume - u‖ := norm_ofBandLimited_le _ hdiff_supp hs
      _ < C_s * (ε / C_s) := by
          gcongr
          simpa [dist_eq_norm] using hK k hk
      _ = ε := mul_div_cancel₀ ε hCs_pos.ne'
  have hLHS : Tendsto (fun k ↦ (P (SchwartzMap.toBesselPotentialSpaceCLM s 2 (v k))).toLp)
      atTop (nhds (P (ofBandLimited u hu_hi s)).toLp) := by
    have hcont : Continuous fun x : H^{s}(CoordinateSpace n, ℂ) ↦ (P x).toLp := by
      have : (fun x : H^{s}(CoordinateSpace n, ℂ) ↦ (P x).toLp) =
          fun x ↦ BesselPotentialSpace.toLpₗᵢ (CoordinateSpace n) ℂ 0 2 (P x) := by
        ext x; rw [BesselPotentialSpace.toLpₗᵢ_apply]
      rw [this]
      exact (BesselPotentialSpace.toLpₗᵢ (CoordinateSpace n) ℂ 0 2).continuous.comp
        P.continuous
    exact (hcont.tendsto _).comp hv_tend_Hs
  have hRHS : Tendsto (fun k ↦ (enlargedDyadicPiece φ L p j).quantizeLp 2 hm
      (enlargedDyadicPiece_isUniform φ L hp j) ((v k).toLp 2 volume)) atTop
      (nhds ((enlargedDyadicPiece φ L p j).quantizeLp 2 hm
        (enlargedDyadicPiece_isUniform φ L hp j) u)) :=
    (((enlargedDyadicPiece φ L p j).quantizeLp 2 hm
      (enlargedDyadicPiece_isUniform φ L hp j)).continuous.tendsto u).comp hv_tend_L2
  have hEq : (fun k ↦ (P (SchwartzMap.toBesselPotentialSpaceCLM s 2 (v k))).toLp) =
      fun k ↦ (enlargedDyadicPiece φ L p j).quantizeLp 2 hm
        (enlargedDyadicPiece_isUniform φ L hp j) ((v k).toLp 2 volume) :=
    funext fun k ↦ hschwartz (w k)
  rw [hEq] at hLHS
  exact tendsto_nhds_unique hLHS hRHS

end BandAgreement

/-! ### Uniform off-diagonal kernel decay and spatial differences -/

/-- The integral kernel of `enlargedDyadicPiece φ L p j`. -/
@[expose] public def enlargedDyadicKernel {n : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    {s : ℝ} (φ : ContDiffBump (0 : CoordinateSpace n)) (L : ℕ)
    (p : Symbol n V W s) (j : ℕ)
    (x y : CoordinateSpace n) : V →L[ℂ] W :=
  quantizationKernel (enlargedDyadicPiece φ L p j).coefficient x y

/-- Joint continuity of `enlargedDyadicKernel φ L p j` on `ℝⁿ × ℝⁿ`. -/
public theorem continuous_enlargedDyadicKernel {n : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    {s : ℝ} (φ : ContDiffBump (0 : CoordinateSpace n)) (L : ℕ)
    (p : Symbol n V W s) (j : ℕ) :
    Continuous (Function.uncurry (enlargedDyadicKernel φ L p j)) :=
  (enlargedDyadicPiece φ L p j).continuous_quantizationKernel (by linarith)

/-- Uniform off-diagonal decay of `enlargedDyadicKernel φ L p j` at arbitrary polynomial order
`N`. -/
public theorem exists_one_add_mul_norm_enlargedDyadicKernel_le {n : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    {s : ℝ} (φ : ContDiffBump (0 : CoordinateSpace n)) (L : ℕ)
    {p : Symbol n V W s} (hp : p.IsUniform) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℕ) (x y : CoordinateSpace n),
      (1 + (2 : ℝ) ^ j * ‖x - y‖) ^ N * ‖enlargedDyadicKernel φ L p j x y‖ ≤
        C * ((2 : ℝ) ^ j) ^ (s + n) := by
  obtain ⟨C₀, hC₀, h₀⟩ := exists_integral_norm_mixedDeriv_enlargedDyadicPiece_le φ L hp [] []
  choose CN hCN0 hCN using fun l : Fin n ↦
    exists_integral_norm_mixedDeriv_enlargedDyadicPiece_le φ L hp [] (List.replicate N l)
  set A₀ : ℝ := C₀ + ∑ l : Fin n, CN l
  have hA₀ : 0 ≤ A₀ := add_nonneg hC₀ (Finset.sum_nonneg fun l _ ↦ hCN0 l)
  refine ⟨2 ^ N * (1 + √n ^ N) * ((2 * π) ^ n)⁻¹ * A₀, by positivity, fun j x y ↦ ?_⟩
  have hm : -(n + 1 : ℝ) < -(n : ℝ) := by linarith
  have hR : 0 < ((2 : ℝ) ^ j)⁻¹ := by positivity
  have hb0 : ∫ ξ, ‖(enlargedDyadicPiece φ L p j).coefficient (x, ξ)‖ ≤
      A₀ * ((2 : ℝ) ^ j) ^ (s + n) := by
    have h := h₀ j x
    simp only [mixedDeriv_nil_nil, List.length_nil, Nat.cast_zero, sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (Finset.sum_nonneg fun l _ ↦ hCN0 l)) (by positivity))
  have hbN : ∀ l : Fin n,
      ∫ ξ, ‖mixedDeriv [] (List.replicate N l) (enlargedDyadicPiece φ L p j).coefficient x ξ‖ ≤
        A₀ * ((2 : ℝ) ^ j) ^ (s + n) * (((2 : ℝ) ^ j)⁻¹) ^ N := fun l ↦ by
    have h := hCN l j x
    rw [List.length_replicate] at h
    have hpow : ((2 : ℝ) ^ j) ^ (s - (N : ℝ) + n) =
        ((2 : ℝ) ^ j) ^ (s + n) * (((2 : ℝ) ^ j)⁻¹) ^ N := by
      rw [show s - (N : ℝ) + n = (s + n) + (-(N : ℝ)) by ring,
        Real.rpow_add (by positivity), Real.rpow_neg (by positivity), Real.rpow_natCast, inv_pow]
    rw [hpow] at h
    have hCN_le : CN l ≤ A₀ :=
      (Finset.single_le_sum (fun i _ ↦ hCN0 i) (Finset.mem_univ l)).trans
        (le_add_of_nonneg_left hC₀)
    calc ∫ ξ, ‖mixedDeriv [] (List.replicate N l)
            (enlargedDyadicPiece φ L p j).coefficient x ξ‖
        ≤ CN l * (((2 : ℝ) ^ j) ^ (s + n) * (((2 : ℝ) ^ j)⁻¹) ^ N) := h
      _ ≤ A₀ * (((2 : ℝ) ^ j) ^ (s + n) * (((2 : ℝ) ^ j)⁻¹) ^ N) :=
          mul_le_mul_of_nonneg_right hCN_le (by positivity)
      _ = A₀ * ((2 : ℝ) ^ j) ^ (s + n) * (((2 : ℝ) ^ j)⁻¹) ^ N := by ring
  have hdec := (enlargedDyadicPiece φ L p j).one_add_norm_div_pow_mul_norm_quantizationKernel_le
    hm hR N hb0 hbN y
  rw [div_inv_eq_mul, mul_comm ‖x - y‖] at hdec
  exact hdec.trans_eq (by ring)

/-- Combined uniform decay bounds for `enlargedDyadicKernel φ L p j`
(order `n + 1` and first-moment `‖x - y‖`). -/
public theorem exists_enlargedDyadicKernel_bounds {n : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    {s : ℝ} (φ : ContDiffBump (0 : CoordinateSpace n)) (L : ℕ)
    {p : Symbol n V W s} (hp : p.IsUniform) :
    ∃ C : ℝ, 0 < C ∧
      (∀ (j : ℕ) (x y : CoordinateSpace n),
        ‖enlargedDyadicKernel φ L p j x y‖ ≤
          C * ((2 : ℝ) ^ j) ^ (s + n) * ((1 + (2 : ℝ) ^ j * ‖x - y‖) ^ (n + 1))⁻¹) ∧
      (∀ (j : ℕ) (x y : CoordinateSpace n),
        ‖x - y‖ * ‖enlargedDyadicKernel φ L p j x y‖ ≤
          C * ((2 : ℝ) ^ j) ^ (s - 1 + n) *
            ((1 + (2 : ℝ) ^ j * ‖x - y‖) ^ (n + 1))⁻¹) := by
  obtain ⟨C₁, _, h₁⟩ := exists_one_add_mul_norm_enlargedDyadicKernel_le φ L hp (n + 1)
  obtain ⟨C₂, _, h₂⟩ := exists_one_add_mul_norm_enlargedDyadicKernel_le φ L hp (n + 2)
  refine ⟨max (max C₁ C₂) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun j x y ↦ ?_, fun j x y ↦ ?_⟩
  · have hpos : (0 : ℝ) < (1 + (2 : ℝ) ^ j * ‖x - y‖) ^ (n + 1) := by positivity
    rw [← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
    refine (h₁ j x y).trans ?_
    exact mul_le_mul_of_nonneg_right
      ((le_max_left C₁ C₂).trans (le_max_left _ _)) (by positivity)
  · have hpos1 : (0 : ℝ) < (1 + (2 : ℝ) ^ j * ‖x - y‖) ^ (n + 1) := by positivity
    have hpow : ((2 : ℝ) ^ j) ^ (s - 1 + n) =
        ((2 : ℝ) ^ j) ^ (s + n) * ((2 : ℝ) ^ j)⁻¹ := by
      rw [show s - 1 + n = (s + n) + (-1 : ℝ) by ring, Real.rpow_add (by positivity),
        Real.rpow_neg_one]
    have hstep : (2 : ℝ) ^ j * ‖x - y‖ * (1 + (2 : ℝ) ^ j * ‖x - y‖) ^ (n + 1) ≤
        (1 + (2 : ℝ) ^ j * ‖x - y‖) ^ (n + 2) := by
      have hpow2 : (1 + (2 : ℝ) ^ j * ‖x - y‖) ^ (n + 2) =
          (1 + (2 : ℝ) ^ j * ‖x - y‖) * (1 + (2 : ℝ) ^ j * ‖x - y‖) ^ (n + 1) := by
        rw [pow_succ']
      rw [hpow2]
      exact mul_le_mul_of_nonneg_right
        (by linarith : (2 : ℝ) ^ j * ‖x - y‖ ≤ 1 + (2 : ℝ) ^ j * ‖x - y‖) hpos1.le
    have hbound : (2 : ℝ) ^ j * ‖x - y‖ * (1 + (2 : ℝ) ^ j * ‖x - y‖) ^ (n + 1) *
        ‖enlargedDyadicKernel φ L p j x y‖ ≤ max (max C₁ C₂) 1 * ((2 : ℝ) ^ j) ^ (s + n) := by
      calc (2 : ℝ) ^ j * ‖x - y‖ * (1 + (2 : ℝ) ^ j * ‖x - y‖) ^ (n + 1) *
            ‖enlargedDyadicKernel φ L p j x y‖
          ≤ (1 + (2 : ℝ) ^ j * ‖x - y‖) ^ (n + 2) * ‖enlargedDyadicKernel φ L p j x y‖ :=
            mul_le_mul_of_nonneg_right hstep (norm_nonneg _)
        _ ≤ C₂ * ((2 : ℝ) ^ j) ^ (s + n) := h₂ j x y
        _ ≤ max (max C₁ C₂) 1 * ((2 : ℝ) ^ j) ^ (s + n) :=
            mul_le_mul_of_nonneg_right
              ((le_max_right C₁ C₂).trans (le_max_left _ _)) (by positivity)
    rw [hpow, ← div_eq_mul_inv, le_div_iff₀ hpos1]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr h2pos.le)
    calc ‖x - y‖ * ‖enlargedDyadicKernel φ L p j x y‖ * (1 + (2 : ℝ) ^ j * ‖x - y‖) ^ (n + 1)
        = ((2 : ℝ) ^ j)⁻¹ * ((2 : ℝ) ^ j * ‖x - y‖ *
            (1 + (2 : ℝ) ^ j * ‖x - y‖) ^ (n + 1) * ‖enlargedDyadicKernel φ L p j x y‖) := by
          field_simp
      _ ≤ ((2 : ℝ) ^ j)⁻¹ * (max (max C₁ C₂) 1 * ((2 : ℝ) ^ j) ^ (s + n)) := hmul
      _ = max (max C₁ C₂) 1 * (((2 : ℝ) ^ j) ^ (s + n) * ((2 : ℝ) ^ j)⁻¹) := by ring

/-- Fundamental theorem of calculus for spatial translation of `enlargedDyadicKernel φ L p j`:
`K(x, y) - K(x - h, y - h)` expressed as a sum of `∫_0^1` integrals of spatial-derivative
kernels. -/
public theorem enlargedDyadicKernel_sub_translate {n : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
    {s : ℝ} (φ : ContDiffBump (0 : CoordinateSpace n)) (L : ℕ)
    (p : Symbol n V W s) (j : ℕ) (x y h : CoordinateSpace n) :
    enlargedDyadicKernel φ L p j x y - enlargedDyadicKernel φ L p j (x - h) (y - h) =
      ∑ l : Fin n, h l • ∫ t in (0 : ℝ)..1,
        enlargedDyadicKernel φ L (p.spatialDeriv l) j
          (x + (t - 1) • h) (y + (t - 1) • h) := by
  have hm : -(n + 1 : ℝ) < -(n : ℝ) := by linarith
  have hdisp : ∀ t : ℝ, (x + (t - 1) • h) - (y + (t - 1) • h) = x - y := fun t ↦ by abel
  have hdisp0 : (x - h) - (y - h) = x - y := by abel
  -- Step 1: Expand the spatial difference of the symbol coefficient by 1D FTC for each `ζ`.
  have hcoeff_ftc : ∀ ζ : CoordinateSpace n,
      (enlargedDyadicPiece φ L p j).coefficient (x, (2 * π) • ζ) -
        (enlargedDyadicPiece φ L p j).coefficient (x - h, (2 * π) • ζ) =
      ∫ t in (0 : ℝ)..1, ∑ l : Fin n,
        h l • (enlargedDyadicPiece φ L (p.spatialDeriv l) j).coefficient
          (x + (t - 1) • h, (2 * π) • ζ) := fun ζ ↦ by
    set ξ := (2 * π) • ζ
    let g : ℝ → V →L[ℂ] W := fun t ↦ (enlargedDyadicPiece φ L p j).coefficient (x + (t - 1) • h, ξ)
    let g' : ℝ → V →L[ℂ] W := fun t ↦ ∑ l : Fin n,
      h l • (enlargedDyadicPiece φ L (p.spatialDeriv l) j).coefficient (x + (t - 1) • h, ξ)
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t _ ↦ by
      have hline : HasDerivAt (fun τ : ℝ ↦ x + (τ - 1) • h) h t := by
        have h1 : HasDerivAt (fun τ : ℝ ↦ τ - 1) 1 t := (hasDerivAt_id t).sub_const 1
        simpa [one_smul] using (h1.smul_const h).const_add x
      have hfdiff : HasFDerivAt
          (fun w : CoordinateSpace n ↦ (enlargedDyadicPiece φ L p j).coefficient (w, ξ))
          (fderiv ℝ (fun w ↦ (enlargedDyadicPiece φ L p j).coefficient (w, ξ))
            (x + (t - 1) • h))
          (x + (t - 1) • h) :=
        (((enlargedDyadicPiece φ L p j).contDiff_coefficient.comp
          (contDiff_id.prodMk contDiff_const)).differentiable (by simp) _).hasFDerivAt
      have hcomp : HasDerivAt g
          (fderiv ℝ (fun w ↦ (enlargedDyadicPiece φ L p j).coefficient (w, ξ))
            (x + (t - 1) • h) h) t := by
        simpa [g, Function.comp_def] using hfdiff.comp_hasDerivAt t hline
      convert hcomp using 1
      have hrepr : h = ∑ l : Fin n, h l • EuclideanSpace.single l (1 : ℝ) := by
        have := (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr h
        simpa [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using this.symm
      rw [show (fderiv ℝ (fun w ↦ (enlargedDyadicPiece φ L p j).coefficient (w, ξ))
          (x + (t - 1) • h)) h =
          (fderiv ℝ (fun w ↦ (enlargedDyadicPiece φ L p j).coefficient (w, ξ))
            (x + (t - 1) • h))
            (∑ l : Fin n, h l • EuclideanSpace.single l (1 : ℝ)) by rw [← hrepr]]
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [map_smul, Symbol.fderiv_coefficient_single, enlargedDyadicPiece_spatialDeriv]
    have hg'_cont : Continuous g' := by
      refine continuous_finsetSum Finset.univ fun l _ ↦ ?_
      refine ((enlargedDyadicPiece φ L (p.spatialDeriv l) j).contDiff_coefficient.continuous.comp
        ((continuous_const.add ((continuous_id.sub continuous_const).smul
          continuous_const)).prodMk continuous_const)).const_smul (h l)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hg'_cont.intervalIntegrable 0 1)
    have hg1 : g 1 = (enlargedDyadicPiece φ L p j).coefficient (x, ξ) := by simp [g]
    have hg0 : g 0 = (enlargedDyadicPiece φ L p j).coefficient (x - h, ξ) := by
      simp [g, sub_eq_add_neg]
    rw [hg1, hg0] at hftc
    exact hftc.symm
  -- Step 2: Rewrite LHS as a single frequency integral, insert FTC, and swap via Fubini.
  rw [enlargedDyadicKernel, enlargedDyadicKernel, quantizationKernel_def, quantizationKernel_def,
    ← integral_sub
      (integrable_quantizationKernel_integrand
        ((enlargedDyadicPiece φ L p j).integrable_coefficient hm x) y)
      (integrable_quantizationKernel_integrand
        ((enlargedDyadicPiece φ L p j).integrable_coefficient hm (x - h)) (y - h))]
  simp_rw [hdisp0]
  have h1 : (∫ ζ, (𝐞 ⟪ζ, x - y⟫ • (enlargedDyadicPiece φ L p j).coefficient (x, (2 * π) • ζ) -
      𝐞 ⟪ζ, x - y⟫ • (enlargedDyadicPiece φ L p j).coefficient (x - h, (2 * π) • ζ))) =
      ∫ ζ, ∫ t in Set.Ioc (0 : ℝ) 1,
        ∑ l : Fin n, h l • (𝐞 ⟪ζ, x - y⟫ •
          (enlargedDyadicPiece φ L (p.spatialDeriv l) j).coefficient
            (x + (t - 1) • h, (2 * π) • ζ)) := by
    refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
    dsimp only
    simp only [Circle.smul_def]
    rw [← smul_sub, hcoeff_ftc ζ, intervalIntegral.integral_of_le zero_le_one, ← integral_smul]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [smul_comm]
  rw [h1]
  -- Step 3: Joint integrability on `ℝⁿ × (0, 1]` via compact support in `ζ` and continuity.
  have hjoint : ∀ l : Fin n, Integrable
      (fun q : CoordinateSpace n × ℝ ↦
        𝐞 ⟪q.fst, x - y⟫ • (enlargedDyadicPiece φ L (p.spatialDeriv l) j).coefficient
          (x + (q.snd - 1) • h, (2 * π) • q.fst))
      (volume.prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) := fun l ↦ by
    set R := ((2 : ℝ) ^ (j + L) * φ.rOut) / (2 * π)
    have hcont : Continuous fun q : CoordinateSpace n × ℝ ↦
        𝐞 ⟪q.fst, x - y⟫ • (enlargedDyadicPiece φ L (p.spatialDeriv l) j).coefficient
          (x + (q.snd - 1) • h, (2 * π) • q.fst) := by
      refine (Real.continuous_fourierChar.comp (continuous_fst.inner continuous_const)).smul ?_
      exact (enlargedDyadicPiece φ L (p.spatialDeriv l) j).contDiff_coefficient.continuous.comp
        ((continuous_const.add ((continuous_snd.sub continuous_const).smul
          continuous_const)).prodMk (continuous_fst.const_smul (2 * π)))
    have hK : IsCompact (closedBall (0 : CoordinateSpace n) R ×ˢ Set.Icc (0 : ℝ) 1) :=
      (isCompact_closedBall 0 R).prod isCompact_Icc
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
    have hdom : Integrable
        (fun q : CoordinateSpace n × ℝ ↦
          (closedBall (0 : CoordinateSpace n) R).indicator (fun _ ↦ max M 0) q.fst * (1 : ℝ))
        (volume.prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
      have h1' : Integrable ((closedBall (0 : CoordinateSpace n) R).indicator
          (fun _ ↦ max M 0)) volume :=
        (integrableOn_const (isCompact_closedBall (0 : CoordinateSpace n) R).measure_lt_top.ne
          ).integrable_indicator measurableSet_closedBall
      have h2' : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
        integrableOn_const (by simp)
      exact h1'.mul_prod h2'
    refine hdom.mono' hcont.aestronglyMeasurable ?_
    have hae_t : ∀ᵐ q : CoordinateSpace n × ℝ
        ∂(volume.prod (volume.restrict (Set.Ioc (0 : ℝ) 1))), q.snd ∈ Set.Ioc (0 : ℝ) 1 :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hae_t] with q hqt
    rw [mul_one]
    by_cases hq1 : q.fst ∈ closedBall (0 : CoordinateSpace n) R
    · rw [indicator_of_mem hq1]
      exact (hM q ⟨hq1, Set.Ioc_subset_Icc_self hqt⟩).trans (le_max_left M 0)
    · rw [indicator_of_notMem hq1]
      have hge : (2 : ℝ) ^ (j + L) * φ.rOut ≤ ‖(2 * π) • q.fst‖ := by
        rw [mem_closedBall_zero_iff, not_le] at hq1
        rw [norm_smul, Real.norm_of_nonneg two_pi_pos.le]
        have hlt := (div_lt_iff₀ two_pi_pos).mp hq1
        linarith
      have h0 : φ.enlargedLittlewoodPaley L j ((2 * π) • q.fst) = 0 :=
        φ.enlargedLittlewoodPaley_eq_zero_of_le_norm (L := L) (j := j) hge
      simp [enlargedDyadicPiece_coefficient, h0]
  have hsum_joint : Integrable
      (fun q : CoordinateSpace n × ℝ ↦
        ∑ l : Fin n, h l • (𝐞 ⟪q.fst, x - y⟫ •
          (enlargedDyadicPiece φ L (p.spatialDeriv l) j).coefficient
            (x + (q.snd - 1) • h, (2 * π) • q.fst)))
      (volume.prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) :=
    integrable_finsetSum _ fun l _ ↦ (hjoint l).smul (h l)
  rw [integral_integral_swap hsum_joint]
  have hint_l : ∀ l : Fin n, Integrable
      (fun t : ℝ ↦ h l • ∫ ζ, 𝐞 ⟪ζ, x - y⟫ •
        (enlargedDyadicPiece φ L (p.spatialDeriv l) j).coefficient
          (x + (t - 1) • h, (2 * π) • ζ))
      (volume.restrict (Set.Ioc (0 : ℝ) 1)) := fun l ↦
    ((hjoint l).swap.integral_prod_left).smul (h l)
  calc ∫ t in Set.Ioc (0 : ℝ) 1, ∫ ζ,
        ∑ l : Fin n, h l • (𝐞 ⟪ζ, x - y⟫ •
          (enlargedDyadicPiece φ L (p.spatialDeriv l) j).coefficient
            (x + (t - 1) • h, (2 * π) • ζ))
      = ∫ t in Set.Ioc (0 : ℝ) 1,
          ∑ l : Fin n, h l • ∫ ζ, 𝐞 ⟪ζ, x - y⟫ •
            (enlargedDyadicPiece φ L (p.spatialDeriv l) j).coefficient
              (x + (t - 1) • h, (2 * π) • ζ) := by
        refine integral_congr_ae (.of_forall fun t ↦ ?_)
        dsimp only
        have hint_t : ∀ l ∈ (Finset.univ : Finset (Fin n)), Integrable
            (fun ζ ↦ h l • (𝐞 ⟪ζ, x - y⟫ •
              (enlargedDyadicPiece φ L (p.spatialDeriv l) j).coefficient
                (x + (t - 1) • h, (2 * π) • ζ))) volume := fun l _ ↦ by
          have hi := integrable_quantizationKernel_integrand
            ((enlargedDyadicPiece φ L (p.spatialDeriv l) j).integrable_coefficient hm
              (x + (t - 1) • h))
            (y + (t - 1) • h)
          exact (hi.congr (.of_forall fun ζ ↦ by dsimp only; rw [hdisp t])).smul (h l)
        rw [integral_finsetSum _ hint_t]
        exact Finset.sum_congr rfl fun l _ ↦ integral_smul _ _
    _ = ∑ l : Fin n, ∫ t in Set.Ioc (0 : ℝ) 1,
          h l • ∫ ζ, 𝐞 ⟪ζ, x - y⟫ •
            (enlargedDyadicPiece φ L (p.spatialDeriv l) j).coefficient
              (x + (t - 1) • h, (2 * π) • ζ) := integral_finsetSum _ fun l _ ↦ hint_l l
    _ = ∑ l : Fin n, h l • ∫ t in (0 : ℝ)..1,
          enlargedDyadicKernel φ L (p.spatialDeriv l) j
            (x + (t - 1) • h) (y + (t - 1) • h) := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [integral_smul, intervalIntegral.integral_of_le zero_le_one]
        congr 1
        refine integral_congr_ae (.of_forall fun t ↦ ?_)
        dsimp only
        rw [enlargedDyadicKernel, quantizationKernel_def, hdisp t]

/-! ### Spatial mollification at scale `2^r` -/

/-- If a Schwartz function `ψ₀` satisfies `ψ₀ 0 = 1`, then its inverse Fourier transform has
total integral `1`. -/
public theorem integral_fourierInv_schwartz_eq_one {n : ℕ}
    (ψ₀ : 𝓢(CoordinateSpace n, ℂ)) (hψ₀ : ψ₀ 0 = 1) :
    ∫ z : CoordinateSpace n, (𝓕⁻ ψ₀) z = 1 := by
  have hf : 𝓕 (𝓕⁻ ψ₀) = ψ₀ := FourierTransform.fourier_fourierInv_eq ψ₀
  have h := congrFun (congrArg (fun f : 𝓢(CoordinateSpace n, ℂ) ↦ (f : _ → ℂ)) hf) 0
  rw [SchwartzMap.fourier_coe, Real.fourier_eq] at h
  simp only [inner_zero_right, neg_zero, AddChar.map_zero_eq_one, one_smul] at h
  rw [h, hψ₀]

/-- First moment `∫ ‖z‖ · ‖η z‖ dz` of a complex Schwartz function `η`. -/
@[expose] public def schwartzFirstMoment {n : ℕ} (η : 𝓢(CoordinateSpace n, ℂ)) : ℝ :=
  ∫ z : CoordinateSpace n, ‖z‖ * ‖η z‖

/-- Integrability of the first-moment integrand `z ↦ ‖z‖ * ‖η z‖` for any Schwartz function `η`. -/
public theorem integrable_norm_mul_schwartz {n : ℕ} (η : 𝓢(CoordinateSpace n, ℂ)) :
    Integrable (fun z : CoordinateSpace n ↦ ‖z‖ * ‖η z‖) volume := by
  simpa [pow_one] using η.integrable_pow_mul (μ := volume) 1

/-- Nonnegativity of `schwartzFirstMoment η`. -/
public theorem schwartzFirstMoment_nonneg {n : ℕ} (η : 𝓢(CoordinateSpace n, ℂ)) :
    0 ≤ schwartzFirstMoment η :=
  integral_nonneg fun _ ↦ by positivity

/-- Low-spatial-frequency mollification of `enlargedDyadicKernel φ L p j` at scale `2^r` against
a Schwartz mollifier `η`. -/
@[expose] public def mollifiedDyadicKernelLo {n : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    {s : ℝ} (η : 𝓢(CoordinateSpace n, ℂ))
    (φ : ContDiffBump (0 : CoordinateSpace n)) (L : ℕ)
    (p : Symbol n V W s) (j r : ℕ)
    (x y : CoordinateSpace n) : V →L[ℂ] W :=
  ∫ z : CoordinateSpace n,
    η z • enlargedDyadicKernel φ L p j
      (x - ((2 : ℝ) ^ r)⁻¹ • z) (y - ((2 : ℝ) ^ r)⁻¹ • z)

/-- High-spatial-frequency remainder of `enlargedDyadicKernel φ L p j` at scale `2^r` relative
to a Schwartz mollifier `η`. -/
@[expose] public def mollifiedDyadicKernelHi {n : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    {s : ℝ} (η : 𝓢(CoordinateSpace n, ℂ))
    (φ : ContDiffBump (0 : CoordinateSpace n)) (L : ℕ)
    (p : Symbol n V W s) (j r : ℕ)
    (x y : CoordinateSpace n) : V →L[ℂ] W :=
  enlargedDyadicKernel φ L p j x y - mollifiedDyadicKernelLo η φ L p j r x y

/-- Low- and high-spatial-frequency pieces recombine to `enlargedDyadicKernel`. -/
public theorem mollifiedDyadicKernelLo_add_mollifiedDyadicKernelHi {n : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    {s : ℝ} (η : 𝓢(CoordinateSpace n, ℂ))
    (φ : ContDiffBump (0 : CoordinateSpace n)) (L : ℕ)
    (p : Symbol n V W s) (j r : ℕ) (x y : CoordinateSpace n) :
    mollifiedDyadicKernelLo η φ L p j r x y + mollifiedDyadicKernelHi η φ L p j r x y =
      enlargedDyadicKernel φ L p j x y := by
  simp [mollifiedDyadicKernelHi]

private theorem continuous_mollify_kernel {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (η : 𝓢(CoordinateSpace n, ℂ))
    {K : CoordinateSpace n → CoordinateSpace n → E}
    (hK : Continuous (Function.uncurry K)) {B : ℝ}
    (hK_bdd : ∀ x y, ‖K x y‖ ≤ B) (c : ℝ) :
    Continuous (Function.uncurry fun x y ↦
      ∫ z : CoordinateSpace n, η z • K (x - c • z) (y - c • z)) := by
  refine continuous_of_dominated
    (F := fun (q : CoordinateSpace n × CoordinateSpace n) (z : CoordinateSpace n) ↦
      η z • K (q.fst - c • z) (q.snd - c • z))
    (bound := fun z ↦ ‖η z‖ * B)
    (fun q ↦ by
      have h1 : Continuous fun z : CoordinateSpace n ↦ (q.fst - c • z, q.snd - c • z) :=
        (continuous_const.sub (continuous_id.const_smul c)).prodMk
          (continuous_const.sub (continuous_id.const_smul c))
      exact (η.continuous.smul (hK.comp h1)).aestronglyMeasurable)
    (fun q ↦ .of_forall fun z ↦ ?_) (η.integrable.norm.mul_const B)
    (.of_forall fun z ↦ by
      have h2 : Continuous fun q : CoordinateSpace n × CoordinateSpace n ↦
          (q.fst - c • z, q.snd - c • z) :=
        (continuous_fst.sub continuous_const).prodMk (continuous_snd.sub continuous_const)
      exact (hK.comp h2).const_smul (η z))
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hK_bdd _ _) (norm_nonneg _)

/-- Joint continuity of `mollifiedDyadicKernelLo η φ L p j r` on `ℝⁿ × ℝⁿ` for uniform `p`. -/
public theorem continuous_mollifiedDyadicKernelLo {n : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    {s : ℝ} (η : 𝓢(CoordinateSpace n, ℂ))
    (φ : ContDiffBump (0 : CoordinateSpace n)) (L : ℕ)
    {p : Symbol n V W s} (hp : p.IsUniform) (j r : ℕ) :
    Continuous (Function.uncurry (mollifiedDyadicKernelLo η φ L p j r)) := by
  obtain ⟨C, _, hdec, _⟩ := exists_enlargedDyadicKernel_bounds φ L hp
  refine continuous_mollify_kernel η (continuous_enlargedDyadicKernel φ L p j)
    (B := C * ((2 : ℝ) ^ j) ^ (s + n)) (fun x y ↦ ?_) (((2 : ℝ) ^ r)⁻¹)
  have hinv_le : ((1 + (2 : ℝ) ^ j * ‖x - y‖) ^ (n + 1))⁻¹ ≤ 1 := by
    rw [inv_le_one₀ (by positivity)]
    have hnn : 0 ≤ (2 : ℝ) ^ j * ‖x - y‖ := by positivity
    exact one_le_pow₀ (by linarith)
  exact (hdec j x y).trans (mul_le_of_le_one_right (by positivity) hinv_le)

/-- Joint continuity of `mollifiedDyadicKernelHi η φ L p j r` on `ℝⁿ × ℝⁿ` for uniform `p`. -/
public theorem continuous_mollifiedDyadicKernelHi {n : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    {s : ℝ} (η : 𝓢(CoordinateSpace n, ℂ))
    (φ : ContDiffBump (0 : CoordinateSpace n)) (L : ℕ)
    {p : Symbol n V W s} (hp : p.IsUniform) (j r : ℕ) :
    Continuous (Function.uncurry (mollifiedDyadicKernelHi η φ L p j r)) :=
  (continuous_enlargedDyadicKernel φ L p j).sub
    (continuous_mollifiedDyadicKernelLo η φ L hp j r)

/-- Uniform decay and first-moment bounds for `mollifiedDyadicKernelLo` and
`mollifiedDyadicKernelHi`, gaining `2^{-r}` on the high-spatial-frequency remainder whenever
`∫ η = 1`. -/
public theorem exists_mollifiedDyadicKernelLoHi_bounds {n : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
    {s : ℝ} {η : 𝓢(CoordinateSpace n, ℂ)} (hη : ∫ z : CoordinateSpace n, η z = 1)
    (φ : ContDiffBump (0 : CoordinateSpace n)) (L : ℕ)
    {p : Symbol n V W s} (hp : p.IsUniform) :
    ∃ C : ℝ, 0 < C ∧
      (∀ (j r : ℕ) (x y : CoordinateSpace n),
        ‖mollifiedDyadicKernelLo η φ L p j r x y‖ ≤
          C * ((2 : ℝ) ^ j) ^ (s + n) * ((1 + (2 : ℝ) ^ j * ‖x - y‖) ^ (n + 1))⁻¹) ∧
      (∀ (j r : ℕ) (x y : CoordinateSpace n),
        ‖x - y‖ * ‖mollifiedDyadicKernelLo η φ L p j r x y‖ ≤
          C * ((2 : ℝ) ^ j) ^ (s - 1 + n) *
            ((1 + (2 : ℝ) ^ j * ‖x - y‖) ^ (n + 1))⁻¹) ∧
      (∀ (j r : ℕ) (x y : CoordinateSpace n),
        ‖mollifiedDyadicKernelHi η φ L p j r x y‖ ≤
          C * ((2 : ℝ) ^ r)⁻¹ * ((2 : ℝ) ^ j) ^ (s + n) *
            ((1 + (2 : ℝ) ^ j * ‖x - y‖) ^ (n + 1))⁻¹) ∧
      (∀ (j r : ℕ) (x y : CoordinateSpace n),
        ‖x - y‖ * ‖mollifiedDyadicKernelHi η φ L p j r x y‖ ≤
          C * ((2 : ℝ) ^ r)⁻¹ * ((2 : ℝ) ^ j) ^ (s - 1 + n) *
            ((1 + (2 : ℝ) ^ j * ‖x - y‖) ^ (n + 1))⁻¹) := by
  obtain ⟨C₀, hC₀, hdec₀, hmom₀⟩ := exists_enlargedDyadicKernel_bounds φ L hp
  choose Cd hCd0 hd_dec hd_mom using fun l : Fin n ↦
    exists_enlargedDyadicKernel_bounds φ L (hp.spatialDeriv l)
  set C_d : ℝ := ∑ l : Fin n, Cd l
  set ηL1 : ℝ := ∫ z : CoordinateSpace n, ‖η z‖
  have hηL1_nn : 0 ≤ ηL1 := integral_nonneg fun _ ↦ norm_nonneg _
  set C_all : ℝ := max (C₀ * ηL1) (C_d * schwartzFirstMoment η) + 1
  have hC_pos : 0 < C_all := by
    have : 0 ≤ max (C₀ * ηL1) (C_d * schwartzFirstMoment η) :=
      le_max_of_le_left (mul_nonneg hC₀.le hηL1_nn)
    linarith
  -- Step 1: Pointwise and first-moment bounds for `mollifiedDyadicKernelLo`.
  have hLo_bound : ∀ (j r : ℕ) (x y : CoordinateSpace n),
      ‖mollifiedDyadicKernelLo η φ L p j r x y‖ ≤
        C₀ * ηL1 * ((2 : ℝ) ^ j) ^ (s + n) *
          ((1 + (2 : ℝ) ^ j * ‖x - y‖) ^ (n + 1))⁻¹ := fun j r x y ↦ by
    have hdisp : ∀ z : CoordinateSpace n,
        (x - ((2 : ℝ) ^ r)⁻¹ • z) - (y - ((2 : ℝ) ^ r)⁻¹ • z) = x - y := fun z ↦ by
      abel
    calc ‖mollifiedDyadicKernelLo η φ L p j r x y‖
        ≤ ∫ z, ‖η z • enlargedDyadicKernel φ L p j (x - ((2 : ℝ) ^ r)⁻¹ • z)
            (y - ((2 : ℝ) ^ r)⁻¹ • z)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ z, ‖η z‖ * (C₀ * ((2 : ℝ) ^ j) ^ (s + n) *
            ((1 + (2 : ℝ) ^ j * ‖x - y‖) ^ (n + 1))⁻¹) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
            (η.integrable.norm.mul_const _) (.of_forall fun z ↦ ?_)
          dsimp only
          rw [norm_smul]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          simpa only [hdisp z] using
            hdec₀ j (x - ((2 : ℝ) ^ r)⁻¹ • z) (y - ((2 : ℝ) ^ r)⁻¹ • z)
      _ = C₀ * ηL1 * ((2 : ℝ) ^ j) ^ (s + n) *
            ((1 + (2 : ℝ) ^ j * ‖x - y‖) ^ (n + 1))⁻¹ := by
          rw [integral_mul_const]
          ring
  have hLo_mom : ∀ (j r : ℕ) (x y : CoordinateSpace n),
      ‖x - y‖ * ‖mollifiedDyadicKernelLo η φ L p j r x y‖ ≤
        C₀ * ηL1 * ((2 : ℝ) ^ j) ^ (s - 1 + n) *
          ((1 + (2 : ℝ) ^ j * ‖x - y‖) ^ (n + 1))⁻¹ := fun j r x y ↦ by
    have hdisp : ∀ z : CoordinateSpace n,
        (x - ((2 : ℝ) ^ r)⁻¹ • z) - (y - ((2 : ℝ) ^ r)⁻¹ • z) = x - y := fun z ↦ by
      abel
    calc ‖x - y‖ * ‖mollifiedDyadicKernelLo η φ L p j r x y‖
        ≤ ‖x - y‖ * ∫ z, ‖η z‖ * ‖enlargedDyadicKernel φ L p j (x - ((2 : ℝ) ^ r)⁻¹ • z)
            (y - ((2 : ℝ) ^ r)⁻¹ • z)‖ := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          exact (norm_integral_le_integral_norm _).trans_eq
            (by simp_rw [norm_smul])
      _ = ∫ z, ‖η z‖ * (‖x - y‖ * ‖enlargedDyadicKernel φ L p j (x - ((2 : ℝ) ^ r)⁻¹ • z)
            (y - ((2 : ℝ) ^ r)⁻¹ • z)‖) := by
          rw [← integral_const_mul]
          exact integral_congr_ae (.of_forall fun z ↦ by ring)
      _ ≤ ∫ z, ‖η z‖ * (C₀ * ((2 : ℝ) ^ j) ^ (s - 1 + n) *
            ((1 + (2 : ℝ) ^ j * ‖x - y‖) ^ (n + 1))⁻¹) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ by positivity)
            (η.integrable.norm.mul_const _) (.of_forall fun z ↦ ?_)
          dsimp only
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          simpa only [hdisp z] using
            hmom₀ j (x - ((2 : ℝ) ^ r)⁻¹ • z) (y - ((2 : ℝ) ^ r)⁻¹ • z)
      _ = C₀ * ηL1 * ((2 : ℝ) ^ j) ^ (s - 1 + n) *
            ((1 + (2 : ℝ) ^ j * ‖x - y‖) ^ (n + 1))⁻¹ := by
          rw [integral_mul_const]
          ring
  -- Step 2: Integral difference representation and FTC bounds for `mollifiedDyadicKernelHi`.
  have hHi_eq : ∀ (j r : ℕ) (x y : CoordinateSpace n),
      mollifiedDyadicKernelHi η φ L p j r x y = ∫ z, η z •
        (enlargedDyadicKernel φ L p j x y -
          enlargedDyadicKernel φ L p j
            (x - ((2 : ℝ) ^ r)⁻¹ • z) (y - ((2 : ℝ) ^ r)⁻¹ • z)) :=
    fun j r x y ↦ by
    have hdisp : ∀ z : CoordinateSpace n,
        (x - ((2 : ℝ) ^ r)⁻¹ • z) - (y - ((2 : ℝ) ^ r)⁻¹ • z) = x - y := fun z ↦ by
      abel
    have hint1 : Integrable (fun z : CoordinateSpace n ↦ η z • enlargedDyadicKernel φ L p j x y) :=
      η.integrable.smul_const _
    have hint2 : Integrable (fun z : CoordinateSpace n ↦
        η z • enlargedDyadicKernel φ L p j (x - ((2 : ℝ) ^ r)⁻¹ • z)
          (y - ((2 : ℝ) ^ r)⁻¹ • z)) := by
      set c : ℝ := ((2 : ℝ) ^ r)⁻¹
      have hcont : Continuous fun z : CoordinateSpace n ↦
          η z • Function.uncurry (enlargedDyadicKernel φ L p j) (x - c • z, y - c • z) :=
        η.continuous.smul ((continuous_enlargedDyadicKernel φ L p j).comp
          ((continuous_const.sub (continuous_id.const_smul c)).prodMk
            (continuous_const.sub (continuous_id.const_smul c))))
      refine (η.integrable.norm.mul_const
        (C₀ * ((2 : ℝ) ^ j) ^ (s + n))).mono' hcont.aestronglyMeasurable
        (.of_forall fun z ↦ ?_)
      rw [norm_smul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have hinv : ((1 + (2 : ℝ) ^ j * ‖x - y‖) ^ (n + 1))⁻¹ ≤ 1 := by
        rw [inv_le_one₀ (by positivity)]
        have hnn : 0 ≤ (2 : ℝ) ^ j * ‖x - y‖ := by positivity
        exact one_le_pow₀ (by linarith)
      have hle := hdec₀ j (x - ((2 : ℝ) ^ r)⁻¹ • z) (y - ((2 : ℝ) ^ r)⁻¹ • z)
      rw [hdisp z] at hle
      exact hle.trans (mul_le_of_le_one_right (by positivity) hinv)
    have hK_int : enlargedDyadicKernel φ L p j x y =
        ∫ z : CoordinateSpace n, η z • enlargedDyadicKernel φ L p j x y := by
      rw [integral_smul_const, hη, one_smul]
    calc mollifiedDyadicKernelHi η φ L p j r x y
        = enlargedDyadicKernel φ L p j x y - mollifiedDyadicKernelLo η φ L p j r x y := rfl
      _ = (∫ z : CoordinateSpace n, η z • enlargedDyadicKernel φ L p j x y) -
            ∫ z : CoordinateSpace n, η z •
              enlargedDyadicKernel φ L p j
                (x - ((2 : ℝ) ^ r)⁻¹ • z) (y - ((2 : ℝ) ^ r)⁻¹ • z) := by
          rw [← hK_int, mollifiedDyadicKernelLo]
      _ = ∫ z : CoordinateSpace n, (η z • enlargedDyadicKernel φ L p j x y -
            η z • enlargedDyadicKernel φ L p j
              (x - ((2 : ℝ) ^ r)⁻¹ • z) (y - ((2 : ℝ) ^ r)⁻¹ • z)) :=
          (integral_sub hint1 hint2).symm
      _ = ∫ z, η z • (enlargedDyadicKernel φ L p j x y -
            enlargedDyadicKernel φ L p j
              (x - ((2 : ℝ) ^ r)⁻¹ • z) (y - ((2 : ℝ) ^ r)⁻¹ • z)) :=
          integral_congr_ae (.of_forall fun z ↦ (smul_sub _ _ _).symm)
  have hsub_dec : ∀ (j : ℕ) (x y h : CoordinateSpace n),
      ‖enlargedDyadicKernel φ L p j x y - enlargedDyadicKernel φ L p j (x - h) (y - h)‖ ≤
        C_d * ‖h‖ * ((2 : ℝ) ^ j) ^ (s + n) *
          ((1 + (2 : ℝ) ^ j * ‖x - y‖) ^ (n + 1))⁻¹ := fun j x y h ↦ by
    rw [enlargedDyadicKernel_sub_translate φ L p j x y h]
    have hdisp : ∀ t : ℝ, (x + (t - 1) • h) - (y + (t - 1) • h) = x - y := fun t ↦ by abel
    calc ‖∑ l : Fin n, h l • ∫ t in (0 : ℝ)..1,
          enlargedDyadicKernel φ L (p.spatialDeriv l) j
            (x + (t - 1) • h) (y + (t - 1) • h)‖
        ≤ ∑ l : Fin n, ‖h l • ∫ t in (0 : ℝ)..1,
            enlargedDyadicKernel φ L (p.spatialDeriv l) j
              (x + (t - 1) • h) (y + (t - 1) • h)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ l : Fin n, ‖h‖ * (Cd l * ((2 : ℝ) ^ j) ^ (s + n) *
            ((1 + (2 : ℝ) ^ j * ‖x - y‖) ^ (n + 1))⁻¹) := by
          refine Finset.sum_le_sum fun l _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs]
          have hcoord : |h l| ≤ ‖h‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le h l
          have hint_le : ‖∫ t in (0 : ℝ)..1,
              enlargedDyadicKernel φ L (p.spatialDeriv l) j
                (x + (t - 1) • h) (y + (t - 1) • h)‖ ≤
              Cd l * ((2 : ℝ) ^ j) ^ (s + n) *
                ((1 + (2 : ℝ) ^ j * ‖x - y‖) ^ (n + 1))⁻¹ := by
            have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
              (C := Cd l * ((2 : ℝ) ^ j) ^ (s + n) *
                ((1 + (2 : ℝ) ^ j * ‖x - y‖) ^ (n + 1))⁻¹)
              (f := fun t ↦ enlargedDyadicKernel φ L (p.spatialDeriv l) j
                (x + (t - 1) • h) (y + (t - 1) • h))
              fun t _ ↦ by
                simpa only [hdisp t] using hd_dec l j (x + (t - 1) • h) (y + (t - 1) • h)
            simpa using h
          exact mul_le_mul hcoord hint_le (norm_nonneg _) (norm_nonneg _)
      _ = C_d * ‖h‖ * ((2 : ℝ) ^ j) ^ (s + n) *
            ((1 + (2 : ℝ) ^ j * ‖x - y‖) ^ (n + 1))⁻¹ := by
          dsimp only [C_d]
          rw [← Finset.mul_sum]
          simp_rw [mul_assoc, ← Finset.sum_mul]
          ring
  have hsub_mom : ∀ (j : ℕ) (x y h : CoordinateSpace n),
      ‖x - y‖ * ‖enlargedDyadicKernel φ L p j x y -
          enlargedDyadicKernel φ L p j (x - h) (y - h)‖ ≤
        C_d * ‖h‖ * ((2 : ℝ) ^ j) ^ (s - 1 + n) *
          ((1 + (2 : ℝ) ^ j * ‖x - y‖) ^ (n + 1))⁻¹ := fun j x y h ↦ by
    rw [enlargedDyadicKernel_sub_translate φ L p j x y h]
    have hdisp : ∀ t : ℝ, (x + (t - 1) • h) - (y + (t - 1) • h) = x - y := fun t ↦ by abel
    calc ‖x - y‖ * ‖∑ l : Fin n, h l • ∫ t in (0 : ℝ)..1,
          enlargedDyadicKernel φ L (p.spatialDeriv l) j
            (x + (t - 1) • h) (y + (t - 1) • h)‖
        ≤ ‖x - y‖ * ∑ l : Fin n, ‖h l • ∫ t in (0 : ℝ)..1,
            enlargedDyadicKernel φ L (p.spatialDeriv l) j
              (x + (t - 1) • h) (y + (t - 1) • h)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
      _ = ∑ l : Fin n, |h l| * (‖x - y‖ * ‖∫ t in (0 : ℝ)..1,
            enlargedDyadicKernel φ L (p.spatialDeriv l) j
              (x + (t - 1) • h) (y + (t - 1) • h)‖) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs]; ring
      _ ≤ ∑ l : Fin n, ‖h‖ * (Cd l * ((2 : ℝ) ^ j) ^ (s - 1 + n) *
            ((1 + (2 : ℝ) ^ j * ‖x - y‖) ^ (n + 1))⁻¹) := by
          refine Finset.sum_le_sum fun l _ ↦ ?_
          have hcoord : |h l| ≤ ‖h‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le h l
          have hint_le : ‖x - y‖ * ‖∫ t in (0 : ℝ)..1,
              enlargedDyadicKernel φ L (p.spatialDeriv l) j
                (x + (t - 1) • h) (y + (t - 1) • h)‖ ≤
              Cd l * ((2 : ℝ) ^ j) ^ (s - 1 + n) *
                ((1 + (2 : ℝ) ^ j * ‖x - y‖) ^ (n + 1))⁻¹ := by
            have h1 : ‖x - y‖ * ‖∫ t in (0 : ℝ)..1,
                enlargedDyadicKernel φ L (p.spatialDeriv l) j
                  (x + (t - 1) • h) (y + (t - 1) • h)‖ =
                ‖∫ t in (0 : ℝ)..1, ‖x - y‖ •
                  enlargedDyadicKernel φ L (p.spatialDeriv l) j
                    (x + (t - 1) • h) (y + (t - 1) • h)‖ := by
              rw [intervalIntegral.integral_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
            rw [h1]
            have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
              (C := Cd l * ((2 : ℝ) ^ j) ^ (s - 1 + n) *
                ((1 + (2 : ℝ) ^ j * ‖x - y‖) ^ (n + 1))⁻¹)
              (f := fun t ↦ ‖x - y‖ •
                enlargedDyadicKernel φ L (p.spatialDeriv l) j
                  (x + (t - 1) • h) (y + (t - 1) • h))
              fun t _ ↦ by
                rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
                simpa only [hdisp t] using hd_mom l j (x + (t - 1) • h) (y + (t - 1) • h)
            simpa using h2
          exact mul_le_mul hcoord hint_le (by positivity) (norm_nonneg _)
      _ = C_d * ‖h‖ * ((2 : ℝ) ^ j) ^ (s - 1 + n) *
            ((1 + (2 : ℝ) ^ j * ‖x - y‖) ^ (n + 1))⁻¹ := by
          dsimp only [C_d]
          rw [← Finset.mul_sum]
          simp_rw [mul_assoc, ← Finset.sum_mul]
          ring
  -- Step 3: Assemble all four uniform bounds.
  refine ⟨C_all, hC_pos, fun j r x y ↦ ?_, fun j r x y ↦ ?_, fun j r x y ↦ ?_,
    fun j r x y ↦ ?_⟩
  · exact (hLo_bound j r x y).trans (by
      gcongr
      exact (le_max_left _ _).trans (by linarith))
  · exact (hLo_mom j r x y).trans (by
      gcongr
      exact (le_max_left _ _).trans (by linarith))
  · rw [hHi_eq]
    calc ‖∫ z, η z • (enlargedDyadicKernel φ L p j x y -
          enlargedDyadicKernel φ L p j
            (x - ((2 : ℝ) ^ r)⁻¹ • z) (y - ((2 : ℝ) ^ r)⁻¹ • z))‖
        ≤ ∫ z, ‖η z • (enlargedDyadicKernel φ L p j x y -
            enlargedDyadicKernel φ L p j
              (x - ((2 : ℝ) ^ r)⁻¹ • z) (y - ((2 : ℝ) ^ r)⁻¹ • z))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ z, (‖z‖ * ‖η z‖) * (C_d * ((2 : ℝ) ^ r)⁻¹ *
            ((2 : ℝ) ^ j) ^ (s + n) * ((1 + (2 : ℝ) ^ j * ‖x - y‖) ^ (n + 1))⁻¹) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
            ((integrable_norm_mul_schwartz η).mul_const _) (.of_forall fun z ↦ ?_)
          dsimp only
          rw [norm_smul]
          have hsub := hsub_dec j x y (((2 : ℝ) ^ r)⁻¹ • z)
          rw [norm_smul, Real.norm_of_nonneg (by positivity)] at hsub
          calc ‖η z‖ * ‖enlargedDyadicKernel φ L p j x y -
                enlargedDyadicKernel φ L p j
                  (x - ((2 : ℝ) ^ r)⁻¹ • z) (y - ((2 : ℝ) ^ r)⁻¹ • z)‖
              ≤ ‖η z‖ * (C_d * (((2 : ℝ) ^ r)⁻¹ * ‖z‖) *
                  ((2 : ℝ) ^ j) ^ (s + n) *
                  ((1 + (2 : ℝ) ^ j * ‖x - y‖) ^ (n + 1))⁻¹) :=
                mul_le_mul_of_nonneg_left hsub (norm_nonneg _)
            _ = (‖z‖ * ‖η z‖) * (C_d * ((2 : ℝ) ^ r)⁻¹ *
                  ((2 : ℝ) ^ j) ^ (s + n) *
                  ((1 + (2 : ℝ) ^ j * ‖x - y‖) ^ (n + 1))⁻¹) := by ring
      _ = C_d * schwartzFirstMoment η * ((2 : ℝ) ^ r)⁻¹ * ((2 : ℝ) ^ j) ^ (s + n) *
            ((1 + (2 : ℝ) ^ j * ‖x - y‖) ^ (n + 1))⁻¹ := by
          rw [integral_mul_const, schwartzFirstMoment]; ring
      _ ≤ C_all * ((2 : ℝ) ^ r)⁻¹ * ((2 : ℝ) ^ j) ^ (s + n) *
            ((1 + (2 : ℝ) ^ j * ‖x - y‖) ^ (n + 1))⁻¹ := by
          gcongr
          exact (le_max_right _ _).trans (by linarith)
  · rw [hHi_eq]
    calc ‖x - y‖ * ‖∫ z, η z • (enlargedDyadicKernel φ L p j x y -
          enlargedDyadicKernel φ L p j
            (x - ((2 : ℝ) ^ r)⁻¹ • z) (y - ((2 : ℝ) ^ r)⁻¹ • z))‖
        ≤ ∫ z, ‖η z‖ * (‖x - y‖ * ‖enlargedDyadicKernel φ L p j x y -
            enlargedDyadicKernel φ L p j
              (x - ((2 : ℝ) ^ r)⁻¹ • z) (y - ((2 : ℝ) ^ r)⁻¹ • z)‖) := by
          calc ‖x - y‖ * ‖∫ z, η z • (enlargedDyadicKernel φ L p j x y -
                enlargedDyadicKernel φ L p j
                  (x - ((2 : ℝ) ^ r)⁻¹ • z) (y - ((2 : ℝ) ^ r)⁻¹ • z))‖
              ≤ ‖x - y‖ * ∫ z, ‖η z‖ * ‖enlargedDyadicKernel φ L p j x y -
                  enlargedDyadicKernel φ L p j (x - ((2 : ℝ) ^ r)⁻¹ • z)
                    (y - ((2 : ℝ) ^ r)⁻¹ • z)‖ := by
                refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
                exact (norm_integral_le_integral_norm _).trans_eq (by simp_rw [norm_smul])
            _ = ∫ z, ‖η z‖ * (‖x - y‖ * ‖enlargedDyadicKernel φ L p j x y -
                  enlargedDyadicKernel φ L p j (x - ((2 : ℝ) ^ r)⁻¹ • z)
                    (y - ((2 : ℝ) ^ r)⁻¹ • z)‖) := by
                rw [← integral_const_mul]
                exact integral_congr_ae (.of_forall fun z ↦ by ring)
      _ ≤ ∫ z, (‖z‖ * ‖η z‖) * (C_d * ((2 : ℝ) ^ r)⁻¹ *
            ((2 : ℝ) ^ j) ^ (s - 1 + n) *
            ((1 + (2 : ℝ) ^ j * ‖x - y‖) ^ (n + 1))⁻¹) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ by positivity)
            ((integrable_norm_mul_schwartz η).mul_const _) (.of_forall fun z ↦ ?_)
          dsimp only
          have hsub := hsub_mom j x y (((2 : ℝ) ^ r)⁻¹ • z)
          rw [norm_smul, Real.norm_of_nonneg (by positivity)] at hsub
          calc ‖η z‖ * (‖x - y‖ * ‖enlargedDyadicKernel φ L p j x y -
                enlargedDyadicKernel φ L p j
                  (x - ((2 : ℝ) ^ r)⁻¹ • z) (y - ((2 : ℝ) ^ r)⁻¹ • z)‖)
              ≤ ‖η z‖ * (C_d * (((2 : ℝ) ^ r)⁻¹ * ‖z‖) *
                  ((2 : ℝ) ^ j) ^ (s - 1 + n) *
                  ((1 + (2 : ℝ) ^ j * ‖x - y‖) ^ (n + 1))⁻¹) :=
                mul_le_mul_of_nonneg_left hsub (norm_nonneg _)
            _ = (‖z‖ * ‖η z‖) * (C_d * ((2 : ℝ) ^ r)⁻¹ *
                  ((2 : ℝ) ^ j) ^ (s - 1 + n) *
                  ((1 + (2 : ℝ) ^ j * ‖x - y‖) ^ (n + 1))⁻¹) := by ring
      _ = C_d * schwartzFirstMoment η * ((2 : ℝ) ^ r)⁻¹ * ((2 : ℝ) ^ j) ^ (s - 1 + n) *
            ((1 + (2 : ℝ) ^ j * ‖x - y‖) ^ (n + 1))⁻¹ := by
          rw [integral_mul_const, schwartzFirstMoment]; ring
      _ ≤ C_all * ((2 : ℝ) ^ r)⁻¹ * ((2 : ℝ) ^ j) ^ (s - 1 + n) *
            ((1 + (2 : ℝ) ^ j * ‖x - y‖) ^ (n + 1))⁻¹ := by
          gcongr
          exact (le_max_right _ _).trans (by linarith)

end PaperLib.Analysis.Pseudodifferential
