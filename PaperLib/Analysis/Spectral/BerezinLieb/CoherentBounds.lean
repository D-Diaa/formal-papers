/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.BerezinLieb.RieszMeans
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Berezin–Lieb Coherent-State Upper and Lower Bounds

Reusable library theory for the integral Berezin–Lieb inequalities comparing first-order
spectral Riesz means against phase-space averages of covariant (variational form) and
contravariant symbols, together with a non-vacuity witness on `ℓ²(ℕ, ℂ)`.

## Main results

* **Berezin–Lieb lower bound**:
  `PaperLib.BerezinLieb.lintegral_max_zero_sub_re_le_rieszMean`,
  `PaperLib.BerezinLieb.integrable_max_zero_sub_re`,
  `PaperLib.BerezinLieb.integral_max_zero_sub_re_le_rieszMean`,
  `PaperLib.BerezinLieb.integral_max_zero_sub_re_le_rieszMean_clm`.
* **Berezin–Lieb upper bound**:
  `PaperLib.BerezinLieb.ofReal_rieszMean_le_lintegral`,
  `PaperLib.BerezinLieb.rieszMean_le_integral_max_zero_sub`.
* **Non-vacuity witness**:
  `PaperLib.BerezinLieb.exists_coherentBounds_witness_lp_nat_complex`.

## References

* F. A. Berezin, *Covariant and contravariant symbols of operators*, Mathematics of the
  USSR-Izvestiya 6 (1972), no. 5, 1117–1151, DOI `10.1070/im1972v006n05abeh001913`.
* F. A. Berezin, *Quantization*, Mathematics of the USSR-Izvestiya 8 (1974), no. 5, 1109–1165,
  DOI `10.1070/im1974v008n05abeh002140`.
* E. H. Lieb, *The classical limit of quantum spin systems*, Communications in Mathematical
  Physics 31 (1973), no. 4, 327–340, DOI `10.1007/bf01646493`.
* M. Reed and B. Simon, *Methods of Modern Mathematical Physics*, Academic Press, 1972,
  DOI `10.1016/b978-0-12-585001-8.x5001-6`.
* B. Simon, *The classical limit of quantum partition functions*, Communications in Mathematical
  Physics 71 (1980), no. 3, 247–276, DOI `10.1007/bf01197294`.
* K. Zhu, *Analysis on Fock Spaces*, Graduate Texts in Mathematics, vol. 263, Springer, 2012,
  DOI `10.1007/978-1-4419-8801-0`.
-/

public section

noncomputable section

open Filter MeasureTheory Topology
open scoped ENNReal InnerProductSpace NNReal

namespace PaperLib.BerezinLieb

/-! ### Berezin–Lieb lower bound via variational coherent states -/

section LowerBound

/-- **Berezin–Lieb lower bound (extended Lebesgue integral form)**: for a Hermitian nonnegative
sesquilinear form `B` with orthonormal variational eigensystem `(basis, eigval, eigvec)` along
`J : V →L[ℂ] H` and a coherent state family `v : X → V` satisfying `‖J (v x)‖ = 1` a.e. and the
resolution of the identity `∫ x, ‖⟪basis n, J (v x)⟫_ℂ‖ ^ 2 ∂μ = 1`, the extended Lebesgue
integral of `x ↦ max 0 (lam - (B (v x) (v x)).re)` is bounded above by
`ENNReal.ofReal (rieszMean eigval lam)`. -/
theorem lintegral_max_zero_sub_re_le_rieszMean
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hsymm : ∀ u w : V, B w u = star (B u w))
    (hnonneg : ∀ u : V, 0 ≤ (B u u).re)
    {J : V →L[ℂ] H}
    (basis : HilbertBasis ℕ ℂ H)
    (eigval : ℕ → ℝ)
    (heig_nonneg : ∀ n, 0 ≤ eigval n)
    (htend : Tendsto eigval atTop atTop)
    (eigvec : ℕ → V)
    (hJeq : ∀ n, J (eigvec n) = basis n)
    (heig : ∀ (n : ℕ) (u : V), B (eigvec n) u = (eigval n : ℂ) * ⟪J (eigvec n), J u⟫_ℂ)
    (v : X → V)
    (hB_meas : AEMeasurable (fun x ↦ (B (v x) (v x)).re) μ)
    (hJ_meas : ∀ n, AEMeasurable (fun x ↦ ‖⟪basis n, J (v x)⟫_ℂ‖ ^ 2) μ)
    (hv_norm : ∀ᵐ x ∂μ, ‖J (v x)‖ = 1)
    (hv_res : ∀ n : ℕ, ∫ x, ‖⟪basis n, J (v x)⟫_ℂ‖ ^ 2 ∂μ = 1)
    (lam : ℝ) :
    ∫⁻ x, ENNReal.ofReal (max 0 (lam - (B (v x) (v x)).re)) ∂μ ≤
      ENNReal.ofReal (rieszMean eigval lam) := by
  have hB_eq : (fun x ↦ ENNReal.ofReal (max 0 (lam - (B (v x) (v x)).re))) =ᵐ[μ]
      fun x ↦ ENNReal.ofReal (max 0 (lam - hB_meas.mk _ x)) :=
    hB_meas.ae_eq_mk.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx]
  rw [lintegral_congr_ae hB_eq]
  have hpt : (fun x ↦ ENNReal.ofReal (max 0 (lam - hB_meas.mk _ x))) ≤ᵐ[μ]
      fun x ↦ ∑' n : ℕ,
        ENNReal.ofReal (‖⟪basis n, J (v x)⟫_ℂ‖ ^ 2) * ENNReal.ofReal (max 0 (lam - eigval n)) := by
    filter_upwards [hv_norm, hB_meas.ae_eq_mk] with x hnx hBx
    rw [← hBx]
    have hle := max_zero_sub_re_le_tsum_norm_inner_sq_mul_max_zero_sub
      B hsymm hnonneg basis eigval heig_nonneg htend eigvec hJeq heig hnx lam
    have hsum : Summable (fun n : ℕ ↦ ‖⟪basis n, J (v x)⟫_ℂ‖ ^ 2 * max 0 (lam - eigval n)) := by
      refine summable_of_ne_finset_zero (s := (finite_lt_of_tendsto_atTop htend lam).toFinset)
        fun n hn ↦ ?_
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_lt] at hn
      rw [max_eq_left (sub_nonpos.mpr hn), mul_zero]
    refine (ENNReal.ofReal_le_ofReal hle).trans_eq ?_
    rw [ENNReal.ofReal_tsum_of_nonneg
      (fun n ↦ mul_nonneg (sq_nonneg _) (le_max_left 0 _)) hsum]
    exact tsum_congr fun n ↦ ENNReal.ofReal_mul (sq_nonneg _)
  calc
    ∫⁻ x, ENNReal.ofReal (max 0 (lam - hB_meas.mk _ x)) ∂μ
        ≤ ∫⁻ x, ∑' n : ℕ,
            ENNReal.ofReal (‖⟪basis n, J (v x)⟫_ℂ‖ ^ 2) *
              ENNReal.ofReal (max 0 (lam - eigval n)) ∂μ :=
          lintegral_mono_ae hpt
    _ = ∑' n : ℕ, ∫⁻ x,
            ENNReal.ofReal (‖⟪basis n, J (v x)⟫_ℂ‖ ^ 2) *
              ENNReal.ofReal (max 0 (lam - eigval n)) ∂μ :=
          lintegral_tsum fun n ↦ (hJ_meas n).ennreal_ofReal.mul_const _
    _ = ∑' n : ℕ,
            (∫⁻ x, ENNReal.ofReal (‖⟪basis n, J (v x)⟫_ℂ‖ ^ 2) ∂μ) *
              ENNReal.ofReal (max 0 (lam - eigval n)) := by
          refine tsum_congr fun n ↦ ?_
          exact lintegral_mul_const'' _ (hJ_meas n).ennreal_ofReal
    _ = ∑' n : ℕ, ENNReal.ofReal (max 0 (lam - eigval n)) := by
          refine tsum_congr fun n ↦ ?_
          have hint_n : Integrable (fun x ↦ ‖⟪basis n, J (v x)⟫_ℂ‖ ^ 2) μ :=
            integrable_of_integral_eq_one (hv_res n)
          have hlin_n : ∫⁻ x, ENNReal.ofReal (‖⟪basis n, J (v x)⟫_ℂ‖ ^ 2) ∂μ = 1 := by
            rw [← ofReal_integral_eq_lintegral_ofReal hint_n (ae_of_all _ fun _ ↦ sq_nonneg _),
              hv_res n, ENNReal.ofReal_one]
          rw [hlin_n, one_mul]
    _ = ENNReal.ofReal (rieszMean eigval lam) := by
          rw [rieszMean_def]
          exact (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ le_max_left 0 _)
            (summable_rieszMean_of_tendsto_atTop htend lam)).symm

/-- **Integrability of the coherent-state Riesz integrand**: under the hypotheses of
`lintegral_max_zero_sub_re_le_rieszMean`, `x ↦ max 0 (lam - (B (v x) (v x)).re)` is
`μ`-integrable. -/
theorem integrable_max_zero_sub_re
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hsymm : ∀ u w : V, B w u = star (B u w))
    (hnonneg : ∀ u : V, 0 ≤ (B u u).re)
    {J : V →L[ℂ] H}
    (basis : HilbertBasis ℕ ℂ H)
    (eigval : ℕ → ℝ)
    (heig_nonneg : ∀ n, 0 ≤ eigval n)
    (htend : Tendsto eigval atTop atTop)
    (eigvec : ℕ → V)
    (hJeq : ∀ n, J (eigvec n) = basis n)
    (heig : ∀ (n : ℕ) (u : V), B (eigvec n) u = (eigval n : ℂ) * ⟪J (eigvec n), J u⟫_ℂ)
    (v : X → V)
    (hB_meas : AEMeasurable (fun x ↦ (B (v x) (v x)).re) μ)
    (hJ_meas : ∀ n, AEMeasurable (fun x ↦ ‖⟪basis n, J (v x)⟫_ℂ‖ ^ 2) μ)
    (hv_norm : ∀ᵐ x ∂μ, ‖J (v x)‖ = 1)
    (hv_res : ∀ n : ℕ, ∫ x, ‖⟪basis n, J (v x)⟫_ℂ‖ ^ 2 ∂μ = 1)
    (lam : ℝ) :
    Integrable (fun x ↦ max 0 (lam - (B (v x) (v x)).re)) μ := by
  have hmeas : AEMeasurable (fun x ↦ max 0 (lam - (B (v x) (v x)).re)) μ :=
    aemeasurable_const.max (aemeasurable_const.sub hB_meas)
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have heq : (fun x ↦ ‖max 0 (lam - (B (v x) (v x)).re)‖ₑ) =
      fun x ↦ ENNReal.ofReal (max 0 (lam - (B (v x) (v x)).re)) := by
    funext x
    exact Real.eNorm_eq_ofReal (le_max_left 0 _)
  rw [heq]
  exact (lintegral_max_zero_sub_re_le_rieszMean μ B hsymm hnonneg basis eigval heig_nonneg htend
    eigvec hJeq heig v hB_meas hJ_meas hv_norm hv_res lam).trans_lt ENNReal.ofReal_lt_top

/-- **Berezin–Lieb lower bound (Bochner integral form)**: for a Hermitian nonnegative sesquilinear
form `B` with orthonormal variational eigensystem `(basis, eigval, eigvec)` along `J : V →L[ℂ] H`
and a measurable coherent family `v : X → V`,
`∫ x, max 0 (lam - (B (v x) (v x)).re) ∂μ ≤ rieszMean eigval lam`. -/
theorem integral_max_zero_sub_re_le_rieszMean
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hsymm : ∀ u w : V, B w u = star (B u w))
    (hnonneg : ∀ u : V, 0 ≤ (B u u).re)
    {J : V →L[ℂ] H}
    (basis : HilbertBasis ℕ ℂ H)
    (eigval : ℕ → ℝ)
    (heig_nonneg : ∀ n, 0 ≤ eigval n)
    (htend : Tendsto eigval atTop atTop)
    (eigvec : ℕ → V)
    (hJeq : ∀ n, J (eigvec n) = basis n)
    (heig : ∀ (n : ℕ) (u : V), B (eigvec n) u = (eigval n : ℂ) * ⟪J (eigvec n), J u⟫_ℂ)
    (v : X → V)
    (hB_meas : AEMeasurable (fun x ↦ (B (v x) (v x)).re) μ)
    (hJ_meas : ∀ n, AEMeasurable (fun x ↦ ‖⟪basis n, J (v x)⟫_ℂ‖ ^ 2) μ)
    (hv_norm : ∀ᵐ x ∂μ, ‖J (v x)‖ = 1)
    (hv_res : ∀ n : ℕ, ∫ x, ‖⟪basis n, J (v x)⟫_ℂ‖ ^ 2 ∂μ = 1)
    (lam : ℝ) :
    ∫ x, max 0 (lam - (B (v x) (v x)).re) ∂μ ≤ rieszMean eigval lam := by
  have hint := integrable_max_zero_sub_re μ B hsymm hnonneg basis eigval heig_nonneg htend
    eigvec hJeq heig v hB_meas hJ_meas hv_norm hv_res lam
  have hlin := lintegral_max_zero_sub_re_le_rieszMean μ B hsymm hnonneg basis eigval heig_nonneg
    htend eigvec hJeq heig v hB_meas hJ_meas hv_norm hv_res lam
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ le_max_left 0 _)] at hlin
  exact (ENNReal.ofReal_le_ofReal_iff (rieszMean_nonneg eigval lam)).1 hlin

/-- **Berezin–Lieb lower bound for continuous sesquilinear forms**: when `B : V →L⋆[ℂ] V →L[ℂ] ℂ`
is continuous and `V` carries an `OpensMeasurableSpace` structure, `hv_meas : AEMeasurable v μ`
suffices to deduce `∫ x, max 0 (lam - (B (v x) (v x)).re) ∂μ ≤ rieszMean eigval lam`. -/
theorem integral_max_zero_sub_re_le_rieszMean_clm
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [MeasurableSpace V] [OpensMeasurableSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (B : V →L⋆[ℂ] V →L[ℂ] ℂ)
    (hsymm : ∀ u w : V, B w u = star (B u w))
    (hnonneg : ∀ u : V, 0 ≤ (B u u).re)
    {J : V →L[ℂ] H}
    (basis : HilbertBasis ℕ ℂ H)
    (eigval : ℕ → ℝ)
    (heig_nonneg : ∀ n, 0 ≤ eigval n)
    (htend : Tendsto eigval atTop atTop)
    (eigvec : ℕ → V)
    (hJeq : ∀ n, J (eigvec n) = basis n)
    (heig : ∀ (n : ℕ) (u : V), B (eigvec n) u = (eigval n : ℂ) * ⟪J (eigvec n), J u⟫_ℂ)
    (v : X → V)
    (hv_meas : AEMeasurable v μ)
    (hv_norm : ∀ᵐ x ∂μ, ‖J (v x)‖ = 1)
    (hv_res : ∀ n : ℕ, ∫ x, ‖⟪basis n, J (v x)⟫_ℂ‖ ^ 2 ∂μ = 1)
    (lam : ℝ) :
    ∫ x, max 0 (lam - (B (v x) (v x)).re) ∂μ ≤ rieszMean eigval lam := by
  have hB_cont : Continuous (fun u : V ↦ (B u u).re) :=
    Complex.continuous_re.comp (B.continuous.clm_apply continuous_id)
  have hB_meas : AEMeasurable (fun x ↦ (B.toLinearMap₁₂ (v x) (v x)).re) μ :=
    hB_cont.measurable.comp_aemeasurable hv_meas
  have hJ_meas : ∀ n : ℕ, AEMeasurable (fun x ↦ ‖⟪basis n, J (v x)⟫_ℂ‖ ^ 2) μ := by
    intro n
    have hcont : Continuous (fun u : V ↦ ‖⟪basis n, J u⟫_ℂ‖ ^ 2) :=
      ((continuous_const.inner J.continuous).norm).pow 2
    exact hcont.measurable.comp_aemeasurable hv_meas
  exact integral_max_zero_sub_re_le_rieszMean μ B.toLinearMap₁₂ hsymm hnonneg basis eigval
    heig_nonneg htend eigvec hJeq heig v hB_meas hJ_meas hv_norm hv_res lam

end LowerBound

/-! ### Berezin–Lieb upper bound via contravariant symbol -/

section UpperBound

private lemma convexOn_max_zero_sub (lam : ℝ) :
    ConvexOn ℝ Set.univ (fun t : ℝ ↦ max 0 (lam - t)) := by
  have hlin : ConvexOn ℝ Set.univ (fun t : ℝ ↦ lam - t) := by
    refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ le_of_eq ?_⟩
    change lam - (a * x + b * y) = a * (lam - x) + b * (lam - y)
    calc
      lam - (a * x + b * y) = (a + b) * lam - (a * x + b * y) := by rw [hab, one_mul]
      _ = a * (lam - x) + b * (lam - y) := by ring
  exact (convexOn_const (0 : ℝ) convex_univ).sup hlin

/-- **Berezin–Lieb upper bound (extended Lebesgue integral form)**: for a measurable family
`f : X → H` with `‖f x‖ = 1` a.e. and resolution of the identity
`∫ x, ‖⟪f x, basis n⟫_ℂ‖ ^ 2 ∂μ = 1`, if `eigval n = ∫ x, a x * ‖⟪f x, basis n⟫_ℂ‖ ^ 2 ∂μ`
tends to `+∞`, then
`ENNReal.ofReal (rieszMean eigval lam) ≤ ∫⁻ x, ENNReal.ofReal (max 0 (lam - a x)) ∂μ`. -/
theorem ofReal_rieszMean_le_lintegral
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [MeasurableSpace H] [OpensMeasurableSpace H]
    (basis : HilbertBasis ℕ ℂ H)
    (f : X → H)
    (hf_meas : AEMeasurable f μ)
    (hf_norm : ∀ᵐ x ∂μ, ‖f x‖ = 1)
    (hf_res : ∀ n : ℕ, ∫ x, ‖⟪f x, basis n⟫_ℂ‖ ^ 2 ∂μ = 1)
    (a : X → ℝ)
    (ha_meas : AEMeasurable a μ)
    (ha_int : ∀ n : ℕ, Integrable (fun x ↦ a x * ‖⟪f x, basis n⟫_ℂ‖ ^ 2) μ)
    (eigval : ℕ → ℝ)
    (htend : Tendsto eigval atTop atTop)
    (heig_eq : ∀ n : ℕ, eigval n = ∫ x, a x * ‖⟪f x, basis n⟫_ℂ‖ ^ 2 ∂μ)
    (lam : ℝ) :
    ENNReal.ofReal (rieszMean eigval lam) ≤ ∫⁻ x, ENNReal.ofReal (max 0 (lam - a x)) ∂μ := by
  have hw_meas : ∀ n : ℕ, AEMeasurable (fun x ↦ ‖⟪f x, basis n⟫_ℂ‖ ^ 2) μ := by
    intro n
    have h1 : Continuous (fun u : H ↦ ‖(innerSL ℂ (basis n)) u‖ ^ 2) :=
      ((innerSL ℂ (basis n)).continuous.norm).pow 2
    have hcont : Continuous (fun u : H ↦ ‖⟪u, basis n⟫_ℂ‖ ^ 2) := by
      simpa only [innerSL_apply_apply, norm_inner_symm] using h1
    exact hcont.measurable.comp_aemeasurable hf_meas
  have hterm : ∀ n : ℕ, ENNReal.ofReal (max 0 (lam - eigval n)) ≤
      ∫⁻ x, ENNReal.ofReal (‖⟪f x, basis n⟫_ℂ‖ ^ 2) * ENNReal.ofReal (max 0 (lam - a x)) ∂μ := by
    intro n
    let wNN : X → ℝ≥0 := fun x ↦ (‖⟪f x, basis n⟫_ℂ‖ ^ 2).toNNReal
    have hwNN_meas : AEMeasurable wNN μ := (hw_meas n).real_toNNReal
    have hw_coe : ∀ x, (wNN x : ℝ≥0∞) = ENNReal.ofReal (‖⟪f x, basis n⟫_ℂ‖ ^ 2) :=
      fun _ ↦ rfl
    have hw_real : (fun x ↦ (wNN x : ℝ)) = fun x ↦ ‖⟪f x, basis n⟫_ℂ‖ ^ 2 := by
      funext x; exact Real.coe_toNNReal _ (sq_nonneg _)
    let ν : Measure X := μ.withDensity (fun x ↦ (wNN x : ℝ≥0∞))
    have hw_int : Integrable (fun x ↦ (wNN x : ℝ)) μ := by
      rw [hw_real]; exact integrable_of_integral_eq_one (hf_res n)
    have hprob : IsProbabilityMeasure ν := by
      refine ⟨?_⟩
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        lintegral_coe_eq_integral wNN hw_int, hw_real, hf_res n, ENNReal.ofReal_one]
    have ha_int_ν : Integrable a ν := by
      rw [integrable_withDensity_iff_integrable_smul₀ hwNN_meas]
      have hfun : (fun x ↦ wNN x • a x) = fun x ↦ a x * ‖⟪f x, basis n⟫_ℂ‖ ^ 2 := by
        funext x
        rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (sq_nonneg _), mul_comm]
      rw [hfun]
      exact ha_int n
    have ha_eq_ν : ∫ x, a x ∂ν = eigval n := by
      rw [integral_withDensity_eq_integral_smul₀ hwNN_meas, heig_eq n]
      congr 1; funext x
      rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (sq_nonneg _), mul_comm]
    have hdens : ∫⁻ x, ENNReal.ofReal (max 0 (lam - a x)) ∂ν =
        ∫⁻ x, ENNReal.ofReal (‖⟪f x, basis n⟫_ℂ‖ ^ 2) * ENNReal.ofReal (max 0 (lam - a x)) ∂μ := by
      dsimp only [ν]
      have hφ_meas : AEMeasurable (fun x ↦ ENNReal.ofReal (max 0 (lam - a x))) μ :=
        (aemeasurable_const.max (aemeasurable_const.sub ha_meas)).ennreal_ofReal
      rw [lintegral_withDensity_eq_lintegral_mul₀ hwNN_meas.coe_nnreal_ennreal hφ_meas]
      simp_rw [Pi.mul_apply, hw_coe]
    rw [← hdens]
    by_cases hgi : Integrable (fun x ↦ max 0 (lam - a x)) ν
    · have hcont : ContinuousOn (fun t : ℝ ↦ max 0 (lam - t)) Set.univ :=
        (continuous_const.max (continuous_const.sub continuous_id)).continuousOn
      have hjensen := (convexOn_max_zero_sub lam).map_integral_le hcont isClosed_univ
        (ae_of_all _ fun _ ↦ Set.mem_univ _) ha_int_ν hgi
      rw [ha_eq_ν] at hjensen
      refine (ENNReal.ofReal_le_ofReal hjensen).trans_eq ?_
      exact ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ fun _ ↦ le_max_left 0 _)
    · have ha_ν : AEMeasurable a ν := ha_meas.mono_ac (withDensity_absolutelyContinuous _ _)
      have hφ_ν : AEMeasurable (fun x ↦ max 0 (lam - a x)) ν :=
        aemeasurable_const.max (aemeasurable_const.sub ha_ν)
      have htop : ∫⁻ x, ENNReal.ofReal (max 0 (lam - a x)) ∂ν = ⊤ := by
        by_contra hne
        have hlt : ∫⁻ x, ‖max 0 (lam - a x)‖ₑ ∂ν < ∞ := by
          have heq : (fun x ↦ ‖max 0 (lam - a x)‖ₑ) =
              fun x ↦ ENNReal.ofReal (max 0 (lam - a x)) := by
            funext x; exact Real.eNorm_eq_ofReal (le_max_left 0 _)
          rw [heq]
          exact lt_top_iff_ne_top.mpr hne
        exact hgi ⟨hφ_ν.aestronglyMeasurable, hlt⟩
      rw [htop]
      exact le_top
  have hparseval : (fun x ↦ (∑' n : ℕ, ENNReal.ofReal (‖⟪f x, basis n⟫_ℂ‖ ^ 2)) *
      ENNReal.ofReal (max 0 (lam - a x))) =ᵐ[μ]
      fun x ↦ ENNReal.ofReal (max 0 (lam - a x)) := by
    filter_upwards [hf_norm] with x hfx
    have hterm_re : ∀ n : ℕ,
        Complex.reCLM (⟪f x, basis n⟫_ℂ * ⟪basis n, f x⟫_ℂ) = ‖⟪f x, basis n⟫_ℂ‖ ^ 2 := by
      intro n
      rw [← inner_conj_symm (basis n) (f x), Complex.reCLM_apply, Complex.mul_conj,
        Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have hsum : Summable (fun n : ℕ ↦ ‖⟪f x, basis n⟫_ℂ‖ ^ 2) := by
      simp_rw [← hterm_re]
      exact Complex.reCLM.summable (basis.summable_inner_mul_inner (f x) (f x))
    have htsum : ∑' n : ℕ, ENNReal.ofReal (‖⟪f x, basis n⟫_ℂ‖ ^ 2) = 1 := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum]
      simp_rw [← hterm_re]
      rw [← Complex.reCLM.map_tsum (basis.summable_inner_mul_inner (f x) (f x)),
        basis.tsum_inner_mul_inner (f x) (f x), Complex.reCLM_apply,
        inner_self_eq_norm_sq_to_K, hfx]
      norm_num
    rw [htsum, one_mul]
  calc
    ENNReal.ofReal (rieszMean eigval lam)
        = ∑' n : ℕ, ENNReal.ofReal (max 0 (lam - eigval n)) := by
          rw [rieszMean_def]
          exact ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ le_max_left 0 _)
            (summable_rieszMean_of_tendsto_atTop htend lam)
    _ ≤ ∑' n : ℕ, ∫⁻ x, ENNReal.ofReal (‖⟪f x, basis n⟫_ℂ‖ ^ 2) *
          ENNReal.ofReal (max 0 (lam - a x)) ∂μ :=
          tsum_le_tsum hterm
    _ = ∫⁻ x, ∑' n : ℕ, ENNReal.ofReal (‖⟪f x, basis n⟫_ℂ‖ ^ 2) *
          ENNReal.ofReal (max 0 (lam - a x)) ∂μ :=
          (lintegral_tsum fun n ↦
            (hw_meas n).ennreal_ofReal.mul
              (aemeasurable_const.max (aemeasurable_const.sub ha_meas)).ennreal_ofReal).symm
    _ = ∫⁻ x, (∑' n : ℕ, ENNReal.ofReal (‖⟪f x, basis n⟫_ℂ‖ ^ 2)) *
          ENNReal.ofReal (max 0 (lam - a x)) ∂μ := by
          refine lintegral_congr fun x ↦ ?_
          exact ENNReal.tsum_mul_right
    _ = ∫⁻ x, ENNReal.ofReal (max 0 (lam - a x)) ∂μ :=
          lintegral_congr_ae hparseval

/-- **Berezin–Lieb upper bound (Bochner integral form)**: under the hypotheses of
`ofReal_rieszMean_le_lintegral`, if `x ↦ max 0 (lam - a x)` is `μ`-integrable, then
`rieszMean eigval lam ≤ ∫ x, max 0 (lam - a x) ∂μ`. -/
theorem rieszMean_le_integral_max_zero_sub
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [MeasurableSpace H] [OpensMeasurableSpace H]
    (basis : HilbertBasis ℕ ℂ H)
    (f : X → H)
    (hf_meas : AEMeasurable f μ)
    (hf_norm : ∀ᵐ x ∂μ, ‖f x‖ = 1)
    (hf_res : ∀ n : ℕ, ∫ x, ‖⟪f x, basis n⟫_ℂ‖ ^ 2 ∂μ = 1)
    (a : X → ℝ)
    (ha_meas : AEMeasurable a μ)
    (ha_int : ∀ n : ℕ, Integrable (fun x ↦ a x * ‖⟪f x, basis n⟫_ℂ‖ ^ 2) μ)
    (eigval : ℕ → ℝ)
    (htend : Tendsto eigval atTop atTop)
    (heig_eq : ∀ n : ℕ, eigval n = ∫ x, a x * ‖⟪f x, basis n⟫_ℂ‖ ^ 2 ∂μ)
    (lam : ℝ)
    (hint : Integrable (fun x ↦ max 0 (lam - a x)) μ) :
    rieszMean eigval lam ≤ ∫ x, max 0 (lam - a x) ∂μ := by
  have hlin := ofReal_rieszMean_le_lintegral μ basis f hf_meas hf_norm hf_res a ha_meas ha_int
    eigval htend heig_eq lam
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ le_max_left 0 _)] at hlin
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ le_max_left 0 _)).1 hlin

end UpperBound

/-! ### Non-vacuity and sharpness witnesses on `ℓ²(ℕ, ℂ)` -/

section Witnesses

private lemma integrable_count_of_ne_finset_zero {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [Countable α] {g : α → ℝ} {s : Finset α}
    (hs : ∀ x ∉ s, g x = 0) : Integrable g Measure.count := by
  have hdirac :
      (Measure.count : Measure α) = Measure.sum fun i : α ↦ (1 : ℝ≥0∞) • Measure.dirac i := by
    simp [Measure.count]
  rw [hdirac, integrable_sum_dirac_iff (fun _ ↦ ENNReal.one_ne_top)]
  refine summable_of_ne_finset_zero (s := s) fun x hx ↦ ?_
  simp [hs x hx]

private lemma integral_count_eq_sum {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [Countable α] {g : α → ℝ} {s : Finset α}
    (hs : ∀ x ∉ s, g x = 0) : ∫ x, g x ∂Measure.count = ∑ x ∈ s, g x := by
  have hint : Integrable g Measure.count := integrable_count_of_ne_finset_zero hs
  rw [integral_countable hint, tsum_eq_sum (s := s)]
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [MeasureTheory.count_real_singleton, one_smul]
  · intro x hx
    simp [hs x hx]

private lemma norm_sq_inner_orthonormal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : ℕ → H) (hb : Orthonormal ℂ b) (x n : ℕ) :
    ‖⟪b x, b n⟫_ℂ‖ ^ 2 = if x = n then (1 : ℝ) else 0 := by
  by_cases hxn : x = n
  · subst hxn; simp [inner_self_eq_norm_sq_to_K, hb.1 x]
  · simp [hxn, hb.2 hxn]

/-- **Non-vacuity witness for the Berezin–Lieb upper and lower bounds on `ℓ²(ℕ, ℂ)`**:
on `(ℕ, Measure.count)` and `H = lp (fun _ : ℕ ↦ ℂ) 2` with the standard Hilbert basis,
`harmonicDiagOpComplex`, and `innerSL ℂ`, both `integral_max_zero_sub_re_le_rieszMean_clm` and
`rieszMean_le_integral_max_zero_sub` are jointly inhabited across all thresholds `lam : ℝ`, with
nontrivial positive Riesz mean `rieszMean eigval 2 = 1`. -/
theorem exists_coherentBounds_witness_lp_nat_complex :
    ∃ (basis : HilbertBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2))
      (eigval : ℕ → ℝ)
      (eigvec v f : ℕ → lp (fun _ : ℕ ↦ ℂ) 2)
      (a : ℕ → ℝ),
      (∀ n, 0 < eigval n) ∧
      Monotone eigval ∧
      Tendsto eigval atTop atTop ∧
      (∀ n, harmonicDiagOpComplex (eigvec n) = basis n) ∧
      (∀ (n : ℕ) (u : lp (fun _ : ℕ ↦ ℂ) 2),
        innerSL ℂ (eigvec n) u =
          (eigval n : ℂ) * ⟪harmonicDiagOpComplex (eigvec n), harmonicDiagOpComplex u⟫_ℂ) ∧
      (∀ x, ‖harmonicDiagOpComplex (v x)‖ = 1) ∧
      (∀ n, ∫ x, ‖⟪basis n, harmonicDiagOpComplex (v x)⟫_ℂ‖ ^ 2 ∂Measure.count = 1) ∧
      (∀ x, ‖f x‖ = 1) ∧
      (∀ n, ∫ x, ‖⟪f x, basis n⟫_ℂ‖ ^ 2 ∂Measure.count = 1) ∧
      (∀ n, Integrable (fun x ↦ a x * ‖⟪f x, basis n⟫_ℂ‖ ^ 2) Measure.count) ∧
      (∀ n, eigval n = ∫ x, a x * ‖⟪f x, basis n⟫_ℂ‖ ^ 2 ∂Measure.count) ∧
      (∀ lam : ℝ,
        Integrable (fun x ↦ max 0 (lam - (innerSL ℂ (v x) (v x)).re)) Measure.count ∧
        Integrable (fun x ↦ max 0 (lam - a x)) Measure.count ∧
        ∫ x, max 0 (lam - (innerSL ℂ (v x) (v x)).re) ∂Measure.count ≤ rieszMean eigval lam ∧
        rieszMean eigval lam ≤ ∫ x, max 0 (lam - a x) ∂Measure.count) ∧
      rieszMean eigval 2 = 1 := by
  let H := lp (fun _ : ℕ ↦ ℂ) 2
  let : MeasurableSpace H := borel H
  have : BorelSpace H := ⟨rfl⟩
  let basis : HilbertBasis ℕ ℂ H := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ H)
  have hbasis_eq : ∀ n : ℕ, basis n = lp.single 2 n (1 : ℂ) := fun n ↦
    (basis.repr_symm_single n).symm
  let eigval : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) ^ 2
  let eigvec : ℕ → H := fun n ↦ lp.single 2 n (((n : ℝ) + 1 : ℝ) : ℂ)
  let v : ℕ → H := eigvec
  let f : ℕ → H := fun x ↦ basis x
  let a : ℕ → ℝ := eigval
  have hpos : ∀ n, 0 < eigval n := fun n ↦ by positivity
  have hmono : Monotone eigval := fun m n hmn ↦ by
    dsimp only [eigval]
    have h1 : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by gcongr
    exact pow_le_pow_left₀ (by positivity) h1 2
  have htend : Tendsto eigval atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hJeq : ∀ n, harmonicDiagOpComplex (eigvec n) = basis n := by
    intro n; ext k
    rw [harmonicDiagOpComplex_apply, hbasis_eq n, lp.single_apply, lp.single_apply]
    by_cases hk : k = n
    · subst hk; simp only [Pi.single_eq_same]
      have hne : (((k : ℝ) + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      exact inv_mul_cancel₀ hne
    · simp [hk]
  have heig : ∀ (n : ℕ) (u : H), innerSL ℂ (eigvec n) u =
      (eigval n : ℂ) * ⟪harmonicDiagOpComplex (eigvec n), harmonicDiagOpComplex u⟫_ℂ := by
    intro n u
    rw [hJeq n, hbasis_eq n]
    change ⟪lp.single 2 n (((n : ℝ) + 1 : ℝ) : ℂ), u⟫_ℂ =
      ((((n : ℝ) + 1) ^ 2 : ℝ) : ℂ) * ⟪lp.single 2 n (1 : ℂ), harmonicDiagOpComplex u⟫_ℂ
    rw [lp.inner_single_left, lp.inner_single_left, harmonicDiagOpComplex_apply,
      RCLike.inner_apply, RCLike.inner_apply]
    rw [Complex.conj_ofReal, map_one, mul_one, mul_comm (u n)]
    push_cast
    have hne : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast (by positivity : (n : ℝ) + 1 ≠ 0)
    rw [sq, mul_assoc ((n : ℂ) + 1),
      ← mul_assoc ((n : ℂ) + 1) _ (u n), mul_inv_cancel₀ hne, one_mul]
  have hv_norm : ∀ x, ‖harmonicDiagOpComplex (v x)‖ = 1 := fun x ↦ by
    rw [hJeq x, hbasis_eq x, lp.norm_single (by norm_num), norm_one]
  have hf_norm : ∀ x, ‖f x‖ = 1 := fun x ↦ basis.orthonormal.1 x
  have hinner_sq := norm_sq_inner_orthonormal basis basis.orthonormal
  have hv_res :
      ∀ n : ℕ, ∫ x, ‖⟪basis n, harmonicDiagOpComplex (v x)⟫_ℂ‖ ^ 2 ∂Measure.count = 1 := by
    intro n
    have hsupp : ∀ x ∉ ({n} : Finset ℕ), ‖⟪basis n, harmonicDiagOpComplex (v x)⟫_ℂ‖ ^ 2 = 0 := by
      intro x hx
      rw [Finset.mem_singleton] at hx
      rw [hJeq x, norm_inner_symm, hinner_sq x n]
      simp [hx]
    rw [integral_count_eq_sum hsupp, Finset.sum_singleton, hJeq n, hinner_sq n n]
    simp
  have hf_res : ∀ n : ℕ, ∫ x, ‖⟪f x, basis n⟫_ℂ‖ ^ 2 ∂Measure.count = 1 := by
    intro n
    have hsupp : ∀ x ∉ ({n} : Finset ℕ), ‖⟪f x, basis n⟫_ℂ‖ ^ 2 = 0 := by
      intro x hx
      rw [Finset.mem_singleton] at hx
      dsimp only [f]
      rw [hinner_sq x n]
      simp [hx]
    rw [integral_count_eq_sum hsupp, Finset.sum_singleton]
    dsimp only [f]
    rw [hinner_sq n n]
    simp
  have ha_int : ∀ n : ℕ, Integrable (fun x ↦ a x * ‖⟪f x, basis n⟫_ℂ‖ ^ 2) Measure.count := by
    intro n
    refine integrable_count_of_ne_finset_zero (s := {n}) fun x hx ↦ ?_
    rw [Finset.mem_singleton] at hx
    dsimp only [f]
    rw [hinner_sq x n]
    simp [hx]
  have heig_eq : ∀ n : ℕ, eigval n = ∫ x, a x * ‖⟪f x, basis n⟫_ℂ‖ ^ 2 ∂Measure.count := by
    intro n
    have hsupp : ∀ x ∉ ({n} : Finset ℕ), a x * ‖⟪f x, basis n⟫_ℂ‖ ^ 2 = 0 := by
      intro x hx
      rw [Finset.mem_singleton] at hx
      dsimp only [f]
      rw [hinner_sq x n]
      simp [hx]
    rw [integral_count_eq_sum hsupp, Finset.sum_singleton]
    dsimp only [f]
    rw [hinner_sq n n]
    simp only [↓reduceIte, mul_one]
    rfl
  have hsymm : ∀ u w : H, innerSL ℂ w u = star (innerSL ℂ u w) :=
    fun u w ↦ (inner_conj_symm w u).symm
  have hnonneg : ∀ u : H, 0 ≤ (innerSL ℂ u u).re := fun u ↦ @inner_self_nonneg ℂ H _ _ _ u
  have hB_meas : AEMeasurable (fun x ↦ (innerSL ℂ (v x) (v x)).re) Measure.count :=
    (measurable_of_countable _).aemeasurable
  have hJ_meas : ∀ n : ℕ,
      AEMeasurable (fun x ↦ ‖⟪basis n, harmonicDiagOpComplex (v x)⟫_ℂ‖ ^ 2) Measure.count :=
    fun _ ↦ (measurable_of_countable _).aemeasurable
  have hsandwich : ∀ lam : ℝ,
      Integrable (fun x ↦ max 0 (lam - (innerSL ℂ (v x) (v x)).re)) Measure.count ∧
      Integrable (fun x ↦ max 0 (lam - a x)) Measure.count ∧
      ∫ x, max 0 (lam - (innerSL ℂ (v x) (v x)).re) ∂Measure.count ≤ rieszMean eigval lam ∧
      rieszMean eigval lam ≤ ∫ x, max 0 (lam - a x) ∂Measure.count := by
    intro lam
    have hint_lo := integrable_max_zero_sub_re Measure.count (innerSL ℂ).toLinearMap₁₂
      hsymm hnonneg basis eigval (fun n ↦ (hpos n).le) htend eigvec hJeq heig v
      hB_meas hJ_meas (ae_of_all _ hv_norm) hv_res lam
    have hlo := integral_max_zero_sub_re_le_rieszMean_clm Measure.count (innerSL ℂ)
      hsymm hnonneg basis eigval (fun n ↦ (hpos n).le) htend eigvec hJeq heig v
      (measurable_of_countable v).aemeasurable (ae_of_all _ hv_norm) hv_res lam
    have hint_hi : Integrable (fun x ↦ max 0 (lam - a x)) Measure.count := by
      refine integrable_count_of_ne_finset_zero
        (s := (finite_lt_of_tendsto_atTop htend lam).toFinset) fun x hx ↦ ?_
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_lt] at hx
      exact max_eq_left (sub_nonpos.mpr hx)
    have hhi := rieszMean_le_integral_max_zero_sub Measure.count basis f
      (measurable_of_countable f).aemeasurable (ae_of_all _ hf_norm) hf_res a
      (measurable_of_countable a).aemeasurable ha_int eigval htend heig_eq lam hint_hi
    exact ⟨hint_lo, hint_hi, hlo, hhi⟩
  refine ⟨basis, eigval, eigvec, v, f, a, hpos, hmono, htend, hJeq, heig, hv_norm, hv_res,
    hf_norm, hf_res, ha_int, heig_eq, hsandwich, ?_⟩
  have hsub : {n : ℕ | eigval n < 2} = ({0} : Finset ℕ) := by
    ext n
    simp only [Set.mem_ofPred_eq, Finset.coe_singleton, Set.mem_singleton_iff]
    rcases n with _ | k
    · simp [eigval]
    · simp only [eigval, Nat.add_eq_zero_iff, one_ne_zero, and_false, iff_false, not_lt]
      have hk : (2 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) + 1 := by
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) k]
      nlinarith
  rw [rieszMean_eq_sum_filter htend 2]
  have hfinset : (finite_lt_of_tendsto_atTop htend 2).toFinset = {0} := by
    ext n
    rw [Set.Finite.mem_toFinset, hsub]
    simp
  rw [hfinset, Finset.sum_singleton]
  norm_num [eigval]

/- **Sharpness witness for the normalization `‖f x‖ = 1` in the Berezin–Lieb upper bound**:
on `(ℕ, Measure.count)` and `H = lp (fun _ : ℕ ↦ ℂ) 2`, taking `f 0 = basis 0 + basis 1`
(so `‖f 0‖ = √2 ≠ 1`) and `f (x + 1) = basis (x + 2)` preserves measurability and the exact
resolution of the identity `∫ x, ‖⟪f x, basis n⟫_ℂ‖ ^ 2 ∂Measure.count = 1` for all `n`, yet
for `a 0 = 1`, `a (x + 1) = x + 3`, and `lam = 2` we have
`∫ x, max 0 (2 - a x) ∂Measure.count = 1 < 2 = rieszMean eigval 2`. -/
private theorem upperBound_normalization_sharpness_witness :
    ∃ (instM : MeasurableSpace (lp (fun _ : ℕ ↦ ℂ) 2)),
      @OpensMeasurableSpace (lp (fun _ : ℕ ↦ ℂ) 2) _ instM ∧
      ∃ (basis : HilbertBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2))
        (f : ℕ → lp (fun _ : ℕ ↦ ℂ) 2) (a eigval : ℕ → ℝ) (lam : ℝ),
        @AEMeasurable ℕ (lp (fun _ : ℕ ↦ ℂ) 2) instM _ f Measure.count ∧
        (∀ n : ℕ, ∫ x, ‖⟪f x, basis n⟫_ℂ‖ ^ 2 ∂Measure.count = 1) ∧
        AEMeasurable a Measure.count ∧
        (∀ n : ℕ, Integrable (fun x ↦ a x * ‖⟪f x, basis n⟫_ℂ‖ ^ 2) Measure.count) ∧
        Tendsto eigval atTop atTop ∧
        (∀ n : ℕ, eigval n = ∫ x, a x * ‖⟪f x, basis n⟫_ℂ‖ ^ 2 ∂Measure.count) ∧
        Integrable (fun x ↦ max 0 (lam - a x)) Measure.count ∧
        ¬ (∀ᵐ x ∂Measure.count, ‖f x‖ = 1) ∧
        ∫ x, max 0 (lam - a x) ∂Measure.count < rieszMean eigval lam := by
  let H := lp (fun _ : ℕ ↦ ℂ) 2
  let instM : MeasurableSpace H := borel H
  have instBorel : BorelSpace H := ⟨rfl⟩
  let basis : HilbertBasis ℕ ℂ H := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ H)
  let f : ℕ → H := fun x ↦ match x with
    | 0 => basis 0 + basis 1
    | k + 1 => basis (k + 2)
  let a : ℕ → ℝ := fun x ↦ match x with
    | 0 => 1
    | k + 1 => (k : ℝ) + 3
  let eigval : ℕ → ℝ := fun n ↦ match n with
    | 0 => 1
    | 1 => 1
    | k + 2 => (k : ℝ) + 3
  have hinner_sq := norm_sq_inner_orthonormal basis basis.orthonormal
  have hf_zero_inner : ∀ n : ℕ,
      ‖⟪f 0, basis n⟫_ℂ‖ ^ 2 = if n = 0 ∨ n = 1 then (1 : ℝ) else 0 := by
    intro n
    dsimp only [f]
    rw [inner_add_left]
    rcases n with _ | _ | k
    · simp [basis.orthonormal.1 0, basis.orthonormal.2 (by omega : (1 : ℕ) ≠ 0)]
    · simp [basis.orthonormal.2 (by omega : (0 : ℕ) ≠ 1), basis.orthonormal.1 1]
    · simp [basis.orthonormal.2 (by omega : (0 : ℕ) ≠ k + 2),
        basis.orthonormal.2 (by omega : (1 : ℕ) ≠ k + 2)]
  have hf_succ_inner : ∀ k n : ℕ,
      ‖⟪f (k + 1), basis n⟫_ℂ‖ ^ 2 = if n = k + 2 then (1 : ℝ) else 0 := by
    intro k n
    dsimp only [f]
    rw [hinner_sq (k + 2) n]
    congr 1
    exact propext eq_comm
  have hmul_int : ∀ (g : ℕ → ℝ) (n : ℕ),
      Integrable (fun x ↦ g x * ‖⟪f x, basis n⟫_ℂ‖ ^ 2) Measure.count ∧
      ∫ x, g x * ‖⟪f x, basis n⟫_ℂ‖ ^ 2 ∂Measure.count =
        g (match n with | 0 => 0 | 1 => 0 | k + 2 => k + 1) := by
    intro g n
    rcases n with _ | _ | k
    · have hsupp : ∀ x ∉ ({0} : Finset ℕ), g x * ‖⟪f x, basis 0⟫_ℂ‖ ^ 2 = 0 := by
        intro x hx; rw [Finset.mem_singleton] at hx
        rcases x with _ | k
        · exact absurd rfl hx
        · simp [hf_succ_inner]
      refine ⟨integrable_count_of_ne_finset_zero hsupp, ?_⟩
      rw [integral_count_eq_sum hsupp, Finset.sum_singleton, hf_zero_inner 0]
      simp
    · have hsupp : ∀ x ∉ ({0} : Finset ℕ), g x * ‖⟪f x, basis 1⟫_ℂ‖ ^ 2 = 0 := by
        intro x hx; rw [Finset.mem_singleton] at hx
        rcases x with _ | k
        · exact absurd rfl hx
        · simp [hf_succ_inner]
      refine ⟨integrable_count_of_ne_finset_zero hsupp, ?_⟩
      rw [integral_count_eq_sum hsupp, Finset.sum_singleton, hf_zero_inner 1]
      simp
    · have hsupp : ∀ x ∉ ({k + 1} : Finset ℕ), g x * ‖⟪f x, basis (k + 2)⟫_ℂ‖ ^ 2 = 0 := by
        intro x hx; rw [Finset.mem_singleton] at hx
        rcases x with _ | m
        · simp [hf_zero_inner]
        · have hm : k ≠ m := by omega
          rw [hf_succ_inner m (k + 2)]
          simp [hm]
      refine ⟨integrable_count_of_ne_finset_zero hsupp, ?_⟩
      rw [integral_count_eq_sum hsupp, Finset.sum_singleton, hf_succ_inner k (k + 2)]
      simp
  have hf_res : ∀ n : ℕ, ∫ x, ‖⟪f x, basis n⟫_ℂ‖ ^ 2 ∂Measure.count = 1 := fun n ↦ by
    simpa only [one_mul] using (hmul_int (fun _ ↦ 1) n).2
  have ha_int : ∀ n : ℕ, Integrable (fun x ↦ a x * ‖⟪f x, basis n⟫_ℂ‖ ^ 2) Measure.count :=
    fun n ↦ (hmul_int a n).1
  have heig_eq : ∀ n : ℕ, eigval n = ∫ x, a x * ‖⟪f x, basis n⟫_ℂ‖ ^ 2 ∂Measure.count := by
    intro n
    rw [(hmul_int a n).2]
    rcases n with _ | _ | k <;> rfl
  have htend : Tendsto eigval atTop atTop := by
    refine tendsto_atTop_atTop.2 fun b ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_ge b
    refine ⟨N + 2, fun n hn ↦ ?_⟩
    rcases n with _ | _ | k
    · omega
    · omega
    · have hk : N ≤ k := by omega
      have hkR : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      dsimp only [eigval]
      linarith
  have hint2 : Integrable (fun x ↦ max 0 ((2 : ℝ) - a x)) Measure.count := by
    refine integrable_count_of_ne_finset_zero (s := {0}) fun x hx ↦ ?_
    rw [Finset.mem_singleton] at hx
    rcases x with _ | k
    · exact absurd rfl hx
    · dsimp only [a]
      exact max_eq_left (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hnot_norm : ¬ (∀ᵐ x ∂Measure.count, ‖f x‖ = 1) := by
    rw [Measure.ae_count_iff]
    intro hall
    have h0 := hall 0
    have hsq : ‖f 0‖ ^ 2 = 1 := by rw [h0, one_pow]
    have hcalc : ‖f 0‖ ^ 2 = 2 := by
      rw [@norm_sq_eq_re_inner ℂ]
      dsimp only [f]
      rw [inner_add_left, inner_add_right, inner_add_right,
        basis.orthonormal.2 (by omega : (0 : ℕ) ≠ 1),
        basis.orthonormal.2 (by omega : (1 : ℕ) ≠ 0),
        inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
        basis.orthonormal.1 0, basis.orthonormal.1 1]
      norm_num
    linarith
  have hint_val : ∫ x, max 0 ((2 : ℝ) - a x) ∂Measure.count = 1 := by
    have hsupp : ∀ x ∉ ({0} : Finset ℕ), max 0 ((2 : ℝ) - a x) = 0 := by
      intro x hx
      rw [Finset.mem_singleton] at hx
      rcases x with _ | k
      · exact absurd rfl hx
      · dsimp only [a]
        exact max_eq_left (by linarith [Nat.cast_nonneg (α := ℝ) k])
    rw [integral_count_eq_sum hsupp, Finset.sum_singleton]
    norm_num [a]
  have hrm_val : rieszMean eigval 2 = 2 := by
    have hsub : {n : ℕ | eigval n < 2} = ({0, 1} : Finset ℕ) := by
      ext n
      simp only [Set.mem_ofPred_eq, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      rcases n with _ | _ | k
      · simp [eigval]
      · simp [eigval]
      · simp only [eigval, Nat.add_eq_zero_iff, and_false,
          Nat.reduceEqDiff, or_false, iff_false, not_lt]
        linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [rieszMean_eq_sum_filter htend 2]
    have hfinset : (finite_lt_of_tendsto_atTop htend 2).toFinset = {0, 1} := by
      ext n
      rw [Set.Finite.mem_toFinset, hsub]
      simp
    rw [hfinset, Finset.sum_pair (by omega : (0 : ℕ) ≠ 1)]
    norm_num [eigval]
  have hf_aemeas : @AEMeasurable ℕ H instM _ f Measure.count := by
    let : MeasurableSpace H := instM
    exact (measurable_of_countable f).aemeasurable
  refine ⟨instM, inferInstance, basis, f, a, eigval, 2, hf_aemeas, hf_res,
    (measurable_of_countable a).aemeasurable, ha_int, htend, heig_eq, hint2, hnot_norm, ?_⟩
  linarith

end Witnesses

end PaperLib.BerezinLieb
