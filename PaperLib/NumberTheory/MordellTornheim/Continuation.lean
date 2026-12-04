module

public import PaperLib.NumberTheory.MordellTornheim.MellinBarnes
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
public import Mathlib.RingTheory.Binomial

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.SpecialFunctions.Gamma.Order

/-!
# Desingularized Mellin--Barnes Gluing, Global Continuation, and Evaluation at `s₃ = 0`

Establishes the cancellation of apparent poles along `s₂ = 1, ..., M` via `dslope`
desingularization, contour-shift gluing across `(M, η)`, global holomorphy of
`MultipleZeta.mordellTornheimZeta` on `ℂ³ \ S_MT`, and evaluation at `s₃ = 0` (with sharpness
witness at `(0, 2, 0)`).

## Main declarations

* `MultipleZeta.mordellTornheimMBRaw`, `MultipleZeta.mordellTornheimMB`: raw and
  `dslope`-desingularized Mellin--Barnes continuation pieces on `D_{M, η} \ S_MT`.
* `MultipleZeta.differentiableOn_mordellTornheimMB`: joint holomorphy of
  `mordellTornheimMB M η` on `D_{M, η} \ S_MT`.
* `MultipleZeta.mordellTornheimZeta`: global continuation `ζ_MT : ℂ³ → ℂ`.
* `MultipleZeta.mordellTornheimZeta_of_mem_singularSet`,
  `MultipleZeta.mordellTornheimZeta_eq_mb`,
  `MultipleZeta.differentiableOn_mordellTornheimZeta`,
  `MultipleZeta.mordellTornheimZeta_eq_mellinBarnes`,
  `MultipleZeta.mordellTornheimZeta_zero_right`,
  `MultipleZeta.mordellTornheimZeta_zero_right_counterexample`: singular vanishing, local MB
  agreement, global holomorphy on `ℂ³ \ S_MT`, Mellin--Barnes representation, and evaluation at
  `s₃ = 0` (with sharpness witness at `(0, 2, 0)`).
-/

@[expose] public section

open Complex Filter MeasureTheory Metric Set Topology
open scoped Real

namespace MultipleZeta

/-! ### Desingularization Along `s₂ = 1, ..., M` -/

section Desingularization

/-- Matsumoto's raw Mellin--Barnes continuation formula on `D_{M, η}` away from the apparent
positive-integer planes `s₂ = 1, ..., M`. -/
noncomputable def mordellTornheimMBRaw (M : ℕ) (η : ℝ) (s₁ s₂ s₃ : ℂ) : ℂ :=
  (Complex.Gamma (s₂ + s₃ - 1) * Complex.Gamma (1 - s₂) / Complex.Gamma s₃) *
      riemannZeta (s₁ + s₂ + s₃ - 1) +
    (∑ k ∈ Finset.range M,
      Ring.choose (-s₃) k * riemannZeta (s₁ + s₃ + k) * riemannZeta (s₂ - k)) +
    (Complex.Gamma s₃)⁻¹ * mordellTornheimMBIntegral s₁ s₂ s₃ ((M : ℝ) - η)

/-- Unfolding identity for `MultipleZeta.mordellTornheimMBRaw`. -/
theorem mordellTornheimMBRaw_def (M : ℕ) (η : ℝ) (s₁ s₂ s₃ : ℂ) :
    mordellTornheimMBRaw M η s₁ s₂ s₃ =
      (Complex.Gamma (s₂ + s₃ - 1) * Complex.Gamma (1 - s₂) / Complex.Gamma s₃) *
          riemannZeta (s₁ + s₂ + s₃ - 1) +
        (∑ k ∈ Finset.range M,
          Ring.choose (-s₃) k * riemannZeta (s₁ + s₃ + k) * riemannZeta (s₂ - k)) +
        (Complex.Gamma s₃)⁻¹ * mordellTornheimMBIntegral s₁ s₂ s₃ ((M : ℝ) - η) := rfl

private lemma gamma_neg_nat_sub (k : ℕ) {w : ℂ} (hw0 : w ≠ 0)
    (hwj : ∀ j ∈ Finset.Icc 1 k, (j : ℂ) + w ≠ 0) :
    Complex.Gamma (-(k : ℂ) - w) =
      -((-1 : ℂ) ^ k * Complex.Gamma (1 - w) / ∏ j ∈ Finset.Icc 1 k, ((j : ℂ) + w)) / w := by
  induction k with
  | zero =>
    have h1 : Complex.Gamma (1 - w) = (-w) * Complex.Gamma (-w) := by
      simpa [sub_eq_add_neg, add_comm] using Complex.Gamma_add_one (-w) (neg_ne_zero.mpr hw0)
    simp only [Nat.cast_zero, neg_zero, zero_sub, pow_zero, one_mul,
      Finset.Icc_eq_empty_of_lt Nat.one_pos, Finset.prod_empty, div_one]
    rw [h1]; field_simp [hw0]
  | succ k ih =>
    have hkn : ((k + 1 : ℕ) : ℂ) + w ≠ 0 := hwj (k + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    have hstep : Complex.Gamma (-(k : ℂ) - w) =
        (-((k + 1 : ℕ) : ℂ) - w) * Complex.Gamma (-((k + 1 : ℕ) : ℂ) - w) := by
      have hga := Complex.Gamma_add_one (-((k + 1 : ℕ) : ℂ) - w)
        fun h ↦ hkn (by linear_combination -h)
      rwa [show -((k + 1 : ℕ) : ℂ) - w + 1 = -(k : ℂ) - w by push_cast; ring] at hga
    have hih := ih fun j hj ↦ hwj j (Finset.Icc_subset_Icc_right (Nat.le_succ k) hj)
    have hprod : ∏ j ∈ Finset.Icc 1 (k + 1), ((j : ℂ) + w) =
        (((k + 1 : ℕ) : ℂ) + w) * ∏ j ∈ Finset.Icc 1 k, ((j : ℂ) + w) := by
      have hsub : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsub, Finset.prod_insert (by simp)]
    have hprod_ne : (∏ j ∈ Finset.Icc 1 k, ((j : ℂ) + w)) ≠ 0 := Finset.prod_ne_zero_iff.mpr
      fun j hj ↦ hwj j (Finset.Icc_subset_Icc_right (Nat.le_succ k) hj)
    rw [hih, mul_comm (-((k + 1 : ℕ) : ℂ) - w)] at hstep
    have heq : -((k + 1 : ℕ) : ℂ) - w = -(((k + 1 : ℕ) : ℂ) + w) := by ring
    rw [heq] at hstep
    have hdiv : Complex.Gamma (-((k + 1 : ℕ) : ℂ) - w) =
        (-((-1 : ℂ) ^ k * Complex.Gamma (1 - w) / ∏ j ∈ Finset.Icc 1 k, ((j : ℂ) + w)) / w) /
          (-(((k + 1 : ℕ) : ℂ) + w)) := by
      rw [heq]; exact eq_div_of_mul_eq (neg_ne_zero.mpr hkn) hstep.symm
    rw [hdiv, hprod, pow_succ]; field_simp [hw0, hkn, hprod_ne]

private lemma neg_one_pow_mul_Gamma_add_nat_div (k : ℕ) (s : ℂ) (hs : ∀ l : ℕ, s + k ≠ -(l : ℂ)) :
    (-1 : ℂ) ^ k * Complex.Gamma (s + k) * (Complex.Gamma s)⁻¹ / (k.factorial : ℂ) =
      Ring.choose (-s) k := by
  have hk0 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hdesc : ∀ m : ℕ, (descPochhammer ℤ m).smeval (-s) =
      (-1 : ℂ) ^ m * ∏ j ∈ Finset.range m, (s + j) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [descPochhammer_succ_right, Polynomial.smeval_mul, ih, Finset.prod_range_succ, pow_succ,
        Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast]
      simp only [npow_one, npow_zero, nsmul_one]; ring
  rw [Ring.choose_eq_smul, hdesc k, smul_eq_mul]
  by_cases hpole : ∃ n : ℕ, s = -(n : ℂ)
  · obtain ⟨n, rfl⟩ := hpole
    have hnk : n < k := by
      by_contra h; refine hs (n - k) ?_
      rw [show ((n - k : ℕ) : ℂ) = (n : ℂ) - k from Nat.cast_sub (not_lt.mp h)]; ring
    have hprod0 : (∏ j ∈ Finset.range k, (-(n : ℂ) + j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.mpr hnk) (by simp)
    simp [hprod0, Complex.Gamma_neg_nat_eq_zero]
  · push Not at hpole; have hs_ne : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero hpole
    have hgamma_prod : ∀ m : ℕ,
        Complex.Gamma (s + m) = (∏ j ∈ Finset.range m, (s + j)) * Complex.Gamma s := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.cast_succ, ← add_assoc, Complex.Gamma_add_one _
          (fun h ↦ hpole m (by linear_combination h)), ih, Finset.prod_range_succ]; ring
    rw [hgamma_prod k]; field_simp [hk0, hs_ne]

private lemma differentiable_ringChoose_neg (k : ℕ) :
    Differentiable ℂ (fun s : ℂ ↦ Ring.choose (-s) k) := by
  have heq : (fun s : ℂ ↦ Ring.choose (-s) k) =
      fun s ↦ (k.factorial : ℂ)⁻¹ * ((-1 : ℂ) ^ k * ∏ j ∈ Finset.range k, (s + (j : ℂ))) := by
    ext s
    have hdesc : ∀ m : ℕ, (descPochhammer ℤ m).smeval (-s) =
        (-1 : ℂ) ^ m * ∏ j ∈ Finset.range m, (s + (j : ℂ)) := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [descPochhammer_succ_right, Polynomial.smeval_mul, ih, Finset.prod_range_succ, pow_succ,
          Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast]
        simp only [npow_one, npow_zero, nsmul_one]; ring
    rw [Ring.choose_eq_smul, hdesc k, smul_eq_mul]
  rw [heq]
  have hprod_diff : ∀ t : Finset ℕ, Differentiable ℂ (fun s : ℂ ↦ ∏ j ∈ t, (s + (j : ℂ))) := by
    intro t
    induction t using Finset.induction with
    | empty => simp [differentiable_const]
    | @insert a t ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact (differentiable_id.add (differentiable_const _)).mul ih
  exact ((hprod_diff (Finset.range k)).const_mul _).const_mul _

private noncomputable def mbCoeff (k₀ : ℕ) (s₁ w s₃ : ℂ) : ℂ :=
  (-1 : ℂ) ^ k₀ * Complex.Gamma (s₃ + k₀ + w) * Complex.Gamma (1 - w) *
    (Complex.Gamma s₃)⁻¹ * (∏ j ∈ Finset.Icc 1 k₀, ((j : ℂ) + w))⁻¹ *
    riemannZeta (s₁ + s₃ + k₀ + w)

private lemma mbCoeff_zero (k₀ : ℕ) (s₁ s₃ : ℂ) (hs : ∀ l : ℕ, s₃ + k₀ ≠ -(l : ℂ)) :
    mbCoeff k₀ s₁ 0 s₃ = Ring.choose (-s₃) k₀ * riemannZeta (s₁ + s₃ + k₀) := by
  have hprod_nat : ∀ n : ℕ, (∏ j ∈ Finset.Icc 1 n, j) = n.factorial := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      have hsub : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsub, Finset.prod_insert (by simp), ih, Nat.factorial_succ]
  have hprod : (∏ j ∈ Finset.Icc 1 k₀, ((j : ℂ) + 0)) = (k₀.factorial : ℂ) := by
    simp only [add_zero]; rw [← Nat.cast_prod, hprod_nat]
  dsimp [mbCoeff]
  rw [add_zero, sub_zero, Complex.Gamma_one, mul_one, add_zero, hprod,
    ← neg_one_pow_mul_Gamma_add_nat_div k₀ s₃ hs]
  ring

private lemma mbCoeff_ne_zero (k₀ : ℕ) (s₁ w s₃ : ℂ) (hw0 : w ≠ 0)
    (hwj : ∀ j ∈ Finset.Icc 1 k₀, (j : ℂ) + w ≠ 0) (hs : ∀ l : ℕ, s₃ + k₀ ≠ -(l : ℂ)) :
    let s₂ := (k₀ : ℂ) + 1 + w
    (Complex.Gamma (s₂ + s₃ - 1) * Complex.Gamma (1 - s₂) / Complex.Gamma s₃) *
        riemannZeta (s₁ + s₂ + s₃ - 1) +
      Ring.choose (-s₃) k₀ * riemannZeta (s₁ + s₃ + k₀) * riemannZeta (s₂ - k₀) =
      -dslope (fun u ↦ mbCoeff k₀ s₁ u s₃) 0 w + mbCoeff k₀ s₁ 0 s₃ * riemannZeta₀ (1 + w) := by
  intro s₂
  have hz : riemannZeta (1 + w) = w⁻¹ + riemannZeta₀ (1 + w) := by
    simpa [sub_eq_add_neg, add_comm] using
      riemannZeta_eq_inv_sub_add (s := 1 + w) (by simpa using hw0)
  have hd : dslope (fun u ↦ mbCoeff k₀ s₁ u s₃) 0 w =
      w⁻¹ * (mbCoeff k₀ s₁ w s₃ - mbCoeff k₀ s₁ 0 s₃) := by
    rw [dslope_of_ne _ hw0, slope_def_field, sub_zero, div_eq_inv_mul]
  rw [show s₂ + s₃ - 1 = s₃ + k₀ + w by dsimp [s₂]; ring,
    show 1 - s₂ = -(k₀ : ℂ) - w by dsimp [s₂]; ring,
    show s₁ + s₂ + s₃ - 1 = s₁ + s₃ + k₀ + w by dsimp [s₂]; ring,
    show s₂ - k₀ = 1 + w by dsimp [s₂]; ring,
    gamma_neg_nat_sub k₀ hw0 hwj, hz, hd, mbCoeff_zero k₀ s₁ s₃ hs]
  dsimp [mbCoeff]; ring

private lemma analyticOnNhd_dslope_zero_param {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [FiniteDimensional ℂ V] {H : V × ℂ → ℂ} {U : Set V} (hU : IsOpen U)
    {r : ℝ} (hr : 0 < r) (hH : AnalyticOnNhd ℂ H (U ×ˢ ball 0 r)) :
    AnalyticOnNhd ℂ (fun pw : V × ℂ ↦ dslope (fun u ↦ H (pw.1, u)) 0 pw.2)
      (U ×ˢ ball 0 (r / 2)) := by
  let G : V × ℂ → ℂ := fun pw ↦
    (2 * Real.pi * Complex.I)⁻¹ * ∮ ζ in C(0, r / 2), ((ζ - pw.2)⁻¹ * ζ⁻¹) * H (pw.1, ζ)
  have hG_an : AnalyticOnNhd ℂ G (U ×ˢ ball 0 (r / 2)) := by
    refine analyticOnNhd_const.mul (TauCeti.analyticOnNhd_circleIntegral
      (f := fun pζ : (V × ℂ) × ℂ ↦ ((pζ.2 - pζ.1.2)⁻¹ * pζ.2⁻¹) * H (pζ.1.1, pζ.2))
      fun pζ hpζ ↦ ?_)
    have hζ_norm : ‖pζ.2‖ = r / 2 := by
      simpa [abs_of_pos (half_pos hr)] using mem_sphere_zero_iff_norm.mp hpζ.2
    have hζ_ne : pζ.2 ≠ 0 := norm_pos_iff.mp (by rw [hζ_norm]; positivity)
    have hw_norm : ‖pζ.1.2‖ < r / 2 := by simpa using hpζ.1.2
    have hsub_ne : pζ.2 - pζ.1.2 ≠ 0 := sub_ne_zero.mpr fun h ↦ by linarith [congrArg norm h]
    have hH_at := hH (pζ.1.1, pζ.2) ⟨hpζ.1.1, by simpa [hζ_norm] using half_lt_self hr⟩
    exact (((analyticAt_snd.sub (analyticAt_snd.comp analyticAt_fst)).inv hsub_ne).mul
      (analyticAt_snd.inv hζ_ne)).mul
      (hH_at.comp_of_eq ((analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd) rfl)
  have hG_eq : EqOn G (fun pw : V × ℂ ↦ dslope (fun u ↦ H (pw.1, u)) 0 pw.2)
      (U ×ˢ ball 0 (r / 2)) := fun ⟨p, w⟩ ⟨hpU, hw⟩ ↦ by
    have hH_slice : AnalyticOnNhd ℂ (fun u ↦ H (p, u)) (ball 0 r) := fun u hu ↦
      (hH (p, u) ⟨hpU, hu⟩).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
    have hcont : ContinuousOn (fun v ↦ H (p, v)) (closedBall 0 (r / 2)) :=
      hH_slice.continuousOn.mono (closedBall_subset_ball (half_lt_self hr))
    have hG_eq_ne : ∀ u ∈ ball (0 : ℂ) (r / 2), u ≠ 0 →
        G (p, u) = dslope (fun v ↦ H (p, v)) 0 u := fun u hu hu0 ↦ by
      have hu_lt : ‖u‖ < r / 2 := by simpa using hu
      have hdiff_off : ∀ v ∈ ball (0 : ℂ) |r / 2| \ ∅,
          DifferentiableAt ℂ (fun v ↦ H (p, v)) v := fun v hv ↦
        (hH_slice v (ball_subset_ball (by rw [abs_of_pos (half_pos hr)]; linarith) hv.1
          )).differentiableAt
      have hcont_abs : ContinuousOn (fun v ↦ H (p, v)) (closedBall 0 |r / 2|) := by
        rwa [abs_of_pos (half_pos hr)]
      have hC_u := Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
        countable_empty (by simpa [abs_of_pos (half_pos hr)] using hu_lt : u ∈ ball 0 |r / 2|)
        hcont_abs hdiff_off
      have hC_0 := Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
        countable_empty
        (by simpa [abs_of_pos (half_pos hr)] using half_pos hr : (0 : ℂ) ∈ ball 0 |r / 2|)
        hcont_abs hdiff_off
      rw [abs_of_pos (half_pos hr)] at hC_u hC_0
      have hzn_of : ∀ ζ ∈ sphere (0 : ℂ) (r / 2), ‖ζ‖ = r / 2 := fun ζ hζ ↦ by
        simpa [abs_of_pos (half_pos hr)] using mem_sphere_zero_iff_norm.mp hζ
      have hint1 : CircleIntegrable (fun ζ ↦ (ζ - u)⁻¹ * H (p, ζ)) 0 (r / 2) :=
        ContinuousOn.circleIntegrable (half_pos hr).le <|
          (((continuousOn_id.sub continuousOn_const).inv₀ fun ζ hζ ↦ sub_ne_zero.mpr fun h ↦ by
            have hζu : ζ = u := h; linarith [hzn_of ζ hζ, congrArg norm hζu]).mul
            (hcont.mono sphere_subset_closedBall))
      have hint2 : CircleIntegrable (fun ζ ↦ ζ⁻¹ * H (p, ζ)) 0 (r / 2) :=
        ContinuousOn.circleIntegrable (half_pos hr).le <|
          ((continuousOn_id.inv₀ fun ζ hζ ↦ norm_pos_iff.mp <| by
            rw [show (id ζ : ℂ) = ζ from rfl, hzn_of ζ hζ]; exact half_pos hr).mul
            (hcont.mono sphere_subset_closedBall))
      have hcongr : EqOn (fun ζ ↦ ((ζ - u)⁻¹ * ζ⁻¹) * H (p, ζ))
          (fun ζ ↦ u⁻¹ * ((ζ - u)⁻¹ * H (p, ζ) - ζ⁻¹ * H (p, ζ))) (sphere 0 (r / 2)) :=
        fun ζ hζ ↦ by
          have hζ0 : ζ ≠ 0 := norm_pos_iff.mp (by rw [hzn_of ζ hζ]; positivity)
          have hζu : ζ - u ≠ 0 := sub_ne_zero.mpr fun h ↦ by linarith [hzn_of ζ hζ, congrArg norm h]
          field_simp [hu0, hζ0, hζu]; ring
      have hpi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
      dsimp [G]
      rw [circleIntegral.integral_congr (half_pos hr).le hcongr, circleIntegral.integral_const_mul,
        circleIntegral.integral_sub hint1 hint2]
      simp only [smul_eq_mul, sub_zero] at hC_u hC_0
      rw [hC_u, hC_0, dslope_of_ne _ hu0, slope_def_field, sub_zero, div_eq_inv_mul]
      field_simp [hpi_ne, hu0]
    rcases eq_or_ne w 0 with rfl | hw0
    · have hG_lim : Tendsto (fun u ↦ G (p, u)) (𝓝[≠] (0 : ℂ)) (𝓝 (G (p, 0))) :=
        ((hG_an (p, 0) ⟨hpU, mem_ball_self (half_pos hr)⟩).continuousAt.comp_of_eq
          (continuousAt_const.prodMk continuousAt_id) rfl).tendsto.mono_left nhdsWithin_le_nhds
      have hd_lim : Tendsto (fun u ↦ dslope (fun v ↦ H (p, v)) 0 u) (𝓝[≠] (0 : ℂ))
          (𝓝 (dslope (fun v ↦ H (p, v)) 0 0)) :=
        (continuousAt_dslope_same.mpr
          (hH_slice 0 (mem_ball_self hr)).differentiableAt).tendsto.mono_left nhdsWithin_le_nhds
      have hev : (fun u ↦ G (p, u)) =ᶠ[𝓝[≠] (0 : ℂ)] fun u ↦ dslope (fun v ↦ H (p, v)) 0 u := by
        filter_upwards [inter_mem_nhdsWithin ({(0 : ℂ)}ᶜ) (ball_mem_nhds 0 (half_pos hr))] with u hu
        exact hG_eq_ne u hu.2 hu.1
      exact tendsto_nhds_unique (hG_lim.congr' hev) hd_lim
    · exact hG_eq_ne w hw hw0
  exact hG_an.congr (hU.prod isOpen_ball) hG_eq

private lemma mbCoeff_analyticOnNhd {M k₀ : ℕ} {η : ℝ} (_hk₀ : k₀ < M) {s₁₀ s₃₀ : ℂ}
    (hs : (s₁₀, (k₀ + 1 : ℂ), s₃₀) ∈ mordellTornheimMBDomain M η \ mordellTornheimSingularSet) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 2 ∧
      AnalyticOnNhd ℂ (fun p : (ℂ × ℂ) × ℂ ↦ mbCoeff k₀ p.1.1 p.2 p.1.2)
        (ball (s₁₀, s₃₀) r ×ˢ ball 0 r) ∧
      ∀ s₃ ∈ ball s₃₀ r, ∀ l : ℕ, s₃ + k₀ ≠ -(l : ℂ) := by
  have hs_sing := hs.2; simp only [mem_mordellTornheimSingularSet_iff] at hs_sing
  push Not at hs_sing
  have h1 : ∀ l : ℕ, s₃₀ + k₀ + 0 ≠ -(l : ℂ) := fun l hl ↦ hs_sing.2.2 l (by linear_combination hl)
  have h2 : ∀ l : ℕ, (1 : ℂ) - 0 ≠ -(l : ℂ) := fun l hl ↦ by
    have hre := congrArg Complex.re hl; simp only [one_re, sub_zero, neg_re, natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) l]
  have h3 : s₁₀ + s₃₀ + k₀ + 0 ≠ 1 := fun h ↦ hs_sing.1 (by linear_combination h)
  have ha1 : AnalyticAt ℂ (fun p : (ℂ × ℂ) × ℂ ↦ Complex.Gamma (p.1.2 + k₀ + p.2))
      ((s₁₀, s₃₀), 0) := (Complex.analyticAt_Gamma h1).comp_of_eq
    (((analyticAt_snd.comp analyticAt_fst).add analyticAt_const).add analyticAt_snd) rfl
  have ha2 : AnalyticAt ℂ (fun p : (ℂ × ℂ) × ℂ ↦ Complex.Gamma (1 - p.2)) ((s₁₀, s₃₀), 0) :=
    (Complex.analyticAt_Gamma h2).comp_of_eq (analyticAt_const.sub analyticAt_snd) rfl
  have ha3 : AnalyticAt ℂ (fun p : (ℂ × ℂ) × ℂ ↦ (Complex.Gamma p.1.2)⁻¹) ((s₁₀, s₃₀), 0) :=
    (Complex.differentiable_one_div_Gamma.analyticAt s₃₀).comp_of_eq
      (analyticAt_snd.comp analyticAt_fst) rfl
  have ha4 : AnalyticAt ℂ (fun p : (ℂ × ℂ) × ℂ ↦
      (∏ j ∈ Finset.Icc 1 k₀, ((j : ℂ) + p.2))⁻¹) ((s₁₀, s₃₀), 0) :=
    (Finset.analyticAt_fun_prod (Finset.Icc 1 k₀) fun j _ ↦
      analyticAt_const.add analyticAt_snd).inv
      (Finset.prod_ne_zero_iff.mpr fun j hj ↦ by
        simp only [add_zero, Nat.cast_ne_zero]; exact Nat.ne_of_gt (Finset.mem_Icc.mp hj).1)
  have ha5 : AnalyticAt ℂ (fun p : (ℂ × ℂ) × ℂ ↦ riemannZeta (p.1.1 + p.1.2 + k₀ + p.2))
      ((s₁₀, s₃₀), 0) := (analyticOn_riemannZeta _ h3).comp_of_eq
    ((((analyticAt_fst.comp analyticAt_fst).add (analyticAt_snd.comp analyticAt_fst)).add
      analyticAt_const).add analyticAt_snd) rfl
  have hat : AnalyticAt ℂ (fun p : (ℂ × ℂ) × ℂ ↦ mbCoeff k₀ p.1.1 p.2 p.1.2) ((s₁₀, s₃₀), 0) :=
    ((((analyticAt_const.mul ha1).mul ha2).mul ha3).mul ha4).mul ha5
  obtain ⟨ε, hε0, hε⟩ := Metric.eventually_nhds_iff.mp hat.eventually_analyticAt
  let N : ℕ := Nat.ceil ‖s₃₀ + k₀‖ + 2
  have hopen_pole : IsOpen (⋂ l ∈ Finset.range N, {s₃ : ℂ | s₃ + k₀ ≠ -(l : ℂ)}) :=
    isOpen_biInter_finset fun l _ ↦ isOpen_ne.preimage (continuous_id.add continuous_const)
  have hs₃_in : s₃₀ ∈ ⋂ l ∈ Finset.range N, {s₃ : ℂ | s₃ + k₀ ≠ -(l : ℂ)} :=
    mem_iInter₂.mpr fun l _ hl ↦ h1 l (by linear_combination hl)
  obtain ⟨ρ, hρ0, hρ⟩ := Metric.isOpen_iff.mp hopen_pole s₃₀ hs₃_in
  refine ⟨min (min (ε / 2) (1 / 2)) (min ρ (1 / 2)),
    lt_min (lt_min (half_pos hε0) (by norm_num)) (lt_min hρ0 (by norm_num)),
    (min_le_left _ _).trans (min_le_right _ _), fun p hp ↦ hε ?_, fun s₃ hs₃ l hl ↦ ?_⟩
  · rw [Prod.dist_eq]
    exact (max_lt (lt_of_lt_of_le (mem_ball.mp hp.1) ((min_le_left _ _).trans (min_le_left _ _)))
      (lt_of_lt_of_le (mem_ball.mp hp.2) ((min_le_left _ _).trans (min_le_left _ _)))).trans
      (half_lt_self hε0)
  · have hs₃_lt : dist s₃ s₃₀ < min ρ (1 / 2) :=
      lt_of_lt_of_le (mem_ball.mp hs₃) (min_le_right _ _)
    by_cases hlN : l < N
    · exact mem_iInter₂.mp (hρ (lt_of_lt_of_le hs₃_lt (min_le_left _ _))) l
        (Finset.mem_range.mpr hlN) hl
    · have hge : (N : ℝ) ≤ l := Nat.cast_le.mpr (not_lt.mp hlN)
      rw [dist_eq_norm] at hs₃_lt
      have h1_lt : ‖s₃ - s₃₀‖ < 1 / 2 := lt_of_lt_of_le hs₃_lt (min_le_right _ _)
      have hnorm_l : ‖s₃ + k₀‖ = l := by rw [hl, norm_neg, Complex.norm_natCast]
      have htri : ‖s₃ + k₀‖ ≤ ‖s₃ - s₃₀‖ + ‖s₃₀ + k₀‖ := by
        simpa [show s₃ + k₀ = (s₃ - s₃₀) + (s₃₀ + k₀) by ring] using
          norm_add_le (s₃ - s₃₀) (s₃₀ + k₀)
      have hceil := Nat.le_ceil ‖s₃₀ + k₀‖
      have hcast : (l : ℝ) ≤ ‖s₃ - s₃₀‖ + ‖s₃₀ + k₀‖ := by linarith
      have hNcast : (N : ℝ) = (Nat.ceil ‖s₃₀ + k₀‖ : ℝ) + 2 := by dsimp [N]; push_cast; ring
      linarith

/-- Desingularized Mellin--Barnes continuation formula on `D_{M, η} \ S_MT`, extending
`mordellTornheimMBRaw` across the apparent simple poles `s₂ = 1, ..., M`. -/
noncomputable def mordellTornheimMB (M : ℕ) (η : ℝ) (s₁ s₂ s₃ : ℂ) : ℂ :=
  if h : ∃ k₀ ∈ Finset.range M, s₂ = (k₀ + 1 : ℂ) then
    let k₀ := Classical.choose h
    let c : ℂ → ℂ := fun u ↦ (-1 : ℂ) ^ k₀ * Complex.Gamma (s₃ + k₀ + u) *
      Complex.Gamma (1 - u) * (Complex.Gamma s₃)⁻¹ *
      (∏ j ∈ Finset.Icc 1 k₀, ((j : ℂ) + u))⁻¹ * riemannZeta (s₁ + s₃ + k₀ + u)
    (-deriv c 0) + c 0 * riemannZeta₀ 1 +
      (∑ k ∈ (Finset.range M).erase k₀,
        Ring.choose (-s₃) k * riemannZeta (s₁ + s₃ + k) * riemannZeta (s₂ - k)) +
      (Complex.Gamma s₃)⁻¹ * mordellTornheimMBIntegral s₁ s₂ s₃ ((M : ℝ) - η)
  else
    mordellTornheimMBRaw M η s₁ s₂ s₃

/-- Unfolding identity for `MultipleZeta.mordellTornheimMB`. -/
theorem mordellTornheimMB_def (M : ℕ) (η : ℝ) (s₁ s₂ s₃ : ℂ) :
    mordellTornheimMB M η s₁ s₂ s₃ =
      if h : ∃ k₀ ∈ Finset.range M, s₂ = (k₀ + 1 : ℂ) then
        let k₀ := Classical.choose h
        let c : ℂ → ℂ := fun u ↦ (-1 : ℂ) ^ k₀ * Complex.Gamma (s₃ + k₀ + u) *
          Complex.Gamma (1 - u) * (Complex.Gamma s₃)⁻¹ *
          (∏ j ∈ Finset.Icc 1 k₀, ((j : ℂ) + u))⁻¹ * riemannZeta (s₁ + s₃ + k₀ + u)
        (-deriv c 0) + c 0 * riemannZeta₀ 1 +
          (∑ k ∈ (Finset.range M).erase k₀,
            Ring.choose (-s₃) k * riemannZeta (s₁ + s₃ + k) * riemannZeta (s₂ - k)) +
          (Complex.Gamma s₃)⁻¹ * mordellTornheimMBIntegral s₁ s₂ s₃ ((M : ℝ) - η)
      else
        mordellTornheimMBRaw M η s₁ s₂ s₃ := rfl

/-- Off the integer planes `s₂ = 1, ..., M`, `mordellTornheimMB` equals `mordellTornheimMBRaw`. -/
theorem mordellTornheimMB_eq_raw {M : ℕ} {η : ℝ} {s₁ s₂ s₃ : ℂ}
    (hs₂ : ∀ k < M, s₂ ≠ (k + 1 : ℂ)) :
    mordellTornheimMB M η s₁ s₂ s₃ = mordellTornheimMBRaw M η s₁ s₂ s₃ := by
  have h : ¬∃ k₀ ∈ Finset.range M, s₂ = (k₀ + 1 : ℂ) := fun ⟨k₀, hk₀, h⟩ ↦
    hs₂ k₀ (Finset.mem_range.mp hk₀) h
  rw [mordellTornheimMB_def, dite_eq_right_of_eq_false (eq_false h)]

/-- Joint holomorphy of `mordellTornheimMB M η` on `D_{M, η} \ S_MT`. -/
theorem differentiableOn_mordellTornheimMB {M : ℕ} (hM : 1 ≤ M) {η : ℝ} (hη0 : 0 < η)
    (hη1 : η < 1) :
    DifferentiableOn ℂ (fun s : ℂ × ℂ × ℂ ↦ mordellTornheimMB M η s.1 s.2.1 s.2.2)
      (mordellTornheimMBDomain M η \ mordellTornheimSingularSet) := by
  intro s₀ hs₀
  have hdom_open : IsOpen (mordellTornheimMBDomain M η \ mordellTornheimSingularSet) :=
    (isOpen_mordellTornheimMBDomain M η).inter isOpen_compl_mordellTornheimSingularSet
  have hI_diff := differentiableOn_mordellTornheimMBIntegral hM hη0 hη1
  have hsing := hs₀.2; simp only [mem_mordellTornheimSingularSet_iff] at hsing; push Not at hsing
  by_cases hpole : ∃ k₀ ∈ Finset.range M, s₀.2.1 = (k₀ + 1 : ℂ)
  · obtain ⟨k₀, hk₀_mem, hs₂₀⟩ := hpole
    have hk₀ := Finset.mem_range.mp hk₀_mem
    obtain ⟨r, hr0, hr12, hmb_an, hpole_ball⟩ :=
      mbCoeff_analyticOnNhd hk₀ (by simpa [hs₂₀] using hs₀)
    have hdsl_an := analyticOnNhd_dslope_zero_param isOpen_ball hr0 hmb_an
    let W : Set (ℂ × ℂ × ℂ) :=
      (mordellTornheimMBDomain M η \ mordellTornheimSingularSet) ∩
        ((fun s : ℂ × ℂ × ℂ ↦ (s.1, s.2.2)) ⁻¹' ball (s₀.1, s₀.2.2) r) ∩
        ((fun s : ℂ × ℂ × ℂ ↦ s.2.1 - ((k₀ : ℂ) + 1)) ⁻¹' ball 0 (r / 2)) ∩
        ⋂ k ∈ (Finset.range M).erase k₀, {s : ℂ × ℂ × ℂ | s.2.1 ≠ (k + 1 : ℂ)}
    have hW_open : IsOpen W := by
      refine ((hdom_open.inter (isOpen_ball.preimage
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))).inter
        (isOpen_ball.preimage ((continuous_fst.comp continuous_snd).sub continuous_const))).inter
        (isOpen_biInter_finset fun k _ ↦
          isOpen_ne.preimage (continuous_fst.comp continuous_snd))
    have hs₀W : s₀ ∈ W := ⟨⟨⟨hs₀, mem_ball_self hr0⟩, by simp [hs₂₀, half_pos hr0]⟩,
      mem_iInter₂.mpr fun k hk ↦ by
        dsimp only [mem_ofPred_eq]
        rw [hs₂₀]; intro heq; apply (Finset.mem_erase.mp hk).1
        exact_mod_cast (by linear_combination -heq : (k : ℂ) = k₀)⟩
    let G : ℂ × ℂ × ℂ → ℂ := fun s ↦
      (-dslope (fun u ↦ mbCoeff k₀ s.1 u s.2.2) 0 (s.2.1 - ((k₀ : ℂ) + 1))) +
        mbCoeff k₀ s.1 0 s.2.2 * riemannZeta₀ (1 + (s.2.1 - ((k₀ : ℂ) + 1))) +
        (∑ k ∈ (Finset.range M).erase k₀,
          Ring.choose (-s.2.2) k * riemannZeta (s.1 + s.2.2 + k) * riemannZeta (s.2.1 - k)) +
        (Complex.Gamma s.2.2)⁻¹ * mordellTornheimMBIntegral s.1 s.2.1 s.2.2 ((M : ℝ) - η)
    have hG_eq : EqOn G (fun s ↦ mordellTornheimMB M η s.1 s.2.1 s.2.2) W := fun s hsW ↦ by
      rcases eq_or_ne s.2.1 ((k₀ : ℂ) + 1) with heq | hne
      · have hex : ∃ k ∈ Finset.range M, s.2.1 = (k + 1 : ℂ) := ⟨k₀, hk₀_mem, heq⟩
        have hch : Classical.choose hex = k₀ := by
          have hc := (Classical.choose_spec hex).2
          have hinj : ((Classical.choose hex : ℕ) : ℂ) = (k₀ : ℂ) := by linear_combination heq - hc
          exact_mod_cast hinj
        dsimp only
        rw [mordellTornheimMB_def, dite_eq_left_of_eq_true (eq_true hex), hch]
        dsimp only [G]
        rw [heq, sub_self, dslope_same, add_zero]
        rfl
      · have hnot : ∀ k < M, s.2.1 ≠ (k + 1 : ℂ) := fun k hk h ↦ by
          by_cases hkk₀ : k = k₀
          · subst hkk₀; exact hne h
          · exact mem_iInter₂.mp hsW.2 k (Finset.mem_erase.mpr ⟨hkk₀, Finset.mem_range.mpr hk⟩) h
        dsimp only
        rw [mordellTornheimMB_eq_raw hnot, mordellTornheimMBRaw_def]
        have hw0 : s.2.1 - ((k₀ : ℂ) + 1) ≠ 0 := sub_ne_zero.mpr hne
        have hw_norm : ‖s.2.1 - ((k₀ : ℂ) + 1)‖ < r / 2 := by simpa using hsW.1.2
        have hwj : ∀ j ∈ Finset.Icc 1 k₀, (j : ℂ) + (s.2.1 - ((k₀ : ℂ) + 1)) ≠ 0 := fun j hj ↦ by
          intro h0
          have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
          have hnorm : ‖(j : ℂ)‖ ≤ ‖s.2.1 - ((k₀ : ℂ) + 1)‖ := by
            rw [show (j : ℂ) = -(s.2.1 - ((k₀ : ℂ) + 1)) by linear_combination h0, norm_neg]
          rw [Complex.norm_natCast] at hnorm; linarith
        have hs₃_ball : s.2.2 ∈ ball s₀.2.2 r := by
          have hb := hsW.1.1.2
          rw [mem_preimage, mem_ball, Prod.dist_eq] at hb
          exact lt_of_le_of_lt (le_max_right _ _) hb
        have hs_pole : ∀ l : ℕ, s.2.2 + k₀ ≠ -(l : ℂ) := hpole_ball s.2.2 hs₃_ball
        have hmb := mbCoeff_ne_zero k₀ s.1 (s.2.1 - ((k₀ : ℂ) + 1)) s.2.2 hw0 hwj hs_pole
        simp only [show (k₀ : ℂ) + 1 + (s.2.1 - ((k₀ : ℂ) + 1)) = s.2.1 by ring] at hmb
        rw [← Finset.add_sum_erase (Finset.range M) _ hk₀_mem]
        dsimp [G]; linear_combination -hmb
    have hG_diff : DifferentiableAt ℂ G s₀ := by
      have hdsl' : DifferentiableAt ℂ
          (fun pw : (ℂ × ℂ) × ℂ ↦ dslope (fun u ↦ mbCoeff k₀ pw.1.1 u pw.1.2) 0 pw.2)
          ((s₀.1, s₀.2.2), s₀.2.1 - ((k₀ : ℂ) + 1)) :=
        (hdsl_an ((s₀.1, s₀.2.2), s₀.2.1 - ((k₀ : ℂ) + 1))
          ⟨mem_ball_self hr0, by simp [hs₂₀, half_pos hr0]⟩).differentiableAt
      have hd1 : DifferentiableAt ℂ
          (fun s : ℂ × ℂ × ℂ ↦ dslope (fun u ↦ mbCoeff k₀ s.1 u s.2.2) 0 (s.2.1 - ((k₀ : ℂ) + 1)))
          s₀ := by
        change DifferentiableAt ℂ
          ((fun pw : (ℂ × ℂ) × ℂ ↦ dslope (fun u ↦ mbCoeff k₀ pw.1.1 u pw.1.2) 0 pw.2) ∘
            (fun s : ℂ × ℂ × ℂ ↦ ((s.1, s.2.2), s.2.1 - ((k₀ : ℂ) + 1)))) s₀
        exact hdsl'.comp s₀ (by fun_prop)
      have hmb' : DifferentiableAt ℂ (fun pw : (ℂ × ℂ) × ℂ ↦ mbCoeff k₀ pw.1.1 pw.2 pw.1.2)
          ((s₀.1, s₀.2.2), 0) :=
        (hmb_an ((s₀.1, s₀.2.2), 0) ⟨mem_ball_self hr0, mem_ball_self hr0⟩).differentiableAt
      have hd2 : DifferentiableAt ℂ (fun s : ℂ × ℂ × ℂ ↦ mbCoeff k₀ s.1 0 s.2.2) s₀ := by
        change DifferentiableAt ℂ
          ((fun pw : (ℂ × ℂ) × ℂ ↦ mbCoeff k₀ pw.1.1 pw.2 pw.1.2) ∘
            (fun s : ℂ × ℂ × ℂ ↦ ((s.1, s.2.2), (0 : ℂ)))) s₀
        exact hmb'.comp s₀ (by fun_prop)
      have hd3 : DifferentiableAt ℂ
          (fun s : ℂ × ℂ × ℂ ↦ riemannZeta₀ (1 + (s.2.1 - ((k₀ : ℂ) + 1)))) s₀ :=
        (differentiable_riemannZeta₀ _).comp s₀ (by fun_prop)
      have hsum : DifferentiableAt ℂ (fun s : ℂ × ℂ × ℂ ↦ ∑ k ∈ (Finset.range M).erase k₀,
          Ring.choose (-s.2.2) k * riemannZeta (s.1 + s.2.2 + k) * riemannZeta (s.2.1 - k)) s₀ :=
        DifferentiableAt.fun_sum fun k hk ↦ by
          have hz1 : DifferentiableAt ℂ (fun s : ℂ × ℂ × ℂ ↦ riemannZeta (s.1 + s.2.2 + k)) s₀ :=
            (differentiableAt_riemannZeta fun h ↦ hsing.2.1 k (by linear_combination h)).comp s₀
              (by fun_prop)
          have hz2 : DifferentiableAt ℂ (fun s : ℂ × ℂ × ℂ ↦ riemannZeta (s.2.1 - k)) s₀ :=
            (differentiableAt_riemannZeta fun h ↦ by
              apply (Finset.mem_erase.mp hk).1
              rw [hs₂₀] at h
              exact_mod_cast (by linear_combination -h : (k : ℂ) = k₀)).comp s₀ (by fun_prop)
          exact (((differentiable_ringChoose_neg k).differentiableAt.comp s₀
            (by fun_prop)).fun_mul hz1).fun_mul hz2
      have hI : DifferentiableAt ℂ (fun s : ℂ × ℂ × ℂ ↦
          (Complex.Gamma s.2.2)⁻¹ * mordellTornheimMBIntegral s.1 s.2.1 s.2.2 ((M : ℝ) - η)) s₀ :=
        ((Complex.differentiable_one_div_Gamma _).comp s₀ (by fun_prop)).fun_mul
          ((hI_diff s₀ hs₀.1).differentiableAt ((isOpen_mordellTornheimMBDomain M η).mem_nhds
            hs₀.1))
      exact (((hd1.fun_neg).fun_add (hd2.fun_mul hd3)).fun_add hsum).fun_add hI
    exact (hG_diff.congr_of_eventuallyEq (Filter.eventually_of_mem (hW_open.mem_nhds hs₀W)
      fun s hs ↦ (hG_eq hs).symm)).differentiableWithinAt
  · push Not at hpole
    let V : Set (ℂ × ℂ × ℂ) :=
      (mordellTornheimMBDomain M η \ mordellTornheimSingularSet) ∩
        ⋂ k ∈ Finset.range M, {s | s.2.1 ≠ (k + 1 : ℂ)}
    have hV_open : IsOpen V :=
      hdom_open.inter (isOpen_biInter_finset fun k _ ↦ isOpen_ne.preimage (by fun_prop))
    have hs₀V : s₀ ∈ V := ⟨hs₀, mem_iInter₂.mpr fun k hk ↦ hpole k hk⟩
    have hraw_eq : EqOn (fun s ↦ mordellTornheimMB M η s.1 s.2.1 s.2.2)
        (fun s ↦ mordellTornheimMBRaw M η s.1 s.2.1 s.2.2) V := fun s hsV ↦
      mordellTornheimMB_eq_raw fun k hk ↦ mem_iInter₂.mp hsV.2 k (Finset.mem_range.mpr hk)
    have hg1 : DifferentiableAt ℂ (fun s : ℂ × ℂ × ℂ ↦ Complex.Gamma (s.2.1 + s.2.2 - 1)) s₀ :=
      (Complex.differentiableAt_Gamma _ fun n hn ↦ hsing.2.2 n (by linear_combination hn)).comp
        s₀ (by fun_prop)
    have hg2 : DifferentiableAt ℂ (fun s : ℂ × ℂ × ℂ ↦ Complex.Gamma (1 - s.2.1)) s₀ :=
      (Complex.differentiableAt_Gamma _ fun n hn ↦ by
        have hdom := hs₀.1; simp only [mem_mordellTornheimMBDomain_iff] at hdom
        have hre := congrArg Complex.re hn
        simp only [sub_re, one_re, neg_re, natCast_re] at hre
        have hnM : n < M := by exact_mod_cast (by linarith : (n : ℝ) < M)
        exact hpole n (Finset.mem_range.mpr hnM) (by linear_combination -hn)).comp s₀
        (by fun_prop)
    have hg3 : DifferentiableAt ℂ (fun s : ℂ × ℂ × ℂ ↦ (Complex.Gamma s.2.2)⁻¹) s₀ :=
      (Complex.differentiable_one_div_Gamma _).comp s₀ (by fun_prop)
    have hz0 : DifferentiableAt ℂ (fun s : ℂ × ℂ × ℂ ↦ riemannZeta (s.1 + s.2.1 + s.2.2 - 1)) s₀ :=
      (differentiableAt_riemannZeta fun h ↦ hsing.1 (by linear_combination h)).comp s₀
        (by fun_prop)
    have hsum : DifferentiableAt ℂ (fun s : ℂ × ℂ × ℂ ↦ ∑ k ∈ Finset.range M,
        Ring.choose (-s.2.2) k * riemannZeta (s.1 + s.2.2 + k) * riemannZeta (s.2.1 - k)) s₀ :=
      DifferentiableAt.fun_sum fun k hk ↦ by
        have hz1 : DifferentiableAt ℂ (fun s : ℂ × ℂ × ℂ ↦ riemannZeta (s.1 + s.2.2 + k)) s₀ :=
          (differentiableAt_riemannZeta fun h ↦ hsing.2.1 k (by linear_combination h)).comp s₀
            (by fun_prop)
        have hz2 : DifferentiableAt ℂ (fun s : ℂ × ℂ × ℂ ↦ riemannZeta (s.2.1 - k)) s₀ :=
          (differentiableAt_riemannZeta fun h ↦ hpole k hk
            (by linear_combination h)).comp s₀ (by fun_prop)
        exact (((differentiable_ringChoose_neg k).differentiableAt.comp s₀
          (by fun_prop)).fun_mul hz1).fun_mul hz2
    have hI : DifferentiableAt ℂ (fun s : ℂ × ℂ × ℂ ↦
        (Complex.Gamma s.2.2)⁻¹ * mordellTornheimMBIntegral s.1 s.2.1 s.2.2 ((M : ℝ) - η)) s₀ :=
      hg3.fun_mul ((hI_diff s₀ hs₀.1).differentiableAt
        ((isOpen_mordellTornheimMBDomain M η).mem_nhds hs₀.1))
    have hraw_diff : DifferentiableAt ℂ (fun s ↦ mordellTornheimMBRaw M η s.1 s.2.1 s.2.2) s₀ := by
      simpa only [mordellTornheimMBRaw_def, div_eq_mul_inv] using
        ((((hg1.fun_mul hg2).fun_mul hg3).fun_mul hz0).fun_add hsum).fun_add hI
    exact (hraw_diff.congr_of_eventuallyEq
      (Filter.eventually_of_mem (hV_open.mem_nhds hs₀V) hraw_eq)).differentiableWithinAt

end Desingularization

/-! ### Contour-Shift Gluing, Global Continuation, and Evaluation at `s₃ = 0` -/

section GluingAndZeta

private lemma mbDomain_subset_succ_half {M : ℕ} {η : ℝ} (hη0 : 0 < η) :
    mordellTornheimMBDomain M η ⊆ mordellTornheimMBDomain (M + 1) (1 / 2) := by
  intro s hs
  simp only [mem_mordellTornheimMBDomain_iff, Nat.cast_succ] at hs ⊢
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma mordellTornheimMB_step {M : ℕ} (hM : 1 ≤ M) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    {s₁ s₂ s₃ : ℂ} (hs : (s₁, s₂, s₃) ∈ mordellTornheimMBDomain M η \ mordellTornheimSingularSet) :
    mordellTornheimMB (M + 1) (1 / 2) s₁ s₂ s₃ = mordellTornheimMB M η s₁ s₂ s₃ := by
  have hraw_step : ∀ u₁ u₂ u₃ : ℂ,
      (u₁, u₂, u₃) ∈ mordellTornheimMBDomain M η \ mordellTornheimSingularSet →
      (∀ k < M + 1, u₂ ≠ (k + 1 : ℂ)) →
      mordellTornheimMBRaw (M + 1) (1 / 2) u₁ u₂ u₃ = mordellTornheimMBRaw M η u₁ u₂ u₃ := by
    intro u₁ u₂ u₃ hu hnot
    have hud := hu.1; simp only [mem_mordellTornheimMBDomain_iff] at hud
    let a : ℝ := (M : ℝ) - η
    let b : ℝ := ((M + 1 : ℕ) : ℝ) - 1 / 2
    have hab : a < b := by dsimp [a, b]; push_cast; linarith
    let δ : ℝ := (1 / 4) * min (min (u₃.re - (-(M : ℝ) + η))
      ((u₁ + u₃).re - (1 - (M : ℝ) + η))) (min (1 + (M : ℝ) - η - u₂.re) (min η (1 - η)))
    have hδ : 0 < δ := mul_pos (by norm_num)
      (lt_min (lt_min (sub_pos.mpr hud.1) (sub_pos.mpr hud.2.1))
        (lt_min (sub_pos.mpr hud.2.2) (lt_min hη0 (sub_pos.mpr hη1))))
    have hadd : (u₁ + u₃).re = u₁.re + u₃.re := rfl
    have hm_le : 4 * δ ≤ min (min (u₃.re - (-(M : ℝ) + η)) ((u₁ + u₃).re - (1 - (M : ℝ) + η)))
        (min (1 + (M : ℝ) - η - u₂.re) (min η (1 - η))) := by dsimp [δ]; linarith
    have hδ_le_eta : 4 * δ ≤ η :=
      hm_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hδ_le_1eta : 4 * δ ≤ 1 - η :=
      hm_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hδ_14 : δ ≤ 1 / 4 := by linarith
    have hδ_u3 : 4 * δ ≤ u₃.re + M - η := by
      have hm := hm_le.trans ((min_le_left _ _).trans (min_le_left _ _)); linarith
    have hδ_u13 : 4 * δ ≤ u₁.re + u₃.re - (1 - M + η) := by
      have hm := hm_le.trans ((min_le_left _ _).trans (min_le_right _ _)); linarith [hadd]
    have hδ_u2 : 4 * δ ≤ 1 + M - η - u₂.re :=
      hm_le.trans ((min_le_right _ _).trans (min_le_left _ _))
    let h : ℂ → ℂ := fun w ↦ (-1 : ℂ) ^ M * Complex.Gamma (u₃ + M + w) * Complex.Gamma (1 - w) *
      (∏ j ∈ Finset.Icc 1 M, ((j : ℂ) + w))⁻¹ *
      riemannZeta (u₁ + u₃ + M + w) * riemannZeta (u₂ - M - w)
    have h_diff : DifferentiableOn ℂ h (ball 0 (2 * δ)) := fun w hw ↦ by
      have hw_norm : ‖w‖ < 2 * δ := by simpa using hw
      have hre_le : |w.re| < 2 * δ := (Complex.abs_re_le_norm w).trans_lt hw_norm
      have hw1 : ∀ n : ℕ, u₃ + M + w ≠ -(n : ℂ) := fun n hn ↦ by
        have hre := congrArg Complex.re hn; simp only [add_re, natCast_re, neg_re] at hre
        linarith [(abs_lt.mp hre_le).1, Nat.cast_nonneg (α := ℝ) n]
      have hw2 : ∀ n : ℕ, 1 - w ≠ -(n : ℂ) := fun n hn ↦ by
        have hre := congrArg Complex.re hn; simp only [sub_re, one_re, neg_re, natCast_re] at hre
        linarith [(abs_lt.mp hre_le).2, Nat.cast_nonneg (α := ℝ) n]
      have hwj : (∏ j ∈ Finset.Icc 1 M, ((j : ℂ) + w)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j hj heq ↦ by
          have hre := congrArg Complex.re heq; simp only [add_re, natCast_re, zero_re] at hre
          have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
          linarith [(abs_lt.mp hre_le).1]
      have hw3 : u₁ + u₃ + M + w ≠ 1 := fun h1 ↦ by
        have hre := congrArg Complex.re h1; simp only [add_re, natCast_re, one_re] at hre
        linarith [(abs_lt.mp hre_le).1]
      have hw4 : u₂ - M - w ≠ 1 := fun h1 ↦ by
        have hre := congrArg Complex.re h1; simp only [sub_re, natCast_re, one_re] at hre
        linarith [(abs_lt.mp hre_le).1]
      have hd1 : DifferentiableAt ℂ (fun x : ℂ ↦ Complex.Gamma (u₃ + M + x)) w :=
        (Complex.differentiableAt_Gamma _ hw1).comp w (by fun_prop)
      have hd2 : DifferentiableAt ℂ (fun x : ℂ ↦ Complex.Gamma (1 - x)) w :=
        (Complex.differentiableAt_Gamma _ hw2).comp w (by fun_prop)
      have hd3 : DifferentiableAt ℂ (fun x : ℂ ↦ (∏ j ∈ Finset.Icc 1 M, ((j : ℂ) + x))⁻¹) w := by
        have hpr : Differentiable ℂ (fun x : ℂ ↦ ∏ j ∈ Finset.Icc 1 M, ((j : ℂ) + x)) := by
          have hid : ∀ t : Finset ℕ, Differentiable ℂ (fun x : ℂ ↦ ∏ j ∈ t, ((j : ℂ) + x)) := by
            intro t; induction t using Finset.induction with
            | empty => simp [differentiable_const]
            | @insert a t ha ih =>
              simp_rw [Finset.prod_insert ha]
              exact ((differentiable_const _).add differentiable_id).mul ih
          exact hid (Finset.Icc 1 M)
        exact (hpr.differentiableAt).inv hwj
      have hd4 : DifferentiableAt ℂ (fun x : ℂ ↦ riemannZeta (u₁ + u₃ + M + x)) w :=
        (differentiableAt_riemannZeta hw3).comp w (by fun_prop)
      have hd5 : DifferentiableAt ℂ (fun x : ℂ ↦ riemannZeta (u₂ - M - x)) w :=
        (differentiableAt_riemannZeta hw4).comp w (by fun_prop)
      exact (((((differentiableAt_const _).fun_mul hd1).fun_mul hd2).fun_mul hd3).fun_mul
        hd4).fun_mul hd5 |>.differentiableWithinAt
    let R : ℂ := -h 0
    let F : ℂ → ℂ := mordellTornheimMBIntegrand u₁ u₂ u₃
    let G : ℂ → ℂ := fun z ↦
      if ‖z - (M : ℂ)‖ < δ then -dslope h 0 (z - (M : ℂ)) else F z - R / (z - (M : ℂ))
    have hFG_eq : ∀ z : ℂ, a - δ < z.re → z.re < b + δ → z ≠ (M : ℂ) →
        F z - R / (z - (M : ℂ)) = -dslope h 0 (z - (M : ℂ)) := fun z hz1 hz2 hne ↦ by
      have hw0 : z - (M : ℂ) ≠ 0 := sub_ne_zero.mpr hne
      have hw_re : (M : ℝ) - 1 < z.re ∧ z.re < (M : ℝ) + 1 := by
        dsimp [a, b] at hz1 hz2; push_cast at hz2; exact ⟨by linarith, by linarith⟩
      have hwj : ∀ j ∈ Finset.Icc 1 M, (j : ℂ) + (z - (M : ℂ)) ≠ 0 := fun j hj heq ↦ by
        have hre := congrArg Complex.re heq; simp only [add_re, natCast_re, sub_re, zero_re] at hre
        have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
        linarith
      have hG := gamma_neg_nat_sub M hw0 hwj
      have hd_eq : dslope h 0 (z - (M : ℂ)) = (z - (M : ℂ))⁻¹ * (h (z - (M : ℂ)) - h 0) := by
        rw [dslope_of_ne _ hw0, slope_def_field, sub_zero, div_eq_inv_mul]
      dsimp only [F, R]
      rw [mordellTornheimMBIntegrand_apply, show -z = -(M : ℂ) - (z - (M : ℂ)) by ring, hG,
        show u₃ + z = u₃ + M + (z - (M : ℂ)) by ring,
        show u₁ + u₃ + z = u₁ + u₃ + M + (z - (M : ℂ)) by ring,
        show u₂ - z = u₂ - M - (z - (M : ℂ)) by ring, hd_eq]
      dsimp [h]
      field_simp [hw0]
      ring
    have hG_strip : DifferentiableOn ℂ G {z : ℂ | a - δ < z.re ∧ z.re < b + δ} := by
      intro z hz
      by_cases hball : ‖z - (M : ℂ)‖ < δ
      · have hdsl : DifferentiableOn ℂ (fun w ↦ -dslope h 0 (w - (M : ℂ))) (ball (M : ℂ) δ) := by
          have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (2 * δ) := mem_ball_self (by positivity)
          have hd := (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0)).mpr h_diff
          intro w hw
          have hw' : w - (M : ℂ) ∈ ball (0 : ℂ) (2 * δ) := by
            rw [mem_ball_zero_iff]
            exact ((by rwa [mem_ball, dist_eq_norm] at hw : ‖w - M‖ < δ)).trans (by linarith)
          have hda := (hd (w - M) hw').differentiableAt (isOpen_ball.mem_nhds hw')
          have hcomp : DifferentiableAt ℂ (fun x : ℂ ↦ dslope h 0 (x - (M : ℂ))) w :=
            hda.comp w (differentiableAt_id.sub (differentiableAt_const _))
          exact hcomp.fun_neg.differentiableWithinAt
        have hmem : z ∈ ball (M : ℂ) δ := by rw [mem_ball, dist_eq_norm]; exact hball
        have heq_on : ∀ᶠ w in 𝓝 z, (-dslope h 0 (w - (M : ℂ))) = G w := by
          filter_upwards [isOpen_ball.mem_nhds hmem] with w hw
          dsimp [G]
          split_ifs with hw_lt
          · rfl
          · exact absurd (by rwa [mem_ball, dist_eq_norm] at hw) hw_lt
        exact ((hdsl z hmem).differentiableAt (isOpen_ball.mem_nhds hmem)).congr_of_eventuallyEq
          (heq_on.mono fun _ h ↦ h.symm) |>.differentiableWithinAt
      · have hne : z ≠ (M : ℂ) := fun hzm ↦ hball (by simp [hzm, hδ])
        have hstrip_open : IsOpen ({w : ℂ | a - δ < w.re ∧ w.re < b + δ} \ {(M : ℂ)}) :=
          ((isOpen_lt continuous_const Complex.continuous_re).inter
            (isOpen_lt Complex.continuous_re continuous_const)).sdiff isClosed_singleton
        have hpole_free_strip : ∀ w ∈ {w : ℂ | a - δ < w.re ∧ w.re < b + δ} \ {(M : ℂ)},
            (∀ n : ℕ, u₃ + w ≠ -(n : ℂ)) ∧ (∀ n : ℕ, -w ≠ -(n : ℂ)) ∧
            u₁ + u₃ + w ≠ 1 ∧ u₂ - w ≠ 1 := fun w hw ↦ by
          have hw1 := hw.1.1; have hw2 := hw.1.2; have hwm : w ≠ (M : ℂ) := hw.2
          dsimp [a, b] at hw1 hw2; push_cast at hw2
          refine ⟨fun n hn ↦ ?_, fun n hn ↦ ?_, fun h1 ↦ ?_, fun h1 ↦ ?_⟩
          · have hre := congrArg Complex.re hn; simp only [add_re, neg_re, natCast_re] at hre
            linarith [Nat.cast_nonneg (α := ℝ) n]
          · have hre := congrArg Complex.re hn; simp only [neg_re, natCast_re] at hre
            have hnM1 : M - 1 < n := by
              exact_mod_cast (by
                rw [Nat.cast_sub hM, Nat.cast_one]; linarith : ((M - 1 : ℕ) : ℝ) < n)
            have hnM2 : n < M + 1 := by
              exact_mod_cast (by linarith : (n : ℝ) < (M : ℝ) + 1)
            have hnM : n = M := by omega
            subst hnM; exact hwm (by linear_combination -hn)
          · have hre := congrArg Complex.re h1; simp only [add_re, one_re] at hre; linarith
          · have hre := congrArg Complex.re h1; simp only [sub_re, one_re] at hre; linarith
        have hFR_diff : DifferentiableOn ℂ (fun w ↦ F w - R / (w - (M : ℂ)))
            ({w : ℂ | a - δ < w.re ∧ w.re < b + δ} \ {(M : ℂ)}) := fun w hw ↦ by
          obtain ⟨h1, h2, h3, h4⟩ := hpole_free_strip w hw
          have hf_diff : DifferentiableAt ℂ F w :=
            ((((Complex.differentiableAt_Gamma _ h1).comp w (by fun_prop)).fun_mul
              ((Complex.differentiableAt_Gamma _ h2).comp w (by fun_prop))).fun_mul
              ((differentiableAt_riemannZeta h3).comp w (by fun_prop))).fun_mul
              ((differentiableAt_riemannZeta h4).comp w (by fun_prop))
          have hr_diff : DifferentiableAt ℂ (fun x : ℂ ↦ R / (x - (M : ℂ))) w :=
            (differentiableAt_const R).fun_div
              (differentiableAt_id.sub (differentiableAt_const _)) (sub_ne_zero.mpr hw.2)
          exact (hf_diff.fun_sub hr_diff).differentiableWithinAt
        have heq_on : ∀ᶠ w in 𝓝 z, (F w - R / (w - (M : ℂ))) = G w := by
          filter_upwards [hstrip_open.mem_nhds ⟨hz, hne⟩] with w hw
          dsimp [G]
          split_ifs with hwb
          · exact hFG_eq w hw.1.1 hw.1.2 hw.2
          · rfl
        exact ((hFR_diff z ⟨hz, hne⟩).differentiableAt (hstrip_open.mem_nhds ⟨hz, hne⟩)
          ).congr_of_eventuallyEq (heq_on.mono fun _ h ↦ h.symm) |>.differentiableWithinAt
    have hFG : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → z ≠ (M : ℂ) → G z = F z - R / (z - (M : ℂ)) :=
      fun z hz1 hz2 hne ↦ by
        dsimp [G]
        split_ifs with hwb
        · exact (hFG_eq z (by linarith) (by linarith) hne).symm
        · rfl
    have hFa : Integrable (fun t : ℝ ↦ F ((a : ℂ) + (t : ℂ) * Complex.I)) :=
      integrable_mordellTornheimMBIntegrand hM hη0 hη1 hu.1
    have hFb : Integrable (fun t : ℝ ↦ F ((b : ℂ) + (t : ℂ) * Complex.I)) :=
      integrable_mordellTornheimMBIntegrand (by omega) (by norm_num) (by norm_num)
        (mbDomain_subset_succ_half hη0 hu.1)
    have hhoriz := tendstoUniformlyOn_mordellTornheimMBIntegrand u₁ u₂ u₃ hab.le
    have hshift := integral_vertical_shift_simple_pole hab hδ
      (show a < ((M : ℂ)).re by simpa [a] using hη0)
      (show ((M : ℂ)).re < b by dsimp [b]; push_cast; linarith)
      hG_strip hFG hFa hFb hhoriz.1 hhoriz.2
    have hres_eq : (Complex.Gamma u₃)⁻¹ * (-R) =
        Ring.choose (-u₃) M * riemannZeta (u₁ + u₃ + M) * riemannZeta (u₂ - M) := by
      have hm_div : (Complex.Gamma u₃)⁻¹ * ((-1 : ℂ) ^ M * Complex.Gamma (u₃ + M) /
          (M.factorial : ℂ)) = Ring.choose (-u₃) M := by
        have h_ne : ∀ l : ℕ, u₃ + M ≠ -(l : ℂ) := fun l hl ↦ by
          have hre := congrArg Complex.re hl; simp only [add_re, natCast_re, neg_re] at hre
          linarith [Nat.cast_nonneg (α := ℝ) l]
        rw [← neg_one_pow_mul_Gamma_add_nat_div M u₃ h_ne]; ring
      have hprod_M : (∏ j ∈ Finset.Icc 1 M, ((j : ℂ) + 0)) = (M.factorial : ℂ) := by
        simp only [add_zero]
        have hnat : ∀ n : ℕ, (∏ j ∈ Finset.Icc 1 n, j) = n.factorial := fun n ↦ by
          induction n with
          | zero => simp
          | succ n ih =>
            have hs : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
              ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hs, Finset.prod_insert (by simp), ih, Nat.factorial_succ]
        rw [← Nat.cast_prod, hnat]
      dsimp [R, h]
      rw [neg_neg, add_zero, sub_zero, Complex.Gamma_one, mul_one, hprod_M, add_zero, sub_zero]
      calc (Complex.Gamma u₃)⁻¹ * ((-1 : ℂ) ^ M * Complex.Gamma (u₃ + M) * (M.factorial : ℂ)⁻¹ *
            riemannZeta (u₁ + u₃ + M) * riemannZeta (u₂ - M))
          = ((Complex.Gamma u₃)⁻¹ * ((-1 : ℂ) ^ M * Complex.Gamma (u₃ + M) / (M.factorial : ℂ))) *
              riemannZeta (u₁ + u₃ + M) * riemannZeta (u₂ - M) := by ring
        _ = Ring.choose (-u₃) M * riemannZeta (u₁ + u₃ + M) * riemannZeta (u₂ - M) := by
            rw [hm_div]
    dsimp only [a, b] at hshift
    rw [mordellTornheimMBRaw_def, mordellTornheimMBRaw_def, Finset.sum_range_succ,
      mordellTornheimMBIntegral_def u₁ u₂ u₃ (↑M - η),
      mordellTornheimMBIntegral_def u₁ u₂ u₃ (↑(M + 1) - 1 / 2)]
    have hmul := congrArg ((Complex.Gamma u₃)⁻¹ * ·) hshift
    rw [mul_sub] at hmul
    linear_combination -(hmul + hres_eq)
  have hs_dom : (s₁, s₂, s₃) ∈ mordellTornheimMBDomain M η \ mordellTornheimSingularSet := hs
  have hs_dom_succ : (s₁, s₂, s₃) ∈ mordellTornheimMBDomain (M + 1) (1 / 2) \
      mordellTornheimSingularSet := ⟨mbDomain_subset_succ_half hη0 hs.1, hs.2⟩
  let seq : ℕ → ℂ × ℂ × ℂ := fun n ↦ (s₁, s₂ + ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ), s₃)
  have hseq_tend : Tendsto seq atTop (𝓝 (s₁, s₂, s₃)) := by
    have h0 : Tendsto (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ofReal_zero] using
        (Complex.continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
    have h1 : Tendsto seq atTop (𝓝 s₁ ×ˢ (𝓝 (s₂ + 0) ×ˢ 𝓝 s₃)) :=
      tendsto_const_nhds.prodMk ((tendsto_const_nhds.add h0).prodMk tendsto_const_nhds)
    simpa only [← nhds_prod_eq, add_zero] using h1
  have hev_dom : ∀ᶠ n in atTop,
      seq n ∈ mordellTornheimMBDomain M η \ mordellTornheimSingularSet :=
    hseq_tend.eventually (((isOpen_mordellTornheimMBDomain M η).inter
      isOpen_compl_mordellTornheimSingularSet).mem_nhds hs_dom)
  have hev_not : ∀ᶠ n in atTop, ∀ k ∈ Finset.range (M + 1), (seq n).2.1 ≠ (k + 1 : ℂ) := by
    rw [Filter.eventually_all_finset]; intro k _
    by_cases hex : ∃ n₀ : ℕ, (seq n₀).2.1 = (k + 1 : ℂ)
    · obtain ⟨n₀, hn₀⟩ := hex
      filter_upwards [eventually_ge_atTop (n₀ + 1)] with n hn hne
      simp only [seq] at hn₀ hne
      have heq : ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) = ((((n₀ + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) := by
        linear_combination hne - hn₀
      have h2 : ((n + 1 : ℕ) : ℝ) = ((n₀ + 1 : ℕ) : ℝ) := inv_inj.mp (ofReal_inj.mp heq)
      have h3 : n = n₀ := Nat.succ_injective (Nat.cast_injective h2)
      omega
    · push Not at hex
      exact Filter.Eventually.of_forall hex
  have hev_eq : (fun n : ℕ ↦
      mordellTornheimMB (M + 1) (1 / 2) (seq n).1 (seq n).2.1 (seq n).2.2) =ᶠ[atTop]
      fun n : ℕ ↦ mordellTornheimMB M η (seq n).1 (seq n).2.1 (seq n).2.2 := by
    filter_upwards [hev_dom, hev_not] with n hn_dom hn_not
    have hn_not' : ∀ k < M + 1, (seq n).2.1 ≠ (k + 1 : ℂ) := fun k hk ↦
      hn_not k (Finset.mem_range.mpr hk)
    rw [mordellTornheimMB_eq_raw hn_not',
      mordellTornheimMB_eq_raw (fun k hk ↦ hn_not' k (by omega))]
    exact hraw_step _ _ _ hn_dom hn_not'
  have hcont_lhs : Tendsto
      (fun n : ℕ ↦ mordellTornheimMB (M + 1) (1 / 2) (seq n).1 (seq n).2.1 (seq n).2.2)
      atTop (𝓝 (mordellTornheimMB (M + 1) (1 / 2) s₁ s₂ s₃)) :=
    ((differentiableOn_mordellTornheimMB (by omega) (by norm_num) (by norm_num) (s₁, s₂, s₃)
      hs_dom_succ).continuousWithinAt.continuousAt
      (((isOpen_mordellTornheimMBDomain (M + 1) (1 / 2)).inter
        isOpen_compl_mordellTornheimSingularSet).mem_nhds hs_dom_succ)).tendsto.comp hseq_tend
  have hcont_rhs : Tendsto
      (fun n : ℕ ↦ mordellTornheimMB M η (seq n).1 (seq n).2.1 (seq n).2.2)
      atTop (𝓝 (mordellTornheimMB M η s₁ s₂ s₃)) :=
    ((differentiableOn_mordellTornheimMB hM hη0 hη1 (s₁, s₂, s₃)
      hs_dom).continuousWithinAt.continuousAt
      (((isOpen_mordellTornheimMBDomain M η).inter
        isOpen_compl_mordellTornheimSingularSet).mem_nhds hs_dom)).tendsto.comp hseq_tend
  exact tendsto_nhds_unique (hcont_lhs.congr' hev_eq) hcont_rhs

private lemma mordellTornheimMB_congr {M₁ M₂ : ℕ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    {η₁ η₂ : ℝ} (hη₁0 : 0 < η₁) (hη₁1 : η₁ < 1) (hη₂0 : 0 < η₂) (hη₂1 : η₂ < 1)
    {s₁ s₂ s₃ : ℂ} (hs₁ : (s₁, s₂, s₃) ∈ mordellTornheimMBDomain M₁ η₁)
    (hs₂ : (s₁, s₂, s₃) ∈ mordellTornheimMBDomain M₂ η₂)
    (hs_ns : (s₁, s₂, s₃) ∉ mordellTornheimSingularSet) :
    mordellTornheimMB M₁ η₁ s₁ s₂ s₃ = mordellTornheimMB M₂ η₂ s₁ s₂ s₃ := by
  have hchain : ∀ (M : ℕ) (hM : 1 ≤ M) (d : ℕ) {w₁ w₂ w₃ : ℂ},
      (w₁, w₂, w₃) ∈ mordellTornheimMBDomain M (1 / 2) \ mordellTornheimSingularSet →
      mordellTornheimMB (M + d) (1 / 2) w₁ w₂ w₃ = mordellTornheimMB M (1 / 2) w₁ w₂ w₃ := by
    intro M hM d w₁ w₂ w₃ hw
    induction d with
    | zero => simp
    | succ d ih =>
      have hw_d : (w₁, w₂, w₃) ∈ mordellTornheimMBDomain (M + d) (1 / 2) \
          mordellTornheimSingularSet := by
        refine ⟨?_, hw.2⟩
        clear ih
        induction d with
        | zero => exact hw.1
        | succ d ih' => exact mbDomain_subset_succ_half (by norm_num) ih'
      rw [← Nat.add_assoc, mordellTornheimMB_step (by omega) (by norm_num) (by norm_num) hw_d, ih]
  have hs₁' : (s₁, s₂, s₃) ∈ mordellTornheimMBDomain (M₁ + 1) (1 / 2) \
      mordellTornheimSingularSet := ⟨mbDomain_subset_succ_half hη₁0 hs₁, hs_ns⟩
  have hs₂' : (s₁, s₂, s₃) ∈ mordellTornheimMBDomain (M₂ + 1) (1 / 2) \
      mordellTornheimSingularSet := ⟨mbDomain_subset_succ_half hη₂0 hs₂, hs_ns⟩
  rw [← mordellTornheimMB_step hM₁ hη₁0 hη₁1 ⟨hs₁, hs_ns⟩,
    ← mordellTornheimMB_step hM₂ hη₂0 hη₂1 ⟨hs₂, hs_ns⟩]
  let N : ℕ := max (M₁ + 1) (M₂ + 1)
  have h1 := hchain (M₁ + 1) (by omega) (N - (M₁ + 1)) hs₁'
  have h2 := hchain (M₂ + 1) (by omega) (N - (M₂ + 1)) hs₂'
  rw [Nat.add_sub_cancel' (le_max_left _ _)] at h1
  rw [Nat.add_sub_cancel' (le_max_right _ _)] at h2
  rw [← h1, ← h2]

private lemma mem_mbDomain_half (s : ℂ × ℂ × ℂ) :
    let M : ℕ := max 1
      (Nat.ceil (max (-s.2.2.re) (max (1 - (s.1 + s.2.2).re) (s.2.1.re - 1))) + 2)
    1 ≤ M ∧ s ∈ mordellTornheimMBDomain M (1 / 2) := by
  intro M
  have hM : 1 ≤ M := le_max_left _ _
  have hc := Nat.le_ceil (max (-s.2.2.re) (max (1 - (s.1 + s.2.2).re) (s.2.1.re - 1)))
  have hM_ge : max (-s.2.2.re) (max (1 - (s.1 + s.2.2).re) (s.2.1.re - 1)) + 2 ≤ (M : ℝ) := by
    have : (Nat.ceil (max (-s.2.2.re) (max (1 - (s.1 + s.2.2).re) (s.2.1.re - 1))) + 2 : ℝ) ≤
        (M : ℝ) := by exact_mod_cast le_max_right 1 _
    linarith
  have h1 : -s.2.2.re + 2 ≤ (M : ℝ) := by
    linarith [le_max_left (-s.2.2.re) (max (1 - (s.1 + s.2.2).re) (s.2.1.re - 1))]
  have h2 : 1 - (s.1 + s.2.2).re + 2 ≤ (M : ℝ) := by
    linarith [(le_max_left (1 - (s.1 + s.2.2).re) (s.2.1.re - 1)).trans
      (le_max_right (-s.2.2.re) _)]
  have h3 : s.2.1.re - 1 + 2 ≤ (M : ℝ) := by
    linarith [(le_max_right (1 - (s.1 + s.2.2).re) (s.2.1.re - 1)).trans
      (le_max_right (-s.2.2.re) _)]
  refine ⟨hM, ?_⟩
  simp only [mem_mordellTornheimMBDomain_iff]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Global meromorphic continuation `ζ_MT(s₁, s₂; s₃)` of the double Mordell--Tornheim zeta
function to `ℂ³`, defined on `ℂ³ \ S_MT` by gluing `mordellTornheimMB M (1 / 2)` across all
`M ≥ 1` and taking the default value `0` on `S_MT`. -/
noncomputable def mordellTornheimZeta (s₁ s₂ s₃ : ℂ) : ℂ := by
  classical
  exact if (s₁, s₂, s₃) ∈ mordellTornheimSingularSet then 0
  else
    let M : ℕ := max 1
      (Nat.ceil (max (-s₃.re) (max (1 - (s₁ + s₃).re) (s₂.re - 1))) + 2)
    mordellTornheimMB M (1 / 2) s₁ s₂ s₃

/-- Unfolding identity for `MultipleZeta.mordellTornheimZeta`. -/
theorem mordellTornheimZeta_def (s₁ s₂ s₃ : ℂ) :
    mordellTornheimZeta s₁ s₂ s₃ = by
      classical
      exact if (s₁, s₂, s₃) ∈ mordellTornheimSingularSet then 0
      else
        let M : ℕ := max 1
          (Nat.ceil (max (-s₃.re) (max (1 - (s₁ + s₃).re) (s₂.re - 1))) + 2)
        mordellTornheimMB M (1 / 2) s₁ s₂ s₃ := rfl

/-- Default vanishing of `MultipleZeta.mordellTornheimZeta` on `mordellTornheimSingularSet`. -/
@[simp, grind =]
theorem mordellTornheimZeta_of_mem_singularSet {s₁ s₂ s₃ : ℂ}
    (hs : (s₁, s₂, s₃) ∈ mordellTornheimSingularSet) :
    mordellTornheimZeta s₁ s₂ s₃ = 0 := by
  classical
  dsimp [mordellTornheimZeta]
  split_ifs
  rfl

/-- On every Mellin--Barnes domain `D_{M, η} \ S_MT`, `mordellTornheimZeta` agrees with
`mordellTornheimMB M η`. -/
theorem mordellTornheimZeta_eq_mb {M : ℕ} (hM : 1 ≤ M) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    {s₁ s₂ s₃ : ℂ} (hs : (s₁, s₂, s₃) ∈ mordellTornheimMBDomain M η)
    (hs_ns : (s₁, s₂, s₃) ∉ mordellTornheimSingularSet) :
    mordellTornheimZeta s₁ s₂ s₃ = mordellTornheimMB M η s₁ s₂ s₃ := by
  obtain ⟨hM₀, hs₀⟩ := mem_mbDomain_half (s₁, s₂, s₃)
  have hzeta : mordellTornheimZeta s₁ s₂ s₃ = mordellTornheimMB
      (max 1 (Nat.ceil (max (-s₃.re) (max (1 - (s₁ + s₃).re) (s₂.re - 1))) + 2))
      (1 / 2) s₁ s₂ s₃ := by
    classical
    dsimp [mordellTornheimZeta]
    split_ifs
    rfl
  rw [hzeta]
  exact mordellTornheimMB_congr hM₀ hM (by norm_num) (by norm_num) hη0 hη1 hs₀ hs hs_ns

/-- Global joint holomorphy of `mordellTornheimZeta` on `ℂ³ \ S_MT`. -/
theorem differentiableOn_mordellTornheimZeta :
    DifferentiableOn ℂ (fun s : ℂ × ℂ × ℂ ↦ mordellTornheimZeta s.1 s.2.1 s.2.2)
      mordellTornheimSingularSetᶜ := by
  intro s₀ hs₀
  let M : ℕ := max 1 (Nat.ceil (max (-s₀.2.2.re) (max (1 - (s₀.1 + s₀.2.2).re)
    (s₀.2.1.re - 1))) + 2)
  obtain ⟨hM, hs₀_dom⟩ := mem_mbDomain_half s₀
  let U : Set (ℂ × ℂ × ℂ) := mordellTornheimMBDomain M (1 / 2) \ mordellTornheimSingularSet
  have hU_open : IsOpen U :=
    (isOpen_mordellTornheimMBDomain M (1 / 2)).inter isOpen_compl_mordellTornheimSingularSet
  have hdiff := (differentiableOn_mordellTornheimMB hM (by norm_num) (by norm_num) s₀
    ⟨hs₀_dom, hs₀⟩).differentiableAt (hU_open.mem_nhds ⟨hs₀_dom, hs₀⟩)
  have heq : (fun s : ℂ × ℂ × ℂ ↦ mordellTornheimMB M (1 / 2) s.1 s.2.1 s.2.2) =ᶠ[𝓝 s₀]
      fun s ↦ mordellTornheimZeta s.1 s.2.1 s.2.2 := by
    filter_upwards [hU_open.mem_nhds ⟨hs₀_dom, hs₀⟩] with s hs
    exact (mordellTornheimZeta_eq_mb hM (by norm_num) (by norm_num) hs.1 hs.2).symm
  exact (hdiff.congr_of_eventuallyEq heq.symm).differentiableWithinAt

/-- Matsumoto's Mellin--Barnes representation of `mordellTornheimZeta` on `D_{M, η} \ S_MT`
away from `s₂ = 1, ..., M`. -/
theorem mordellTornheimZeta_eq_mellinBarnes {M : ℕ} (hM : 1 ≤ M) {η : ℝ} (hη0 : 0 < η)
    (hη1 : η < 1) {s₁ s₂ s₃ : ℂ} (hs : (s₁, s₂, s₃) ∈ mordellTornheimMBDomain M η)
    (hs_ns : (s₁, s₂, s₃) ∉ mordellTornheimSingularSet) (hs₂ : ∀ k < M, s₂ ≠ (k + 1 : ℂ)) :
    mordellTornheimZeta s₁ s₂ s₃ = mordellTornheimMBRaw M η s₁ s₂ s₃ := by
  rw [mordellTornheimZeta_eq_mb hM hη0 hη1 hs hs_ns, mordellTornheimMB_eq_raw hs₂]

/-- At `s₃ = 0`, `mordellTornheimZeta s₁ s₂ 0 = riemannZeta s₁ * riemannZeta s₂` away from the
singular hyperplane locus `S_MT`. -/
theorem mordellTornheimZeta_zero_right {s₁ s₂ : ℂ}
    (hs : (s₁, s₂, 0) ∉ mordellTornheimSingularSet) :
    mordellTornheimZeta s₁ s₂ 0 = riemannZeta s₁ * riemannZeta s₂ := by
  let M : ℕ := max 1 (Nat.ceil (max (-s₁.re) (s₂.re - 1)) + 2)
  have hM : 1 ≤ M := le_max_left _ _
  have hs_dom : (s₁, s₂, 0) ∈ mordellTornheimMBDomain M (1 / 2) := by
    have hc := Nat.le_ceil (max (-s₁.re) (s₂.re - 1))
    have hM_ge : max (-s₁.re) (s₂.re - 1) + 2 ≤ (M : ℝ) := by
      have : (Nat.ceil (max (-s₁.re) (s₂.re - 1)) + 2 : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast le_max_right 1 _
      linarith
    have h1 : -s₁.re + 2 ≤ (M : ℝ) := by linarith [le_max_left (-s₁.re) (s₂.re - 1)]
    have h2 : s₂.re - 1 + 2 ≤ (M : ℝ) := by linarith [le_max_right (-s₁.re) (s₂.re - 1)]
    simp only [mem_mordellTornheimMBDomain_iff, zero_re, add_zero]
    exact ⟨by linarith [show (1 : ℝ) ≤ M from by exact_mod_cast hM], by linarith, by linarith⟩
  rw [mordellTornheimZeta_eq_mb hM (by norm_num) (by norm_num) hs_dom hs]
  have hs₂_ne_1 : s₂ ≠ 1 := fun h ↦ hs <| mem_mordellTornheimSingularSet_iff.mpr <|
    Or.inr (Or.inr ⟨0, by simp [h]⟩)
  by_cases hpole : ∃ k₀ ∈ Finset.range M, s₂ = (k₀ + 1 : ℂ)
  · have hch_ne0 : Classical.choose hpole ≠ 0 := fun h0 ↦ by
      have hs2 := (Classical.choose_spec hpole).2
      rw [h0] at hs2; exact hs₂_ne_1 (by simpa using hs2)
    rw [mordellTornheimMB_def, dite_eq_left_of_eq_true (eq_true hpole)]
    dsimp only
    set k' := Classical.choose hpole
    simp only [Complex.Gamma_zero, inv_zero, mul_zero, zero_mul, deriv_const, neg_zero, add_zero,
      zero_add]
    have h0_mem : 0 ∈ (Finset.range M).erase k' :=
      Finset.mem_erase.mpr ⟨hch_ne0.symm, Finset.mem_range.mpr (by omega)⟩
    rw [← Finset.add_sum_erase ((Finset.range M).erase k') _ h0_mem]
    have hsum0 : ∑ k ∈ ((Finset.range M).erase k').erase 0,
        Ring.choose (-(0 : ℂ)) k * riemannZeta (s₁ + 0 + k) * riemannZeta (s₂ - k) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk0 : 0 < k := Nat.pos_of_ne_zero (Finset.mem_erase.mp hk).1
      simp [Ring.choose_zero_pos ℂ hk0]
    simp only [add_zero, neg_zero] at hsum0 ⊢
    simp [hsum0]
  · push Not at hpole
    rw [mordellTornheimMB_eq_raw fun k hk ↦ hpole k (Finset.mem_range.mpr hk),
      mordellTornheimMBRaw_def, Complex.Gamma_zero, div_zero, zero_mul, zero_add, inv_zero,
      zero_mul, add_zero]
    have h0_mem : 0 ∈ Finset.range M := Finset.mem_range.mpr (by omega)
    rw [← Finset.add_sum_erase (Finset.range M) _ h0_mem]
    have hsum0 : ∑ k ∈ (Finset.range M).erase 0,
        Ring.choose (-(0 : ℂ)) k * riemannZeta (s₁ + 0 + k) * riemannZeta (s₂ - k) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk0 : 0 < k := Nat.pos_of_ne_zero (Finset.mem_erase.mp hk).1
      simp [Ring.choose_zero_pos ℂ hk0]
    simp only [add_zero, neg_zero] at hsum0 ⊢
    simp [hsum0]

/-- Sharpness witness for `MultipleZeta.mordellTornheimZeta_zero_right`: at `(0, 2, 0) ∈ S_MT`,
`mordellTornheimZeta 0 2 0 = 0`, whereas `riemannZeta 0 * riemannZeta 2 = -π² / 12 ≠ 0`. -/
theorem mordellTornheimZeta_zero_right_counterexample :
    (0, 2, (0 : ℂ)) ∈ mordellTornheimSingularSet ∧
      mordellTornheimZeta 0 2 0 = 0 ∧
      riemannZeta 0 * riemannZeta 2 = -((Real.pi : ℂ) ^ 2 / 12) ∧
      riemannZeta 0 * riemannZeta 2 ≠ 0 := by
  have hmem : (0, 2, (0 : ℂ)) ∈ mordellTornheimSingularSet :=
    mem_mordellTornheimSingularSet_iff.mpr (Or.inl (by norm_num))
  have hprod : riemannZeta 0 * riemannZeta 2 = -((Real.pi : ℂ) ^ 2 / 12) := by
    rw [riemannZeta_zero, riemannZeta_two]
    ring
  have hne : riemannZeta 0 * riemannZeta 2 ≠ 0 := by
    rw [hprod]
    simp [Real.pi_ne_zero]
  exact ⟨hmem, mordellTornheimZeta_of_mem_singularSet hmem, hprod, hne⟩

end GluingAndZeta

end MultipleZeta
