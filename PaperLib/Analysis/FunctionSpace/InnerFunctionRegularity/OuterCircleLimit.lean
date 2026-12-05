module

public import PaperLib.Analysis.FunctionSpace.InnerFunctionRegularity.FineGridTelescoping

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Outer Circle Vanishing Limit on the Fine Polar Grid

Proves that for any inner function `Θ` on the unit disc, any `z ∈ Metric.ball (0 : ℂ) 1`, and any
`m ≥ 1`, the white-cell outer circle boundary integral `fineOuterCircleSum D` converges to `0`
as `D → ∞`, under standard Lean axioms.

## Main results

- `PaperLib.Analysis.InnerFunctionRegularity.tendsto_fineHalfOuterCircleSum_zero`:
  `fineOuterCircleSum D (garnettFineColor Θ (1 / 2)) (fun ξ ↦ (Θ ξ)⁻¹ / (ξ - z) ^ (m + 1))`
  tends to `0` as `D → ∞`.

## References

- W. S. Cohn, *Radial imbedding theorems for invariant subspaces*, Complex Variables Theory Appl.
  17 (1991), 33–42.
- J. B. Garnett, *Bounded Analytic Functions*, Revised 1st ed., Graduate Texts in Mathematics 236,
  Springer, 2007, Chapter VIII.
-/

public section

namespace PaperLib.Analysis.InnerFunctionRegularity

open Complex Filter Function MeasureTheory Metric Real Set Topology
open PaperLib.Analysis.FunctionSpace.InnerFunctionRegularity
open scoped ENNReal Interval

private noncomputable abbrev M_h : ℕ := fineInnerNRad (1 / 2)

private noncomputable abbrev N_h : ℕ := fineNSub (1 / 2)

private noncomputable abbrev S_h : ℕ := fineNSub (1 / 2)

private noncomputable abbrev r0_h : ℝ := fineCoreRadius (1 / 2)

private lemma hS65 : 65 ≤ S_h := fineNSub_ge (ε := 1 / 2) (by norm_num) (by norm_num)

private lemma hN65 : 65 ≤ N_h := hS65

private lemma hN0 : 0 < N_h := by have := hN65; omega

private lemma hS0 : 0 < S_h := by have := hS65; omega

private noncomputable abbrev pcirc (r θ : ℝ) : ℂ :=
  (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)

private lemma norm_pcirc {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖pcirc r θ‖ = r := by
  rw [pcirc, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr,
    Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma star_pcirc (R θ : ℝ) (hR : R ≠ 0) :
    star (pcirc R θ) = (R : ℂ) ^ 2 / pcirc R θ := by
  have hne : pcirc R θ ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hR) (Complex.exp_ne_zero _)
  rw [eq_div_iff hne]
  have h1 : star (pcirc R θ) * pcirc R θ = (R : ℂ) * (R : ℂ) *
      (Complex.exp (-((θ : ℂ) * Complex.I)) * Complex.exp ((θ : ℂ) * Complex.I)) := by
    simp only [pcirc, star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj,
      map_mul, Complex.conj_I]
    ring_nf
  rw [h1, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one, sq]

/-- For `m ≥ 1`, `0 < R < 1`, and `‖z‖ < R`, the circle integral of
`star (Θ w) / (w - z) ^ (m + 1) dw` along `|w| = R` vanishes identically by conjugation and
Cauchy's theorem. -/
private lemma circleIntegral_conj_inner_eq_zero {Θ : ℂ → ℂ}
    (hΘ : Complex.IsDiskInnerFunction Θ) {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    {z : ℂ} (hz : ‖z‖ < R) {m : ℕ} (hm : 1 ≤ m) :
    ∫ θ in Ioc (0 : ℝ) (2 * Real.pi),
      star (Θ (pcirc R θ)) / (pcirc R θ - z) ^ (m + 1) * (Complex.I * pcirc R θ) = 0 := by
  let H : ℂ → ℂ := fun w ↦
    -((R : ℂ) ^ 2) * w ^ (m - 1) * Θ w / ((R : ℂ) ^ 2 - star z * w) ^ (m + 1)
  have hH_diff : DifferentiableOn ℂ H (closedBall (0 : ℂ) R) := by
    intro w hw
    have hw_norm : ‖w‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hw
    have hw_ball : w ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hw_norm.trans_lt hR1)
    have hden_ne : (R : ℂ) ^ 2 - star z * w ≠ 0 := by
      intro h0
      have heq : (R : ℂ) ^ 2 = star z * w := sub_eq_zero.mp h0
      have hn := congrArg norm heq
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hR0.le, norm_mul, norm_star] at hn
      nlinarith [norm_nonneg w, norm_nonneg z]
    have hnum : DifferentiableAt ℂ (fun ξ ↦ -((R : ℂ) ^ 2) * ξ ^ (m - 1) * Θ ξ) w :=
      ((differentiableAt_const _).mul (differentiableAt_id.pow _)).mul
        (hΘ.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hw_ball))
    have hden : DifferentiableAt ℂ (fun ξ ↦ ((R : ℂ) ^ 2 - star z * ξ) ^ (m + 1)) w :=
      ((differentiableAt_const _).sub ((differentiableAt_const _).mul differentiableAt_id)).pow _
    exact (hnum.div hden (pow_ne_zero _ hden_ne)).differentiableWithinAt
  have hci : ∮ w in C(0, R), H w = 0 :=
    Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hR0.le countable_empty
      hH_diff.continuousOn fun w hw ↦
        (hH_diff.mono ball_subset_closedBall).differentiableAt (isOpen_ball.mem_nhds hw.1)
  have hconj : star (∫ θ in Ioc (0 : ℝ) (2 * Real.pi),
      star (Θ (pcirc R θ)) / (pcirc R θ - z) ^ (m + 1) * (Complex.I * pcirc R θ)) =
      ∮ w in C(0, R), H w := by
    rw [Complex.star_def, ← integral_conj, circleIntegral,
      intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    refine setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
    set w := pcirc R θ
    have hw_ne : w ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hR0.ne') (Complex.exp_ne_zero _)
    have hws : star w = (R : ℂ) ^ 2 / w := star_pcirc R θ hR0.ne'
    have hpow : w ^ (m + 1) = w ^ (m - 1) * w ^ 2 := by
      rw [← pow_add]; congr 1; omega
    have hcm : circleMap 0 R θ = w := by simp [circleMap, w, pcirc]
    have hdcm : deriv (circleMap 0 R) θ = Complex.I * w := by
      rw [deriv_circleMap, hcm]; ring
    rw [hdcm, hcm, smul_eq_mul]
    simp only [map_mul, map_div₀, map_pow, map_sub, Complex.conj_I,
      RingHomCompTriple.comp_apply, RingHom.id_apply]
    change Θ w / (star w - star z) ^ (m + 1) * (-Complex.I * star w) = Complex.I * w * H w
    rw [hws]
    have hsub : (R : ℂ) ^ 2 / w - star z = ((R : ℂ) ^ 2 - star z * w) / w := by
      field_simp [hw_ne]
    rw [hsub, div_pow, div_div_eq_mul_div, hpow]
    dsimp only [H]
    field_simp [hw_ne]
  have hstar0 : star (∫ θ in Ioc (0 : ℝ) (2 * Real.pi),
      star (Θ (pcirc R θ)) / (pcirc R θ - z) ^ (m + 1) * (Complex.I * pcirc R θ)) = 0 :=
    hconj.trans hci
  simpa using congrArg star hstar0

private lemma fineOuterCircleSum_eq_setIntegral (D : ℕ)
    (col : GarnettFineCell M_h N_h S_h → Bool) (g : ℂ → ℂ)
    (hint : ∀ (k : Fin (32 * 2 ^ D)) (j : Fin (2 * S_h)),
      col (.outer ⟨D, k.1, k.isLt⟩ ⟨N_h - 1, Nat.sub_lt hN0 zero_lt_one⟩ j) = false →
      IntegrableOn (fun θ : ℝ ↦ g (pcirc (fineOuterRadius D) θ) *
          (Complex.I * pcirc (fineOuterRadius D) θ))
        (Ioc ((⟨D, k.1, k.isLt⟩ : Complex.GarnettDyadicBox).angleLeft +
            (j.1 : ℝ) * fineOuterAngStep (⟨D, k.1, k.isLt⟩ : Complex.GarnettDyadicBox) S_h)
          ((⟨D, k.1, k.isLt⟩ : Complex.GarnettDyadicBox).angleLeft +
            ((j.1 : ℝ) + 1) *
              fineOuterAngStep (⟨D, k.1, k.isLt⟩ : Complex.GarnettDyadicBox) S_h)) volume) :
    let wCell (k : Fin (32 * 2 ^ D)) (j : Fin (2 * S_h)) : ℂ :=
      if col (.outer ⟨D, k.1, k.isLt⟩ ⟨N_h - 1, Nat.sub_lt hN0 zero_lt_one⟩ j) = false
      then 1 else 0
    let ind : ℝ → ℂ := fun θ ↦
      ∑ k : Fin (32 * 2 ^ D), ∑ j : Fin (2 * S_h),
        (Ioc ((⟨D, k.1, k.isLt⟩ : Complex.GarnettDyadicBox).angleLeft +
            (j.1 : ℝ) * fineOuterAngStep (⟨D, k.1, k.isLt⟩ : Complex.GarnettDyadicBox) S_h)
          ((⟨D, k.1, k.isLt⟩ : Complex.GarnettDyadicBox).angleLeft +
            ((j.1 : ℝ) + 1) *
              fineOuterAngStep (⟨D, k.1, k.isLt⟩ : Complex.GarnettDyadicBox) S_h)).indicator
          (fun _ ↦ wCell k j) θ
    fineOuterCircleSum D col g =
      ∫ θ in Ioc (0 : ℝ) (2 * Real.pi),
        ind θ * (g (pcirc (fineOuterRadius D) θ) *
          (Complex.I * pcirc (fineOuterRadius D) θ)) := by
  intro wCell ind
  set R := fineOuterRadius D
  let Φ : ℝ → ℂ := fun θ ↦ g (pcirc R θ) * (Complex.I * pcirc R θ)
  let I : Fin (32 * 2 ^ D) → Fin (2 * S_h) → Set ℝ := fun k j ↦
    Ioc ((⟨D, k.1, k.isLt⟩ : Complex.GarnettDyadicBox).angleLeft +
        (j.1 : ℝ) * fineOuterAngStep (⟨D, k.1, k.isLt⟩ : Complex.GarnettDyadicBox) S_h)
      ((⟨D, k.1, k.isLt⟩ : Complex.GarnettDyadicBox).angleLeft +
        ((j.1 : ℝ) + 1) * fineOuterAngStep (⟨D, k.1, k.isLt⟩ : Complex.GarnettDyadicBox) S_h)
  have hI_sub : ∀ k j, I k j ⊆ Ioc (0 : ℝ) (2 * Real.pi) := fun k j θ ⟨h1, h2⟩ ↦ by
    set b : Complex.GarnettDyadicBox := ⟨D, k.1, k.isLt⟩
    have hstep_nn : 0 ≤ fineOuterAngStep b S_h := by
      rw [fineOuterAngStep_def, Complex.GarnettDyadicBox.width_def]
      positivity
    have hlo_nn : 0 ≤ b.angleLeft := by
      rw [Complex.GarnettDyadicBox.angleLeft_def, Complex.GarnettDyadicBox.width_def]; positivity
    have hhi_le : b.angleLeft + ((j.1 : ℝ) + 1) * fineOuterAngStep b S_h ≤ 2 * Real.pi := by
      rw [Complex.GarnettDyadicBox.angleLeft_def, fineOuterAngStep_def,
        Complex.GarnettDyadicBox.width_def]
      have hj_le : (j.1 : ℝ) + 1 ≤ 2 * (S_h : ℝ) := by exact_mod_cast j.isLt
      have hk_le : (k.1 : ℝ) + 1 ≤ 32 * (2 : ℝ) ^ D := by exact_mod_cast k.isLt
      have hSpos : (0 : ℝ) < (S_h : ℝ) := Nat.cast_pos.mpr hS0
      have h1 : ((j.1 : ℝ) + 1) * (2 * Real.pi / (32 * (2 : ℝ) ^ D) / (2 * (S_h : ℝ))) ≤
          2 * Real.pi / (32 * (2 : ℝ) ^ D) := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        have : 0 ≤ 2 * Real.pi / (32 * (2 : ℝ) ^ D) := by positivity
        nlinarith
      have h2 : ((k.1 : ℝ) + 1) * (2 * Real.pi / (32 * (2 : ℝ) ^ D)) ≤ 2 * Real.pi := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith [Real.pi_pos]
      dsimp only [b]; linarith
    exact ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) j.1], h2.trans hhi_le⟩
  have hterm : ∀ k j,
      wCell k j * subarcIntegral (.circular R
        ((⟨D, k.1, k.isLt⟩ : Complex.GarnettDyadicBox).angleLeft +
          (j.1 : ℝ) * fineOuterAngStep (⟨D, k.1, k.isLt⟩ : Complex.GarnettDyadicBox) S_h)
        ((⟨D, k.1, k.isLt⟩ : Complex.GarnettDyadicBox).angleLeft +
          ((j.1 : ℝ) + 1) *
            fineOuterAngStep (⟨D, k.1, k.isLt⟩ : Complex.GarnettDyadicBox) S_h)) g =
      ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), (I k j).indicator (fun _ ↦ wCell k j) θ * Φ θ := by
    intro k j
    set b : Complex.GarnettDyadicBox := ⟨D, k.1, k.isLt⟩
    have hle : b.angleLeft + (j.1 : ℝ) * fineOuterAngStep b S_h ≤
        b.angleLeft + ((j.1 : ℝ) + 1) * fineOuterAngStep b S_h := by
      have : 0 ≤ fineOuterAngStep b S_h := by
        rw [fineOuterAngStep_def, Complex.GarnettDyadicBox.width_def]
        positivity
      linarith
    have hmul_ind : (fun θ ↦ (I k j).indicator (fun _ ↦ wCell k j) θ * Φ θ) =
        (I k j).indicator (fun θ ↦ wCell k j * Φ θ) := by
      ext θ; by_cases h : θ ∈ I k j <;> simp [h]
    symm
    rw [hmul_ind, setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr (hI_sub k j),
      integral_const_mul]
    rw [subarcIntegral_circular]
    rw [intervalIntegral.integral_of_le hle]
  have hint_term : ∀ k j, IntegrableOn (fun θ ↦ (I k j).indicator (fun _ ↦ wCell k j) θ * Φ θ)
      (Ioc (0 : ℝ) (2 * Real.pi)) volume := by
    intro k j
    by_cases hc : col (.outer ⟨D, k.1, k.isLt⟩ ⟨N_h - 1, Nat.sub_lt hN0 zero_lt_one⟩ j) = false
    · have hmul_ind : (fun θ ↦ (I k j).indicator (fun _ ↦ wCell k j) θ * Φ θ) =
          (I k j).indicator (fun θ ↦ wCell k j * Φ θ) := by
        ext θ; by_cases h : θ ∈ I k j <;> simp [h]
      rw [hmul_ind, IntegrableOn, integrable_indicator_iff measurableSet_Ioc, IntegrableOn,
        Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr (hI_sub k j)]
      exact (hint k j hc).const_mul _
    · have hw0 : wCell k j = 0 := by simp [wCell, hc]
      simp [hw0]
  rw [fineOuterCircleSum_eq hN0 D]
  change (∑ k : Fin (32 * 2 ^ D), ∑ j : Fin (2 * S_h),
      wCell k j * subarcIntegral (.circular R _ _) g) = _
  simp_rw [hterm]
  have hsum_j : ∀ k, (∑ j : Fin (2 * S_h), ∫ θ in Ioc (0 : ℝ) (2 * Real.pi),
        (I k j).indicator (fun _ ↦ wCell k j) θ * Φ θ) =
      ∫ θ in Ioc (0 : ℝ) (2 * Real.pi),
        ∑ j : Fin (2 * S_h), (I k j).indicator (fun _ ↦ wCell k j) θ * Φ θ := fun k ↦
    (integral_finsetSum _ fun j _ ↦ hint_term k j).symm
  simp_rw [hsum_j]
  rw [← integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun j _ ↦ hint_term k j]
  refine setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
  dsimp only [ind]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_mul]

/-- The outer circle white-cell integral converges to `0` as `D → ∞` for every inner function `Θ`,
`z ∈ 𝔻`, and `m ≥ 1`. -/
theorem tendsto_fineHalfOuterCircleSum_zero {Θ : ℂ → ℂ} (hΘ : Complex.IsDiskInnerFunction Θ)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun D : ℕ ↦
      fineOuterCircleSum D (garnettFineColor Θ (1 / 2))
        (fun ξ ↦ (Θ ξ)⁻¹ / (ξ - z) ^ (m + 1))) atTop (nhds 0) := by
  let col := garnettFineColor Θ (1 / 2)
  let g : ℂ → ℂ := fun ξ ↦ (Θ ξ)⁻¹ / (ξ - z) ^ (m + 1)
  have hε₀ : (0 : ℝ) < 1 / 2 := by norm_num
  have hε₁ : (1 / 2 : ℝ) < 1 := by norm_num
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hz_gap : 0 < (1 - ‖z‖) / 2 := by linarith
  have hR_ev : ∀ᶠ D : ℕ in atTop, (1 + ‖z‖) / 2 ≤ fineOuterRadius D := by
    have hlt : (1 + ‖z‖) / 2 < 1 := by linarith
    exact (tendsto_fineOuterRadius_nhdsWithin.mono_right nhdsWithin_le_nhds).eventually
      (Ici_mem_nhds hlt)
  obtain ⟨D₀, hD₀⟩ := Filter.eventually_atTop.mp hR_ev
  let angStep (D : ℕ) : ℝ := 2 * Real.pi / (32 * (2 : ℝ) ^ D * (2 * (S_h : ℝ)))
  let isWhite (D : ℕ) (k : Fin (32 * 2 ^ D)) (j : Fin (2 * S_h)) : Bool :=
    col (.outer ⟨D, k.1, k.isLt⟩ ⟨N_h - 1, Nat.sub_lt hN0 zero_lt_one⟩ j)
  let ind (D : ℕ) (θ : ℝ) : ℂ :=
    ∑ k : Fin (32 * 2 ^ D), ∑ j : Fin (2 * S_h),
      (Ioc ((⟨D, k.1, k.isLt⟩ : Complex.GarnettDyadicBox).angleLeft +
          (j.1 : ℝ) * fineOuterAngStep (⟨D, k.1, k.isLt⟩ : Complex.GarnettDyadicBox) S_h)
        ((⟨D, k.1, k.isLt⟩ : Complex.GarnettDyadicBox).angleLeft +
          ((j.1 : ℝ) + 1) *
            fineOuterAngStep (⟨D, k.1, k.isLt⟩ : Complex.GarnettDyadicBox) S_h)).indicator
        (fun _ ↦ if isWhite D k j = false then (1 : ℂ) else 0) θ
  have hind_props : ∀ (D : ℕ) (θ : ℝ), θ ∈ Ioc (0 : ℝ) (2 * Real.pi) →
      ∃ (k : Fin (32 * 2 ^ D)) (j : Fin (2 * S_h)),
        pcirc (fineOuterRadius D) θ ∈
          (GarnettFineCell.outer (M_rad := M_h) (N_rad := N_h) (N_sub := S_h)
            ⟨D, k.1, k.isLt⟩ ⟨N_h - 1, Nat.sub_lt hN0 zero_lt_one⟩ j).cellSet r0_h ∧
        ind D θ = if isWhite D k j = false then 1 else 0 := by
    intro D θ ⟨hθ0, hθ2⟩
    have hS0' := hS0
    have hSpos : (0 : ℝ) < (S_h : ℝ) := Nat.cast_pos.mpr hS0'
    set Ntot : ℕ := 32 * 2 ^ D * (2 * S_h)
    have hstep_pos : 0 < angStep D := by dsimp [angStep]; positivity
    let x := θ / angStep D
    have hx0 : 0 < x := div_pos hθ0 hstep_pos
    have hx_le : x ≤ (Ntot : ℝ) := by
      dsimp [x, angStep, Ntot]
      rw [div_div_eq_mul_div, div_le_iff₀ (by positivity)]
      push_cast
      have hpos : 0 < 32 * (2 : ℝ) ^ D * (2 * (S_h : ℝ)) := by positivity
      nlinarith [Real.pi_pos]
    let m_idx := Nat.ceil x - 1
    have hceil_pos : 1 ≤ Nat.ceil x := Nat.one_le_iff_ne_zero.mpr (by
      intro h0; exact not_le.mpr hx0 (Nat.ceil_eq_zero.mp h0))
    have hceil_le : Nat.ceil x ≤ Ntot := Nat.ceil_le.mpr hx_le
    have hm_lt : m_idx < Ntot := by omega
    have hm_lo : (m_idx : ℝ) * angStep D < θ := by
      have h1 : (m_idx : ℝ) < x := Nat.lt_ceil.mp (by omega)
      exact (lt_div_iff₀ hstep_pos).mp h1
    have hm_hi : θ ≤ ((m_idx : ℝ) + 1) * angStep D := by
      have h1 : x ≤ (m_idx : ℝ) + 1 := by
        have : (m_idx : ℝ) + 1 = (Nat.ceil x : ℝ) := by
          dsimp [m_idx]; rw [Nat.cast_sub hceil_pos]; push_cast; ring
        rw [this]; exact Nat.le_ceil x
      exact (div_le_iff₀ hstep_pos).mp h1
    let k₀ : Fin (32 * 2 ^ D) := ⟨m_idx / (2 * S_h),
      (Nat.div_lt_iff_lt_mul (by omega)).mpr (by simpa [Ntot, mul_comm] using hm_lt)⟩
    let j₀ : Fin (2 * S_h) := ⟨m_idx % (2 * S_h), Nat.mod_lt _ (by omega)⟩
    have hbox_eq : ∀ (k : Fin (32 * 2 ^ D)) (j : Fin (2 * S_h)),
        (⟨D, k.1, k.isLt⟩ : Complex.GarnettDyadicBox).angleLeft +
          (j.1 : ℝ) * fineOuterAngStep (⟨D, k.1, k.isLt⟩ : Complex.GarnettDyadicBox) S_h =
          ((k.1 * (2 * S_h) + j.1 : ℕ) : ℝ) * angStep D ∧
        (⟨D, k.1, k.isLt⟩ : Complex.GarnettDyadicBox).angleLeft +
          ((j.1 : ℝ) + 1) *
            fineOuterAngStep (⟨D, k.1, k.isLt⟩ : Complex.GarnettDyadicBox) S_h =
          (((k.1 * (2 * S_h) + j.1 : ℕ) : ℝ) + 1) * angStep D := fun k j ↦ by
      rw [Complex.GarnettDyadicBox.angleLeft_def, fineOuterAngStep_def,
        Complex.GarnettDyadicBox.width_def]
      dsimp [angStep]; push_cast
      have hS_ne : (S_h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS0'.ne'
      have h2_ne : (2 : ℝ) ^ D ≠ 0 := pow_ne_zero D two_ne_zero
      constructor
      · field_simp [hS_ne, h2_ne]
      · field_simp [hS_ne, h2_ne]; ring
    have hidx₀ : k₀.1 * (2 * S_h) + j₀.1 = m_idx := by
      dsimp [k₀, j₀]; linarith [Nat.div_add_mod m_idx (2 * S_h)]
    refine ⟨k₀, j₀, ?_, ?_⟩
    · rw [fineCell_cellSet_outer]
      rw [Complex.mem_garnettPolarBox_iff]
      set b := (⟨D, k₀.1, k₀.isLt⟩ : Complex.GarnettDyadicBox)
      have hN1 : 1 ≤ N_h := by have := hN0; omega
      have hrad_hi : b.radLo + (((N_h - 1 : ℕ) : ℝ) + 1) * fineOuterRadStep b N_h =
          fineOuterRadius D := by
        rw [fineOuterRadius_def, Nat.cast_sub hN1,
          fineOuterRadStep_def, Complex.GarnettDyadicBox.radLo_def,
          Complex.GarnettDyadicBox.width_def]
        dsimp [b]; push_cast
        field_simp [Nat.cast_ne_zero.mpr hN0.ne', pow_ne_zero D two_ne_zero]; ring
      have hrad_lo : b.radLo + ((N_h - 1 : ℕ) : ℝ) * fineOuterRadStep b N_h ≤
          fineOuterRadius D := by
        rw [← hrad_hi]; linarith [fineOuterRadStep_nonneg b N_h]
      refine ⟨fineOuterRadius D, ⟨hrad_lo, hrad_hi.symm.le⟩, θ, ?_, rfl⟩
      rw [(hbox_eq k₀ j₀).1, (hbox_eq k₀ j₀).2, hidx₀]
      exact ⟨hm_lo.le, hm_hi⟩
    · dsimp only [ind]
      have hnot_of_ne : ∀ (k : Fin (32 * 2 ^ D)) (j : Fin (2 * S_h)),
          k.1 * (2 * S_h) + j.1 ≠ m_idx →
          θ ∉ Ioc ((⟨D, k.1, k.isLt⟩ : Complex.GarnettDyadicBox).angleLeft +
              (j.1 : ℝ) * fineOuterAngStep (⟨D, k.1, k.isLt⟩ : Complex.GarnettDyadicBox) S_h)
            ((⟨D, k.1, k.isLt⟩ : Complex.GarnettDyadicBox).angleLeft +
              ((j.1 : ℝ) + 1) *
                fineOuterAngStep (⟨D, k.1, k.isLt⟩ : Complex.GarnettDyadicBox) S_h) := by
        intro k j hne
        rw [(hbox_eq k j).1, (hbox_eq k j).2]; rintro ⟨h1, h2⟩
        have hlt_or : k.1 * (2 * S_h) + j.1 + 1 ≤ m_idx ∨
            m_idx + 1 ≤ k.1 * (2 * S_h) + j.1 := by omega
        rcases hlt_or with hlt | hgt
        · have : ((k.1 * (2 * S_h) + j.1 : ℕ) : ℝ) + 1 ≤ (m_idx : ℝ) := by exact_mod_cast hlt
          nlinarith
        · have : ((m_idx : ℝ) + 1) ≤ ((k.1 * (2 * S_h) + j.1 : ℕ) : ℝ) := by exact_mod_cast hgt
          nlinarith
      rw [Finset.sum_eq_single k₀]
      · rw [Finset.sum_eq_single j₀]
        · have hmem : θ ∈ Ioc
              ((⟨D, k₀.1, k₀.isLt⟩ : Complex.GarnettDyadicBox).angleLeft +
                (j₀.1 : ℝ) *
                  fineOuterAngStep (⟨D, k₀.1, k₀.isLt⟩ : Complex.GarnettDyadicBox) S_h)
              ((⟨D, k₀.1, k₀.isLt⟩ : Complex.GarnettDyadicBox).angleLeft +
                ((j₀.1 : ℝ) + 1) *
                  fineOuterAngStep (⟨D, k₀.1, k₀.isLt⟩ : Complex.GarnettDyadicBox) S_h) := by
            rw [(hbox_eq k₀ j₀).1, (hbox_eq k₀ j₀).2, hidx₀]; exact ⟨hm_lo, hm_hi⟩
          simp [Set.indicator_of_mem hmem]
        · intro j _ hj
          have hne : k₀.1 * (2 * S_h) + j.1 ≠ m_idx := fun heq ↦ hj (Fin.ext (by omega))
          simp [Set.indicator_of_notMem (hnot_of_ne k₀ j hne)]
        · intro h; exact absurd (Finset.mem_univ j₀) h
      · intro k _ hk
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hne : k.1 * (2 * S_h) + j.1 ≠ m_idx := by
          intro heq; apply hk; apply Fin.ext
          have h1' : (k.1 * (2 * S_h) + j.1) / (2 * S_h) = k.1 := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt j.isLt,
              zero_add]
          have h2' : (k₀.1 * (2 * S_h) + j₀.1) / (2 * S_h) = k₀.1 := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt j₀.isLt,
              zero_add]
          have hdiv := congrArg (· / (2 * S_h)) (heq.trans hidx₀.symm)
          rw [h1', h2'] at hdiv; exact hdiv
        simp [Set.indicator_of_notMem (hnot_of_ne k j hne)]
      · intro h; exact absurd (Finset.mem_univ k₀) h
  let F : ℕ → ℝ → ℂ := fun n θ ↦
    let D := n + D₀
    let R := fineOuterRadius D
    (ind D θ * (Θ (pcirc R θ))⁻¹ - star (Θ (pcirc R θ))) /
      (pcirc R θ - z) ^ (m + 1) * (Complex.I * pcirc R θ)
  have hF_eq : ∀ n : ℕ, fineOuterCircleSum (n + D₀) col g =
      ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), F n θ := by
    intro n
    set D := n + D₀
    set R := fineOuterRadius D
    have hR_ge : (1 + ‖z‖) / 2 ≤ R := hD₀ D (Nat.le_add_left D₀ n)
    have hR0 : 0 < R := by linarith [norm_nonneg z]
    have hR1 : R < 1 := fineOuterRadius_lt_one D
    have hzR : ‖z‖ < R := by linarith
    have hint_g : ∀ (k : Fin (32 * 2 ^ D)) (j : Fin (2 * S_h)),
        isWhite D k j = false →
        IntegrableOn (fun θ : ℝ ↦ g (pcirc R θ) * (Complex.I * pcirc R θ))
          (Ioc ((⟨D, k.1, k.isLt⟩ : Complex.GarnettDyadicBox).angleLeft +
              (j.1 : ℝ) * fineOuterAngStep (⟨D, k.1, k.isLt⟩ : Complex.GarnettDyadicBox) S_h)
            ((⟨D, k.1, k.isLt⟩ : Complex.GarnettDyadicBox).angleLeft +
              ((j.1 : ℝ) + 1) *
                fineOuterAngStep (⟨D, k.1, k.isLt⟩ : Complex.GarnettDyadicBox) S_h)) volume := by
      intro k j hc
      set b := (⟨D, k.1, k.isLt⟩ : Complex.GarnettDyadicBox)
      have hN1 : 1 ≤ N_h := by have := hN0; omega
      have hcont : ContinuousOn (fun θ : ℝ ↦ g (pcirc R θ) * (Complex.I * pcirc R θ))
          (Icc (b.angleLeft + (j.1 : ℝ) * fineOuterAngStep b S_h)
            (b.angleLeft + ((j.1 : ℝ) + 1) * fineOuterAngStep b S_h)) := by
        have hΘc : ContinuousOn (fun θ : ℝ ↦ Θ (pcirc R θ))
            (Icc (b.angleLeft + (j.1 : ℝ) * fineOuterAngStep b S_h)
              (b.angleLeft + ((j.1 : ℝ) + 1) * fineOuterAngStep b S_h)) :=
          hΘ.differentiableOn.continuousOn.comp (by fun_prop) fun θ _ ↦
            mem_ball_zero_iff.mpr (by rw [norm_pcirc hR0.le]; exact hR1)
        refine (((hΘc.inv₀ fun θ hθ ↦ ?_).div
          (((by fun_prop : ContinuousOn (fun θ : ℝ ↦ pcirc R θ) _).sub
            continuousOn_const).pow (m + 1)) fun θ _ ↦ ?_)).mul (by fun_prop)
        · have hrad_hi : b.radLo + (((N_h - 1 : ℕ) : ℝ) + 1) * fineOuterRadStep b N_h = R := by
            rw [show R = fineOuterRadius D from rfl, fineOuterRadius_def, Nat.cast_sub hN1,
              fineOuterRadStep_def, Complex.GarnettDyadicBox.radLo_def,
              Complex.GarnettDyadicBox.width_def]
            dsimp [b]; push_cast
            field_simp [Nat.cast_ne_zero.mpr hN0.ne', pow_ne_zero D two_ne_zero]; ring
          have hmem : pcirc R θ ∈
              (GarnettFineCell.outer (M_rad := M_h) (N_rad := N_h) (N_sub := S_h)
                b ⟨N_h - 1, Nat.sub_lt hN0 zero_lt_one⟩ j).cellSet r0_h := by
            rw [fineCell_cellSet_outer]
            rw [Complex.mem_garnettPolarBox_iff]
            refine ⟨R, ⟨by rw [← hrad_hi]; linarith [fineOuterRadStep_nonneg b N_h],
              hrad_hi.symm.le⟩, θ, hθ, rfl⟩
          have hgt := garnettFineColor_false_norm_gt hΘ.differentiableOn
            (fun u hu ↦ hΘ.norm_le_one hu) hε₀ hε₁ hc hmem
          intro h0; rw [h0, norm_zero] at hgt; linarith
        · refine pow_ne_zero _ (sub_ne_zero.mpr fun h0 ↦ ?_)
          have hn := congrArg norm h0; rw [norm_pcirc hR0.le] at hn; linarith
      exact (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hsum_eq := fineOuterCircleSum_eq_setIntegral D col g hint_g
    have h0_conj := circleIntegral_conj_inner_eq_zero hΘ hR0 hR1 hzR hm
    have hint_conj : IntegrableOn (fun θ : ℝ ↦
        star (Θ (pcirc R θ)) / (pcirc R θ - z) ^ (m + 1) * (Complex.I * pcirc R θ))
        (Ioc (0 : ℝ) (2 * Real.pi)) volume := by
      have hcont : ContinuousOn (fun θ : ℝ ↦
          star (Θ (pcirc R θ)) / (pcirc R θ - z) ^ (m + 1) * (Complex.I * pcirc R θ))
          (Icc (0 : ℝ) (2 * Real.pi)) := by
        have hΘc : ContinuousOn (fun θ : ℝ ↦ Θ (pcirc R θ)) (Icc (0 : ℝ) (2 * Real.pi)) :=
          hΘ.differentiableOn.continuousOn.comp (by fun_prop) fun θ _ ↦
            mem_ball_zero_iff.mpr (by rw [norm_pcirc hR0.le]; exact hR1)
        refine ((continuous_star.comp_continuousOn hΘc).div
          (((by fun_prop : ContinuousOn (fun θ : ℝ ↦ pcirc R θ) _).sub
            continuousOn_const).pow (m + 1)) fun θ _ ↦ ?_).mul (by fun_prop)
        refine pow_ne_zero _ (sub_ne_zero.mpr fun h0 ↦ ?_)
        have hn := congrArg norm h0; rw [norm_pcirc hR0.le] at hn; linarith
      exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hint_white : IntegrableOn (fun θ : ℝ ↦ ind D θ *
        (g (pcirc R θ) * (Complex.I * pcirc R θ))) (Ioc (0 : ℝ) (2 * Real.pi)) volume := by
      have hp_m : Measurable (fun θ : ℝ ↦ pcirc R θ) :=
        (by fun_prop : Continuous (fun θ : ℝ ↦ pcirc R θ)).measurable
      have hmeas : AEStronglyMeasurable (fun θ : ℝ ↦ ind D θ *
          (g (pcirc R θ) * (Complex.I * pcirc R θ)))
          (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) := by
        have hind_m : Measurable (ind D) := by
          refine Finset.measurable_sum _ fun k _ ↦ Finset.measurable_sum _ fun j _ ↦ ?_
          exact measurable_const.indicator measurableSet_Ioc
        have hΘ_m : Measurable (fun θ : ℝ ↦ Θ (pcirc R θ)) :=
          (hΘ.differentiableOn.continuousOn.comp_continuous (by fun_prop) fun θ ↦
            mem_ball_zero_iff.mpr (by rw [norm_pcirc hR0.le]; exact hR1)).measurable
        exact (hind_m.mul ((hΘ_m.inv.div ((hp_m.sub measurable_const).pow_const _)).mul
          (measurable_const.mul hp_m))).aestronglyMeasurable
      refine Integrable.mono' (integrableOn_const (C := 16 / ((1 - ‖z‖) / 2) ^ (m + 1))
        (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)) hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
      obtain ⟨k, j, hmem, hind_eq⟩ := hind_props D θ hθ
      rw [hind_eq]
      by_cases hc : isWhite D k j = false
      · simp only [hc, ↓reduceIte, one_mul, g, norm_mul, norm_div, norm_inv, norm_pow,
          Complex.norm_I, norm_pcirc hR0.le]
        have hgt := garnettFineColor_false_norm_gt hΘ.differentiableOn
          (fun u hu ↦ hΘ.norm_le_one hu) hε₀ hε₁ hc hmem
        have hinv_le : ‖Θ (pcirc R θ)‖⁻¹ ≤ 16 := by
          rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
        have hsub_ge : (1 - ‖z‖) / 2 ≤ ‖pcirc R θ - z‖ := by
          have := norm_sub_norm_le (pcirc R θ) z; rw [norm_pcirc hR0.le] at this; linarith
        have hpow_ge : ((1 - ‖z‖) / 2) ^ (m + 1) ≤ ‖pcirc R θ - z‖ ^ (m + 1) :=
          pow_le_pow_left₀ hz_gap.le hsub_ge _
        have hdiv : ‖Θ (pcirc R θ)‖⁻¹ / ‖pcirc R θ - z‖ ^ (m + 1) ≤
            16 / ((1 - ‖z‖) / 2) ^ (m + 1) :=
          div_le_div₀ (by norm_num) hinv_le (pow_pos hz_gap _) hpow_ge
        nlinarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 16) (pow_nonneg hz_gap.le (m + 1))]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc, zero_mul, norm_zero]
        exact div_nonneg (by norm_num) (pow_nonneg hz_gap.le (m + 1))
    have hsub_eq : (∫ θ in Ioc (0 : ℝ) (2 * Real.pi),
          ind D θ * (g (pcirc R θ) * (Complex.I * pcirc R θ))) =
        (∫ θ in Ioc (0 : ℝ) (2 * Real.pi),
          ind D θ * (g (pcirc R θ) * (Complex.I * pcirc R θ))) -
        (∫ θ in Ioc (0 : ℝ) (2 * Real.pi),
          star (Θ (pcirc R θ)) / (pcirc R θ - z) ^ (m + 1) * (Complex.I * pcirc R θ)) := by
      rw [h0_conj, sub_zero]
    rw [hsum_eq, hsub_eq, ← integral_sub hint_white hint_conj]
    refine setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
    dsimp only [F, g, D, R]; ring
  suffices hF_lim : Tendsto (fun n : ℕ ↦ ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), F n θ)
      atTop (nhds 0) by
    rw [← tendsto_add_atTop_iff_nat D₀]
    exact hF_lim.congr fun n ↦ (hF_eq n).symm
  have h_bound : IntegrableOn (fun _ : ℝ ↦ (17 : ℝ) / ((1 - ‖z‖) / 2) ^ (m + 1))
      (Ioc (0 : ℝ) (2 * Real.pi)) volume :=
    integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hF_meas : ∀ n, AEStronglyMeasurable (F n)
      (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) := fun n ↦ by
    set D := n + D₀
    set R := fineOuterRadius D
    have hR0 : 0 < R := by linarith [hD₀ D (Nat.le_add_left D₀ n), norm_nonneg z]
    have hR1 : R < 1 := fineOuterRadius_lt_one D
    have hind_m : Measurable (ind D) := by
      refine Finset.measurable_sum _ fun k _ ↦ Finset.measurable_sum _ fun j _ ↦ ?_
      exact measurable_const.indicator measurableSet_Ioc
    have hΘ_m : Measurable (fun θ : ℝ ↦ Θ (pcirc R θ)) :=
      (hΘ.differentiableOn.continuousOn.comp_continuous (by fun_prop) fun θ ↦
        mem_ball_zero_iff.mpr (by rw [norm_pcirc hR0.le]; exact hR1)).measurable
    have hp_m : Measurable (fun θ : ℝ ↦ pcirc R θ) :=
      (by fun_prop : Continuous (fun θ : ℝ ↦ pcirc R θ)).measurable
    exact ((((hind_m.mul hΘ_m.inv).sub (continuous_star.measurable.comp hΘ_m)).div
      ((hp_m.sub measurable_const).pow_const _)).mul
        (measurable_const.mul hp_m)).aestronglyMeasurable
  have hF_le : ∀ n, ∀ᵐ θ ∂volume.restrict (Ioc (0 : ℝ) (2 * Real.pi)),
      ‖F n θ‖ ≤ 17 / ((1 - ‖z‖) / 2) ^ (m + 1) := fun n ↦ by
    set D := n + D₀
    set R := fineOuterRadius D
    have hR_ge : (1 + ‖z‖) / 2 ≤ R := hD₀ D (Nat.le_add_left D₀ n)
    have hR0 : 0 < R := by linarith [norm_nonneg z]
    have hR1 : R < 1 := fineOuterRadius_lt_one D
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    obtain ⟨k, j, hmem, hind_eq⟩ := hind_props D θ hθ
    have hΘ_le : ‖Θ (pcirc R θ)‖ ≤ 1 :=
      hΘ.norm_le_one (mem_ball_zero_iff.mpr (by rw [norm_pcirc hR0.le]; exact hR1))
    have hnum_le : ‖ind D θ * (Θ (pcirc R θ))⁻¹ - star (Θ (pcirc R θ))‖ ≤ 17 := by
      rw [hind_eq]
      by_cases hc : isWhite D k j = false
      · simp only [hc, ↓reduceIte, one_mul]
        have hgt := garnettFineColor_false_norm_gt hΘ.differentiableOn
          (fun u hu ↦ hΘ.norm_le_one hu) hε₀ hε₁ hc hmem
        have hinv_le : ‖(Θ (pcirc R θ))⁻¹‖ ≤ 16 := by
          rw [norm_inv, inv_le_iff_one_le_mul₀ (by linarith)]; linarith
        calc ‖(Θ (pcirc R θ))⁻¹ - star (Θ (pcirc R θ))‖
            ≤ ‖(Θ (pcirc R θ))⁻¹‖ + ‖star (Θ (pcirc R θ))‖ := norm_sub_le _ _
          _ ≤ 16 + 1 := by rw [norm_star]; linarith
          _ = 17 := by norm_num
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc, zero_mul, zero_sub, norm_neg, norm_star]
        linarith
    have hsub_ge : (1 - ‖z‖) / 2 ≤ ‖pcirc R θ - z‖ := by
      have := norm_sub_norm_le (pcirc R θ) z; rw [norm_pcirc hR0.le] at this; linarith
    have hpow_ge : ((1 - ‖z‖) / 2) ^ (m + 1) ≤ ‖pcirc R θ - z‖ ^ (m + 1) :=
      pow_le_pow_left₀ hz_gap.le hsub_ge _
    dsimp only [F]
    rw [norm_mul, norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul, norm_pcirc hR0.le]
    have hdiv := div_le_div₀ (by norm_num : (0 : ℝ) ≤ 17) hnum_le (pow_pos hz_gap _) hpow_ge
    nlinarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 17) (pow_nonneg hz_gap.le (m + 1))]
  have hF_ae : ∀ᵐ θ ∂volume.restrict (Ioc (0 : ℝ) (2 * Real.pi)),
      Tendsto (fun n ↦ F n θ) atTop (nhds 0) := by
    filter_upwards [hΘ.2.2, ae_restrict_mem measurableSet_Ioc] with
      θ hθ_lim hθ_mem
    have hlim_n : Tendsto (fun n : ℕ ↦ ‖Θ (pcirc (fineOuterRadius (n + D₀)) θ)‖)
        atTop (nhds 1) :=
      (hθ_lim.comp tendsto_fineOuterRadius_nhdsWithin).comp (tendsto_add_atTop_nat D₀)
    have hbound_n : ∀ᶠ n : ℕ in atTop,
        ‖F n θ‖ ≤ (1 - ‖Θ (pcirc (fineOuterRadius (n + D₀)) θ)‖ ^ 2) /
          ((1 / 2) * ((1 - ‖z‖) / 2) ^ (m + 1)) := by
      filter_upwards [hlim_n.eventually (Ioi_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1))] with n h34
      set D := n + D₀
      set R := fineOuterRadius D
      have hR_ge : (1 + ‖z‖) / 2 ≤ R := hD₀ D (Nat.le_add_left D₀ n)
      have hR0 : 0 < R := by linarith [norm_nonneg z]
      have hR1 : R < 1 := fineOuterRadius_lt_one D
      obtain ⟨k, j, hmem, hind_eq⟩ := hind_props D θ hθ_mem
      have hc : isWhite D k j = false := by
        by_contra hne
        have ht : isWhite D k j = true := Bool.eq_true_of_not_eq_false hne
        have hlt := garnettFineColor_true_norm_lt hΘ.differentiableOn
          (fun u hu ↦ hΘ.norm_le_one hu) hε₀ hε₁ ht hmem
        linarith
      have hΘ_ne : Θ (pcirc R θ) ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at h34; linarith
      have hΘ_le : ‖Θ (pcirc R θ)‖ ≤ 1 :=
        hΘ.norm_le_one (mem_ball_zero_iff.mpr (by rw [norm_pcirc hR0.le]; exact hR1))
      have h1sub_nn : 0 ≤ 1 - ‖Θ (pcirc R θ)‖ ^ 2 := by nlinarith [norm_nonneg (Θ (pcirc R θ))]
      have hnum : ‖(Θ (pcirc R θ))⁻¹ - star (Θ (pcirc R θ))‖ =
          (1 - ‖Θ (pcirc R θ)‖ ^ 2) / ‖Θ (pcirc R θ)‖ := by
        have hid : (Θ (pcirc R θ))⁻¹ - star (Θ (pcirc R θ)) =
            (((1 - ‖Θ (pcirc R θ)‖ ^ 2 : ℝ) : ℂ)) / Θ (pcirc R θ) := by
          rw [eq_div_iff hΘ_ne, sub_mul, inv_mul_cancel₀ hΘ_ne, Complex.ofReal_sub,
            Complex.ofReal_one, Complex.ofReal_pow, ← Complex.mul_conj']
          simp [mul_comm]
        rw [hid, norm_div, Complex.norm_real, Real.norm_of_nonneg h1sub_nn]
      have hsub_ge : (1 - ‖z‖) / 2 ≤ ‖pcirc R θ - z‖ := by
        have := norm_sub_norm_le (pcirc R θ) z; rw [norm_pcirc hR0.le] at this; linarith
      have hpow_ge : ((1 - ‖z‖) / 2) ^ (m + 1) ≤ ‖pcirc R θ - z‖ ^ (m + 1) :=
        pow_le_pow_left₀ hz_gap.le hsub_ge _
      dsimp only [F]
      rw [hind_eq, ite_eq_left_iff.mpr (fun h ↦ absurd hc h), one_mul, norm_mul, norm_div,
        norm_pow, hnum, norm_mul, Complex.norm_I, one_mul, norm_pcirc hR0.le, div_div]
      have hden_ge : (1 / 2) * ((1 - ‖z‖) / 2) ^ (m + 1) ≤
          ‖Θ (pcirc R θ)‖ * ‖pcirc R θ - z‖ ^ (m + 1) :=
        mul_le_mul (by linarith) hpow_ge (pow_nonneg hz_gap.le _) (by linarith)
      have h1 : (1 - ‖Θ (pcirc R θ)‖ ^ 2) / (‖Θ (pcirc R θ)‖ * ‖pcirc R θ - z‖ ^ (m + 1)) ≤
          (1 - ‖Θ (pcirc R θ)‖ ^ 2) / ((1 / 2) * ((1 - ‖z‖) / 2) ^ (m + 1)) :=
        div_le_div_of_nonneg_left h1sub_nn (by positivity) hden_ge
      have hden_pos : (0 : ℝ) ≤ (1 / 2) * ((1 - ‖z‖) / 2) ^ (m + 1) := by positivity
      nlinarith [div_nonneg h1sub_nn hden_pos]
    have hrhs_lim : Tendsto (fun n : ℕ ↦
        (1 - ‖Θ (pcirc (fineOuterRadius (n + D₀)) θ)‖ ^ 2) /
          ((1 / 2) * ((1 - ‖z‖) / 2) ^ (m + 1))) atTop (nhds 0) := by
      have hnum : Tendsto (fun n : ℕ ↦
          1 - ‖Θ (pcirc (fineOuterRadius (n + D₀)) θ)‖ ^ 2) atTop (nhds 0) := by
        have := tendsto_const_nhds (x := (1 : ℝ)).sub (hlim_n.pow 2)
        simpa using this
      simpa using hnum.div_const ((1 / 2) * ((1 - ‖z‖) / 2) ^ (m + 1))
    exact squeeze_zero_norm' hbound_n hrhs_lim
  simpa using tendsto_integral_of_dominated_convergence _ hF_meas h_bound hF_le hF_ae

end PaperLib.Analysis.InnerFunctionRegularity
