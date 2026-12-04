module

public import PaperLib.Analysis.InnerFunctionRegularity.FinePolarFrontier
public import PaperLib.Analysis.InnerFunctionRegularity.GarnettPacking

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Fine Polar Stopping-Time Coloring, Modulus Band, and Endpoint Spacing

Defines the fine-grid stopping-time coloring
`PaperLib.Analysis.InnerFunctionRegularity.garnettFineColor` combining `Complex.garnettDyadicIn`
on non-oscillatory dyadic top halves with Schwarz–Pick midpoint thresholding on the core, inner
annulus, and oscillation-heavy dyadic boxes, proves the strict sublevel/superlevel/frontier
modulus band on `PaperLib.Analysis.InnerFunctionRegularity.fineContourOpen`, and establishes
uniform pseudohyperbolic endpoint spacing across all fine polar edges under standard Lean axioms.

## Main declarations

- **Fine-grid resolution schedule**: `PaperLib.Analysis.InnerFunctionRegularity.fineNSub`,
  `PaperLib.Analysis.InnerFunctionRegularity.fineInnerNRad`,
  `PaperLib.Analysis.InnerFunctionRegularity.fineCoreRadius`
- **Polar chord identity**:
  `PaperLib.Analysis.InnerFunctionRegularity.norm_pcirc_sub_pcirc_same_rad`
- **Fine-cell oscillation bound**:
  `PaperLib.Analysis.InnerFunctionRegularity.garnettFineCell_norm_sub_center_le`
- **Stopping-time cell coloring**: `PaperLib.Analysis.InnerFunctionRegularity.garnettFineColor`,
  `PaperLib.Analysis.InnerFunctionRegularity.garnettFineColor_core`,
  `PaperLib.Analysis.InnerFunctionRegularity.garnettFineColor_inner`,
  `PaperLib.Analysis.InnerFunctionRegularity.garnettFineColor_outer_osc`,
  `PaperLib.Analysis.InnerFunctionRegularity.garnettFineColor_outer_not_osc`
- **Modulus band**: `PaperLib.Analysis.InnerFunctionRegularity.garnettFineColor_true_norm_lt`,
  `PaperLib.Analysis.InnerFunctionRegularity.garnettFineColor_false_norm_gt`,
  `PaperLib.Analysis.InnerFunctionRegularity.garnettFineContour_modulus_band`
- **Endpoint spacing**:
  `PaperLib.Analysis.InnerFunctionRegularity.garnettFineEdge_endpoint_pseudoDist_bounds`
-/

public section

namespace PaperLib.Analysis.InnerFunctionRegularity

open Complex Function MeasureTheory Metric Real Set Filter Topology

private noncomputable abbrev pcirc (r θ : ℝ) : ℂ :=
  (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)

private lemma norm_pcirc {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖pcirc r θ‖ = r := by
  rw [pcirc, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr,
    Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma pcirc_mem_ball {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    pcirc r θ ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_pcirc hr0]; exact hr1

private lemma cellSet_inner_eq {M_rad N_rad N_sub : ℕ} (r_core : ℝ)
    (k : Fin M_rad) (j : Fin (64 * N_sub)) :
    (GarnettFineCell.inner k j : GarnettFineCell M_rad N_rad N_sub).cellSet r_core =
      garnettPolarBox
        (r_core + (k.1 : ℝ) * fineInnerRadStep r_core M_rad)
        (r_core + ((k.1 : ℝ) + 1) * fineInnerRadStep r_core M_rad)
        ((j.1 : ℝ) * fineInnerAngStep N_sub)
        (((j.1 : ℝ) + 1) * fineInnerAngStep N_sub) := rfl

private lemma cellSet_outer_eq {M_rad N_rad N_sub : ℕ} (r_core : ℝ)
    (b : GarnettDyadicBox) (i : Fin N_rad) (j : Fin (2 * N_sub)) :
    (GarnettFineCell.outer b i j : GarnettFineCell M_rad N_rad N_sub).cellSet r_core =
      garnettPolarBox
        (b.radLo + (i.1 : ℝ) * fineOuterRadStep b N_rad)
        (b.radLo + ((i.1 : ℝ) + 1) * fineOuterRadStep b N_rad)
        (b.angleLeft + (j.1 : ℝ) * fineOuterAngStep b N_sub)
        (b.angleLeft + ((j.1 : ℝ) + 1) * fineOuterAngStep b N_sub) := rfl

private lemma toSubarc_outerCirc_eq {M_rad N_rad N_sub : ℕ} (r_core : ℝ)
    (b : GarnettDyadicBox) (i : Fin (N_rad - 1)) (j : Fin (2 * N_sub)) :
    (GarnettFineEdge.outerCirc b i j : GarnettFineEdge M_rad N_rad N_sub).toSubarc r_core =
      .circular (b.radLo + ((i.1 : ℝ) + 1) * fineOuterRadStep b N_rad)
        (b.angleLeft + (j.1 : ℝ) * fineOuterAngStep b N_sub)
        (b.angleLeft + ((j.1 : ℝ) + 1) * fineOuterAngStep b N_sub) := rfl

private lemma toSubarc_outerTransCirc_eq {M_rad N_rad N_sub : ℕ} (r_core : ℝ)
    (b : GarnettDyadicBox) (hb : 0 < b.depth) (j : Fin (2 * N_sub)) :
    (GarnettFineEdge.outerTransCirc b hb j :
        GarnettFineEdge M_rad N_rad N_sub).toSubarc r_core =
      .circular b.radLo
        (b.angleLeft + (j.1 : ℝ) * fineOuterAngStep b N_sub)
        (b.angleLeft + ((j.1 : ℝ) + 1) * fineOuterAngStep b N_sub) := rfl

private lemma toSubarc_outerRad_eq {M_rad N_rad N_sub : ℕ} (r_core : ℝ)
    (b : GarnettDyadicBox) (i : Fin N_rad) (j : Fin (2 * N_sub)) :
    (GarnettFineEdge.outerRad b i j : GarnettFineEdge M_rad N_rad N_sub).toSubarc r_core =
      .radial (b.radLo + (i.1 : ℝ) * fineOuterRadStep b N_rad)
        (b.radLo + ((i.1 : ℝ) + 1) * fineOuterRadStep b N_rad)
        (b.angleLeft + (j.1 : ℝ) * fineOuterAngStep b N_sub) := rfl

/-! ### 1. Resolution Schedule for the Fine Polar Grid -/

section FineGridSchedule

/-- Angular (and outer radial) subdivision count `⌈64 / ε⌉ + 1` on fine polar cells. -/
@[expose] noncomputable def fineNSub (ε : ℝ) : ℕ := Nat.ceil (64 / ε) + 1

/-- Inner annulus radial subdivision count `⌈352 / ε⌉ + 1` on `[fineCoreRadius ε, annulusRadLo]`.
-/
@[expose] noncomputable def fineInnerNRad (ε : ℝ) : ℕ := Nat.ceil (352 / ε) + 1

/-- Central disc core radius `min (1 / 4) (ε / 32)` for the fine polar grid at scale `ε`. -/
@[expose] noncomputable def fineCoreRadius (ε : ℝ) : ℝ := min (1 / 4) (ε / 32)

/-- Positivity of `fineNSub ε`. -/
lemma fineNSub_pos (ε : ℝ) : 0 < fineNSub ε := Nat.succ_pos _

/-- Positivity of `fineInnerNRad ε`. -/
lemma fineInnerNRad_pos (ε : ℝ) : 0 < fineInnerNRad ε := Nat.succ_pos _

/-- Lower bound `65 ≤ fineNSub ε` for `ε ∈ (0, 1)`. -/
lemma fineNSub_ge {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) : 65 ≤ fineNSub ε := by
  dsimp [fineNSub]
  have h : (64 : ℝ) < 64 / ε := by
    rw [lt_div_iff₀ hε0]; linarith
  have hc : 64 ≤ Nat.ceil (64 / ε) := by
    exact_mod_cast (h.le.trans (Nat.le_ceil (64 / ε)))
  omega

/-- Upper bound `4 / fineNSub ε < ε / 16` for `ε > 0`. -/
lemma four_div_fineNSub_lt {ε : ℝ} (hε0 : 0 < ε) : 4 / (fineNSub ε : ℝ) < ε / 16 := by
  have hpos : (0 : ℝ) < (fineNSub ε : ℝ) := Nat.cast_pos.mpr (fineNSub_pos ε)
  rw [div_lt_div_iff₀ hpos (by norm_num)]
  have hceil : 64 / ε < (fineNSub ε : ℝ) := by
    dsimp [fineNSub]; push_cast; linarith [Nat.le_ceil (64 / ε)]
  have hmul : 64 < (fineNSub ε : ℝ) * ε := (div_lt_iff₀ hε0).mp hceil
  linarith

/-- Lower bound `353 ≤ fineInnerNRad ε` for `ε ∈ (0, 1)`. -/
lemma fineInnerNRad_ge {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) : 353 ≤ fineInnerNRad ε := by
  dsimp [fineInnerNRad]
  have h : (352 : ℝ) < 352 / ε := by
    rw [lt_div_iff₀ hε0]; linarith
  have hc : 352 ≤ Nat.ceil (352 / ε) := by
    exact_mod_cast (h.le.trans (Nat.le_ceil (352 / ε)))
  omega

/-- Positivity of `fineCoreRadius ε` for `ε > 0`. -/
lemma fineCoreRadius_pos {ε : ℝ} (hε0 : 0 < ε) : 0 < fineCoreRadius ε :=
  lt_min (by norm_num) (by linarith)

/-- Upper bound `fineCoreRadius ε ≤ 1 / 4`. -/
lemma fineCoreRadius_le_quarter (ε : ℝ) : fineCoreRadius ε ≤ 1 / 4 := min_le_left _ _

/-- Upper bound `fineCoreRadius ε ≤ ε / 32`. -/
lemma fineCoreRadius_le_div (ε : ℝ) : fineCoreRadius ε ≤ ε / 32 := min_le_right _ _

/-- Strict separation `fineCoreRadius ε < annulusRadLo` between the core disc and outer annulus.
-/
lemma fineCoreRadius_lt_annulusRadLo (ε : ℝ) : fineCoreRadius ε < annulusRadLo :=
  (fineCoreRadius_le_quarter ε).trans_lt (by linarith [three_quarters_lt_annulusRadLo])

end FineGridSchedule

/-! ### 2. Polar Chord Identity and Schwarz–Pick Cell Oscillation Bounds -/

section CellOscillation

/-- Euclidean chord length between two points at the same radius $r \ge 0$:
$\|r e^{i\theta_1} - r e^{i\theta_2}\| = 2 r |\sin((\theta_1 - \theta_2)/2)|$. -/
lemma norm_pcirc_sub_pcirc_same_rad {r : ℝ} (hr : 0 ≤ r) (θ₁ θ₂ : ℝ) :
    ‖(r : ℂ) * Complex.exp ((θ₁ : ℂ) * Complex.I) -
      (r : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I)‖ = 2 * r * |Real.sin ((θ₁ - θ₂) / 2)| := by
  set m : ℝ := (θ₁ + θ₂) / 2
  set δ : ℝ := (θ₁ - θ₂) / 2
  have h1 : ((θ₁ : ℂ) * Complex.I) = (m : ℂ) * Complex.I + (δ : ℂ) * Complex.I := by
    push_cast [m, δ]; ring
  have h2 : ((θ₂ : ℂ) * Complex.I) = (m : ℂ) * Complex.I + ((-δ : ℝ) : ℂ) * Complex.I := by
    push_cast [m, δ]; ring
  have hsin : Complex.exp ((δ : ℂ) * Complex.I) - Complex.exp (((-δ : ℝ) : ℂ) * Complex.I) =
      (((2 * Real.sin δ : ℝ) : ℂ) * Complex.I) := by
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg, sub_self,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, mul_one]
    · simp only [Complex.sub_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one]
      ring
  calc ‖(r : ℂ) * Complex.exp ((θ₁ : ℂ) * Complex.I) -
          (r : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I)‖
      = ‖(r : ℂ) * Complex.exp ((m : ℂ) * Complex.I) *
          (Complex.exp ((δ : ℂ) * Complex.I) - Complex.exp (((-δ : ℝ) : ℂ) * Complex.I))‖ := by
        rw [h1, h2, Complex.exp_add, Complex.exp_add]; ring_nf
    _ = ‖(r : ℂ)‖ * ‖Complex.exp ((m : ℂ) * Complex.I)‖ *
          ‖((2 * Real.sin δ : ℝ) : ℂ) * Complex.I‖ := by
        rw [hsin, norm_mul, norm_mul]
    _ = 2 * r * |Real.sin δ| := by
        rw [Complex.norm_real, Real.norm_of_nonneg hr, Complex.norm_exp_ofReal_mul_I, mul_one,
          norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one, abs_mul,
          abs_of_pos zero_lt_two]
        ring

private lemma hasDerivAt_f_pcirc_rad {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f (pcirc s θ))
      (Complex.exp ((θ : ℂ) * Complex.I) * deriv f (pcirc r θ)) r := by
  have hp : HasDerivAt (fun s : ℝ ↦ pcirc s θ) (Complex.exp ((θ : ℂ) * Complex.I)) r := by
    simpa [pcirc] using (Complex.ofRealCLM.hasDerivAt (x := r)).mul_const
      (Complex.exp ((θ : ℂ) * Complex.I))
  exact (((hf.differentiableAt (isOpen_ball.mem_nhds
    (pcirc_mem_ball hr0 hr1 θ))).hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt r
    hp).congr_deriv (by simp [mul_comm])

private lemma hasDerivAt_f_pcirc_ang {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    HasDerivAt (fun φ : ℝ ↦ f (pcirc r φ)) (Complex.I * pcirc r θ * deriv f (pcirc r θ)) θ := by
  have hp : HasDerivAt (fun φ : ℝ ↦ pcirc r φ) (Complex.I * pcirc r θ) θ := by
    simpa [pcirc, mul_comm, mul_left_comm, mul_assoc] using
      ((Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I).cexp.const_mul (r : ℂ)
  exact (((hf.differentiableAt (isOpen_ball.mem_nhds
    (pcirc_mem_ball hr0 hr1 θ))).hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt θ
    hp).congr_deriv (by simp [mul_comm])

private lemma norm_sub_radial_le {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    {r₀ r₁ a b θ K : ℝ} (hr₀ : 0 ≤ r₀) (hr₁ : r₁ < 1) (ha : a ∈ Icc r₀ r₁)
    (hb : b ∈ Icc r₀ r₁) (hK : ∀ s ∈ Icc r₀ r₁, ‖deriv f (pcirc s θ)‖ ≤ K) :
    ‖f (pcirc b θ) - f (pcirc a θ)‖ ≤ K * |b - a| := by
  have hint : IntervalIntegrable
      (fun s : ℝ ↦ Complex.exp ((θ : ℂ) * Complex.I) * deriv f (pcirc s θ)) volume a b :=
    (continuousOn_const.mul ((hf.deriv isOpen_ball).continuousOn.comp
      (by fun_prop : Continuous fun s : ℝ ↦ pcirc s θ).continuousOn fun s hs ↦
        let hs' := uIcc_subset_Icc ha hb hs
        pcirc_mem_ball (hr₀.trans hs'.1) (hs'.2.trans_lt hr₁) θ)).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s : ℝ ↦ f (pcirc s θ))
    (f' := fun s : ℝ ↦ Complex.exp ((θ : ℂ) * Complex.I) * deriv f (pcirc s θ))
    (fun s hs ↦ let hs' := uIcc_subset_Icc ha hb hs
      hasDerivAt_f_pcirc_rad hf (hr₀.trans hs'.1) (hs'.2.trans_lt hr₁) θ) hint
  rw [← hftc]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
    have hs' := uIcc_subset_Icc ha hb (uIoc_subset_uIcc hs)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact hK s hs'

private lemma norm_sub_angular_le {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    {r θ₀ θ₁ a b K : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (ha : a ∈ Icc θ₀ θ₁)
    (hb : b ∈ Icc θ₀ θ₁) (hK : ∀ φ ∈ Icc θ₀ θ₁, ‖deriv f (pcirc r φ)‖ ≤ K) :
    ‖f (pcirc r b) - f (pcirc r a)‖ ≤ K * |b - a| := by
  have hint : IntervalIntegrable
      (fun φ : ℝ ↦ Complex.I * pcirc r φ * deriv f (pcirc r φ)) volume a b :=
    ((continuousOn_const.mul (by fun_prop : Continuous fun φ : ℝ ↦ pcirc r φ).continuousOn).mul
      ((hf.deriv isOpen_ball).continuousOn.comp
        (by fun_prop : Continuous fun φ : ℝ ↦ pcirc r φ).continuousOn fun φ _ ↦
          pcirc_mem_ball hr0 hr1 φ)).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun φ : ℝ ↦ f (pcirc r φ))
    (f' := fun φ : ℝ ↦ Complex.I * pcirc r φ * deriv f (pcirc r φ))
    (fun φ _ ↦ hasDerivAt_f_pcirc_ang hf hr0 hr1 φ) hint
  rw [← hftc]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun φ hφ ↦ by
    have hφ' := uIcc_subset_Icc ha hb (uIoc_subset_uIcc hφ)
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, norm_pcirc hr0]
    calc r * ‖deriv f (pcirc r φ)‖ ≤ 1 * K :=
          mul_le_mul hr1.le (hK φ hφ') (norm_nonneg _) zero_le_one
      _ = K := one_mul K

/-- **Schwarz–Pick oscillation bound on fine polar cells**: on every cell `c` of the fine grid
at scale `ε ∈ (0, 1)`, any holomorphic function bounded by `1` on `𝔻` varies from its value at
`c.cellCenter (fineCoreRadius ε)` by at most `ε / 12`. -/
theorem garnettFineCell_norm_sub_center_le {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (hb : ∀ w ∈ ball (0 : ℂ) 1, ‖f w‖ ≤ 1)
    {ε : ℝ} (hε₀ : 0 < ε) (_hε₁ : ε < 1)
    (c : GarnettFineCell (fineInnerNRad ε) (fineNSub ε) (fineNSub ε)) {z : ℂ}
    (hz : z ∈ c.cellSet (fineCoreRadius ε)) :
    ‖f z - f (c.cellCenter (fineCoreRadius ε))‖ ≤ ε / 12 := by
  have hr0 : 0 < fineCoreRadius ε := fineCoreRadius_pos hε₀
  have hr1 : fineCoreRadius ε < annulusRadLo := fineCoreRadius_lt_annulusRadLo ε
  have hM : 0 < fineInnerNRad ε := fineInnerNRad_pos ε
  have hS : 0 < fineNSub ε := fineNSub_pos ε
  cases c with
  | core =>
      let r_core := fineCoreRadius ε
      rw [GarnettFineCell.cellSet_core, mem_closedBall_zero_iff] at hz
      rw [GarnettFineCell.cellCenter_core]
      have hrc : r_core ≤ 1 / 4 := fineCoreRadius_le_quarter ε
      have hrd : r_core ≤ ε / 32 := fineCoreRadius_le_div ε
      have hz_eq : pcirc ‖z‖ (Complex.arg z) = z := Complex.norm_mul_exp_arg_mul_I z
      have h0_eq : pcirc 0 (Complex.arg z) = 0 := by simp [pcirc]
      have hK : ∀ s ∈ Icc (0 : ℝ) r_core, ‖deriv f (pcirc s (Complex.arg z))‖ ≤ 8 / 3 :=
        fun s hs ↦ by
          have hs1 : s < 1 := hs.2.trans_lt (hrc.trans_lt (by norm_num : (1 / 4 : ℝ) < 1))
          have hsp := norm_deriv_le_two_mul_one_sub_norm_div_of_ball hf hb
            (pcirc_mem_ball hs.1 hs1 (Complex.arg z))
          rw [norm_pcirc hs.1] at hsp
          refine hsp.trans ?_
          have h1s : (3 / 4 : ℝ) ≤ 1 - s := by linarith [hs.2]
          calc 2 * (1 - ‖f (pcirc s (Complex.arg z))‖) / (1 - s)
              ≤ 2 / (1 - s) := div_le_div_of_nonneg_right
                (by linarith [norm_nonneg (f (pcirc s (Complex.arg z)))]) (by linarith)
            _ ≤ 2 / (3 / 4) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h1s
            _ = 8 / 3 := by norm_num
      have hrad := norm_sub_radial_le hf (r₀ := 0) (r₁ := r_core) le_rfl
        (hrc.trans_lt (by norm_num)) ⟨le_rfl, hr0.le⟩ ⟨norm_nonneg z, hz⟩ hK
      rw [hz_eq, h0_eq, sub_zero, abs_of_nonneg (norm_nonneg z)] at hrad
      exact hrad.trans (by linarith)
  | inner k j =>
      let r_core := fineCoreRadius ε
      let M_rad := fineInnerNRad ε
      let N_sub := fineNSub ε
      let r_lo := r_core + (k.1 : ℝ) * fineInnerRadStep r_core M_rad
      let r_hi := r_core + ((k.1 : ℝ) + 1) * fineInnerRadStep r_core M_rad
      let θ_lo := (j.1 : ℝ) * fineInnerAngStep N_sub
      let θ_hi := ((j.1 : ℝ) + 1) * fineInnerAngStep N_sub
      let r_m := r_core + ((k.1 : ℝ) + 1 / 2) * fineInnerRadStep r_core M_rad
      let θ_m := ((j.1 : ℝ) + 1 / 2) * fineInnerAngStep N_sub
      have hstep_r := fineInnerRadStep_pos hr1 hM
      have hstep_θ := fineInnerAngStep_pos hS
      have hr_lo0 : 0 ≤ r_lo := by dsimp [r_lo, r_core]; positivity
      have hr_hi_le : r_hi ≤ annulusRadLo := by
        have := fineInner_rad_hi_le hr1 k.isLt hM; push_cast at this; exact this
      have hr_hi1 : r_hi < 1 := hr_hi_le.trans_lt annulusRadLo_lt_one
      have hrm_mem : r_m ∈ Icc r_lo r_hi :=
        ⟨by dsimp [r_m, r_lo]; nlinarith, by dsimp [r_m, r_hi]; nlinarith⟩
      have hθm_mem : θ_m ∈ Icc θ_lo θ_hi :=
        ⟨by dsimp [θ_m, θ_lo]; nlinarith, by dsimp [θ_m, θ_hi]; nlinarith⟩
      rw [cellSet_inner_eq] at hz
      rcases mem_garnettPolarBox_iff.mp hz with ⟨r, hr, θ, hθ, rfl⟩
      have hK : ∀ s ∈ Icc r_lo r_hi, ∀ φ, ‖deriv f (pcirc s φ)‖ ≤ 32 / Real.pi := fun s hs φ ↦ by
        have hs0 : 0 ≤ s := hr_lo0.trans hs.1
        have hs1 : s < 1 := hs.2.trans_lt hr_hi1
        have hsp := norm_deriv_le_two_mul_one_sub_norm_div_of_ball hf hb (pcirc_mem_ball hs0 hs1 φ)
        rw [norm_pcirc hs0] at hsp
        refine hsp.trans ?_
        have h1s : 2 * Real.pi / 32 ≤ 1 - s := by
          have : s ≤ annulusRadLo := hs.2.trans hr_hi_le
          rw [annulusRadLo_def] at this; linarith
        calc 2 * (1 - ‖f (pcirc s φ)‖) / (1 - s)
            ≤ 2 / (1 - s) := div_le_div_of_nonneg_right
              (by linarith [norm_nonneg (f (pcirc s φ))]) (by linarith)
          _ ≤ 2 / (2 * Real.pi / 32) :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity) h1s
          _ = 32 / Real.pi := by field_simp [Real.pi_ne_zero]
      have hrad := norm_sub_radial_le hf hr_lo0 hr_hi1 hrm_mem hr fun s hs ↦ hK s hs θ_m
      have hang := norm_sub_angular_le hf (hr_lo0.trans hr.1) (hr.2.trans_lt hr_hi1)
        hθm_mem hθ fun φ _ ↦ hK r hr φ
      have hr_diff : |r - r_m| ≤ fineInnerRadStep r_core M_rad / 2 := abs_le.mpr
        ⟨by dsimp [r_m]; linarith [hr.1, hr.2], by dsimp [r_m]; linarith [hr.1, hr.2]⟩
      have hθ_diff : |θ - θ_m| ≤ fineInnerAngStep N_sub / 2 := abs_le.mpr
        ⟨by dsimp [θ_m]; linarith [hθ.1, hθ.2], by dsimp [θ_m]; linarith [hθ.1, hθ.2]⟩
      have hM_gt : 352 / ε < (M_rad : ℝ) := by
        dsimp [M_rad, fineInnerNRad]; push_cast; linarith [Nat.le_ceil (352 / ε)]
      have hS_gt : 64 / ε < (N_sub : ℝ) := by
        dsimp [N_sub, fineNSub]; push_cast; linarith [Nat.le_ceil (64 / ε)]
      have hrad_bd : (32 / Real.pi) * |r - r_m| < ε / 64 := by
        have hpi11 : 32 / Real.pi < 11 := by
          rw [div_lt_iff₀ Real.pi_pos]; linarith [Real.pi_gt_three]
        have hstep_lt : fineInnerRadStep r_core M_rad < 1 / (M_rad : ℝ) := by
          rw [fineInnerRadStep_def]
          exact div_lt_div_of_pos_right (by linarith [annulusRadLo_lt_one]) (Nat.cast_pos.mpr hM)
        have h1 : (32 / Real.pi) * |r - r_m| < 11 * ((1 / (M_rad : ℝ)) / 2) := by
          have : |r - r_m| < (1 / (M_rad : ℝ)) / 2 := hr_diff.trans_lt (by linarith)
          nlinarith [abs_nonneg (r - r_m)]
        have h2 : 11 * ((1 / (M_rad : ℝ)) / 2) < ε / 64 := by
          have hpos : (0 : ℝ) < (M_rad : ℝ) := Nat.cast_pos.mpr hM
          rw [show 11 * ((1 / (M_rad : ℝ)) / 2) = 11 / (2 * (M_rad : ℝ)) by ring,
            div_lt_div_iff₀ (by positivity) (by norm_num)]
          have : 352 < (M_rad : ℝ) * ε := (div_lt_iff₀ hε₀).mp hM_gt
          linarith
        exact h1.trans h2
      have hang_bd : (32 / Real.pi) * |θ - θ_m| < ε / 128 := by
        have h1 : (32 / Real.pi) * |θ - θ_m| ≤ (32 / Real.pi) * (fineInnerAngStep N_sub / 2) :=
          mul_le_mul_of_nonneg_left hθ_diff (by positivity)
        have h2 : (32 / Real.pi) * (fineInnerAngStep N_sub / 2) = 1 / (2 * (N_sub : ℝ)) := by
          rw [fineInnerAngStep_def]; field_simp [Real.pi_ne_zero, Nat.cast_ne_zero.mpr hS.ne']
          ring
        have h3 : 1 / (2 * (N_sub : ℝ)) < ε / 128 := by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
          have : 64 < (N_sub : ℝ) * ε := (div_lt_iff₀ hε₀).mp hS_gt
          linarith
        linarith
      have hctr_eq : (GarnettFineCell.inner k j :
          GarnettFineCell (fineInnerNRad ε) (fineNSub ε) (fineNSub ε)).cellCenter r_core =
            pcirc r_m θ_m := rfl
      rw [hctr_eq]
      calc ‖f (pcirc r θ) - f (pcirc r_m θ_m)‖
          ≤ ‖f (pcirc r θ) - f (pcirc r θ_m)‖ + ‖f (pcirc r θ_m) - f (pcirc r_m θ_m)‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ (32 / Real.pi) * |θ - θ_m| + (32 / Real.pi) * |r - r_m| := add_le_add hang hrad
        _ ≤ ε / 128 + ε / 64 := by linarith
        _ ≤ ε / 12 := by linarith
  | outer b i j =>
      let r_core := fineCoreRadius ε
      let N_sub := fineNSub ε
      let r_lo := b.radLo + (i.1 : ℝ) * fineOuterRadStep b N_sub
      let r_hi := b.radLo + ((i.1 : ℝ) + 1) * fineOuterRadStep b N_sub
      let θ_lo := b.angleLeft + (j.1 : ℝ) * fineOuterAngStep b N_sub
      let θ_hi := b.angleLeft + ((j.1 : ℝ) + 1) * fineOuterAngStep b N_sub
      let r_m := b.radLo + ((i.1 : ℝ) + 1 / 2) * fineOuterRadStep b N_sub
      let θ_m := b.angleLeft + ((j.1 : ℝ) + 1 / 2) * fineOuterAngStep b N_sub
      have hstep_r := fineOuterRadStep_pos b hS
      have hstep_θ := fineOuterAngStep_pos b hS
      have hr_lo0 : 0 ≤ r_lo := by
        have := b.radLo_pos; dsimp [r_lo]; positivity
      have hr_hi_le : r_hi ≤ b.radHi := by
        have := fineOuter_rad_hi_le b i.isLt hS; push_cast at this; exact this
      have hr_hi1 : r_hi < 1 := hr_hi_le.trans_lt b.radHi_lt_one
      have hrm_mem : r_m ∈ Icc r_lo r_hi :=
        ⟨by dsimp [r_m, r_lo]; nlinarith, by dsimp [r_m, r_hi]; nlinarith⟩
      have hθm_mem : θ_m ∈ Icc θ_lo θ_hi :=
        ⟨by dsimp [θ_m, θ_lo]; nlinarith, by dsimp [θ_m, θ_hi]; nlinarith⟩
      rw [cellSet_outer_eq] at hz
      rcases mem_garnettPolarBox_iff.mp hz with ⟨r, hr, θ, hθ, rfl⟩
      have hK : ∀ s ∈ Icc r_lo r_hi, ∀ φ, ‖deriv f (pcirc s φ)‖ ≤ 4 / b.width := fun s hs φ ↦ by
        have hs0 : 0 ≤ s := hr_lo0.trans hs.1
        have hs1 : s < 1 := hs.2.trans_lt hr_hi1
        have hsp := norm_deriv_le_two_mul_one_sub_norm_div_of_ball hf hb (pcirc_mem_ball hs0 hs1 φ)
        rw [norm_pcirc hs0] at hsp
        refine hsp.trans ?_
        have h1s : b.width / 2 ≤ 1 - s := by
          have : s ≤ b.radHi := hs.2.trans hr_hi_le
          rw [GarnettDyadicBox.radHi_def] at this; linarith
        calc 2 * (1 - ‖f (pcirc s φ)‖) / (1 - s)
            ≤ 2 / (1 - s) := div_le_div_of_nonneg_right
              (by linarith [norm_nonneg (f (pcirc s φ))]) (by linarith)
          _ ≤ 2 / (b.width / 2) :=
              div_le_div_of_nonneg_left (by norm_num) (by linarith [b.width_pos]) h1s
          _ = 4 / b.width := by ring
      have hrad := norm_sub_radial_le hf hr_lo0 hr_hi1 hrm_mem hr fun s hs ↦ hK s hs θ_m
      have hang := norm_sub_angular_le hf (hr_lo0.trans hr.1) (hr.2.trans_lt hr_hi1)
        hθm_mem hθ fun φ _ ↦ hK r hr φ
      have hr_diff : |r - r_m| ≤ fineOuterRadStep b N_sub / 2 := abs_le.mpr
        ⟨by dsimp [r_m]; linarith [hr.1, hr.2], by dsimp [r_m]; linarith [hr.1, hr.2]⟩
      have hθ_diff : |θ - θ_m| ≤ fineOuterAngStep b N_sub / 2 := abs_le.mpr
        ⟨by dsimp [θ_m]; linarith [hθ.1, hθ.2], by dsimp [θ_m]; linarith [hθ.1, hθ.2]⟩
      have hrad_bd : (4 / b.width) * |r - r_m| ≤ 1 / (N_sub : ℝ) := by
        calc (4 / b.width) * |r - r_m|
            ≤ (4 / b.width) * (fineOuterRadStep b N_sub / 2) :=
              mul_le_mul_of_nonneg_left hr_diff (div_nonneg (by norm_num) b.width_pos.le)
          _ = 1 / (N_sub : ℝ) := by
              rw [fineOuterRadStep_def]
              field_simp [b.width_pos.ne', Nat.cast_ne_zero.mpr hS.ne']; ring
      have hang_bd : (4 / b.width) * |θ - θ_m| ≤ 1 / (N_sub : ℝ) := by
        calc (4 / b.width) * |θ - θ_m|
            ≤ (4 / b.width) * (fineOuterAngStep b N_sub / 2) :=
              mul_le_mul_of_nonneg_left hθ_diff (div_nonneg (by norm_num) b.width_pos.le)
          _ = 1 / (N_sub : ℝ) := by
              rw [fineOuterAngStep_def]
              field_simp [b.width_pos.ne', Nat.cast_ne_zero.mpr hS.ne']; ring
      have h4 := four_div_fineNSub_lt hε₀
      have hctr_eq : (GarnettFineCell.outer b i j :
          GarnettFineCell (fineInnerNRad ε) (fineNSub ε) (fineNSub ε)).cellCenter r_core =
            pcirc r_m θ_m := rfl
      rw [hctr_eq]
      calc ‖f (pcirc r θ) - f (pcirc r_m θ_m)‖
          ≤ ‖f (pcirc r θ) - f (pcirc r θ_m)‖ + ‖f (pcirc r θ_m) - f (pcirc r_m θ_m)‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ (4 / b.width) * |θ - θ_m| + (4 / b.width) * |r - r_m| := add_le_add hang hrad
        _ ≤ 1 / (N_sub : ℝ) + 1 / (N_sub : ℝ) := add_le_add hang_bd hrad_bd
        _ = (4 / (fineNSub ε : ℝ)) / 2 := by dsimp [N_sub]; ring
        _ ≤ ε / 32 := by linarith
        _ ≤ ε / 12 := by linarith

end CellOscillation

/-! ### 3. Fine Stopping-Time Coloring and Modulus Band -/

section FineColoring

/-- Fine polar stopping-time coloring: inherits `garnettDyadicIn` on non-oscillatory dyadic top
halves and thresholds `‖f(cellCenter)‖ ≤ ε / 2` on the core, inner annulus, and oscillation-heavy
dyadic boxes. -/
noncomputable def garnettFineColor (f : ℂ → ℂ) (ε : ℝ) :
    GarnettFineCell (fineInnerNRad ε) (fineNSub ε) (fineNSub ε) → Bool
  | .core =>
      let _ := Classical.propDecidable
      decide (‖f 0‖ ≤ ε / 2)
  | .inner k j =>
      let _ := Classical.propDecidable
      let c : GarnettFineCell (fineInnerNRad ε) (fineNSub ε) (fineNSub ε) := .inner k j
      decide (‖f (c.cellCenter (fineCoreRadius ε))‖ ≤ ε / 2)
  | .outer b i j =>
      let _ := Classical.propDecidable
      if garnettDyadicOsc f ε b then
        let c : GarnettFineCell (fineInnerNRad ε) (fineNSub ε) (fineNSub ε) := .outer b i j
        decide (‖f (c.cellCenter (fineCoreRadius ε))‖ ≤ ε / 2)
      else
        garnettDyadicIn f ε b

@[simp]
lemma garnettFineColor_core (f : ℂ → ℂ) (ε : ℝ) :
    garnettFineColor f ε .core = @decide (‖f 0‖ ≤ ε / 2) (Classical.propDecidable _) := by
  simp only [garnettFineColor]

lemma garnettFineColor_inner (f : ℂ → ℂ) (ε : ℝ)
    (k : Fin (fineInnerNRad ε)) (j : Fin (64 * fineNSub ε)) :
    garnettFineColor f ε (.inner k j) =
      @decide (‖f ((GarnettFineCell.inner k j :
        GarnettFineCell (fineInnerNRad ε) (fineNSub ε) (fineNSub ε)).cellCenter
          (fineCoreRadius ε))‖ ≤ ε / 2) (Classical.propDecidable _) := by
  simp only [garnettFineColor]

lemma garnettFineColor_outer_osc {f : ℂ → ℂ} {ε : ℝ} {b : GarnettDyadicBox}
    (hosc : garnettDyadicOsc f ε b) (i : Fin (fineNSub ε)) (j : Fin (2 * fineNSub ε)) :
    garnettFineColor f ε (.outer b i j) =
      @decide (‖f ((GarnettFineCell.outer b i j :
        GarnettFineCell (fineInnerNRad ε) (fineNSub ε) (fineNSub ε)).cellCenter
          (fineCoreRadius ε))‖ ≤ ε / 2) (Classical.propDecidable _) := by
  simp only [garnettFineColor]; exact ite_eq_left hosc

lemma garnettFineColor_outer_not_osc {f : ℂ → ℂ} {ε : ℝ} {b : GarnettDyadicBox}
    (hnosc : ¬ garnettDyadicOsc f ε b) (i : Fin (fineNSub ε)) (j : Fin (2 * fineNSub ε)) :
    garnettFineColor f ε (.outer b i j) = garnettDyadicIn f ε b := by
  simp only [garnettFineColor]; exact ite_eq_right hnosc

/-- On any `true`-colored fine cell, `‖f z‖ < ε`. -/
lemma garnettFineColor_true_norm_lt {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (hb : ∀ w ∈ ball (0 : ℂ) 1, ‖f w‖ ≤ 1)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {c : GarnettFineCell (fineInnerNRad ε) (fineNSub ε) (fineNSub ε)}
    (hc : garnettFineColor f ε c = true) {z : ℂ} (hz : z ∈ c.cellSet (fineCoreRadius ε)) :
    ‖f z‖ < ε := by
  have hdiff := garnettFineCell_norm_sub_center_le hf hb hε₀ hε₁ c hz
  have htri : ‖f z‖ ≤ ‖f (c.cellCenter (fineCoreRadius ε))‖ +
      ‖f z - f (c.cellCenter (fineCoreRadius ε))‖ := by
    calc ‖f z‖ = ‖f (c.cellCenter (fineCoreRadius ε)) +
            (f z - f (c.cellCenter (fineCoreRadius ε)))‖ := by ring_nf
      _ ≤ _ := norm_add_le _ _
  cases c with
  | core =>
      rw [garnettFineColor_core] at hc
      have hctr : ‖f 0‖ ≤ ε / 2 := of_decide_eq_true hc
      rw [GarnettFineCell.cellCenter_core] at htri hdiff
      linarith
  | inner k j =>
      rw [garnettFineColor_inner] at hc
      have hctr : ‖f (GarnettFineCell.cellCenter (fineCoreRadius ε) (.inner k j))‖ ≤ ε / 2 :=
        of_decide_eq_true hc
      linarith
  | outer b i j =>
      by_cases hosc : garnettDyadicOsc f ε b
      · rw [garnettFineColor_outer_osc hosc] at hc
        have hctr :
            ‖f (GarnettFineCell.cellCenter (fineCoreRadius ε) (.outer b i j))‖ ≤ ε / 2 :=
          of_decide_eq_true hc
        linarith
      · rw [garnettFineColor_outer_not_osc hosc] at hc
        have hz_top := GarnettFineCell.outer_cellSet_subset_topHalf (fineCoreRadius ε) b i j hz
        exact (garnettDyadicIn_true_norm_lt hosc hc hε₀ z hz_top).trans (by linarith)

/-- On any `false`-colored fine cell, `ε / 8 < ‖f z‖`. -/
lemma garnettFineColor_false_norm_gt {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (hb : ∀ w ∈ ball (0 : ℂ) 1, ‖f w‖ ≤ 1)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {c : GarnettFineCell (fineInnerNRad ε) (fineNSub ε) (fineNSub ε)}
    (hc : garnettFineColor f ε c = false) {z : ℂ} (hz : z ∈ c.cellSet (fineCoreRadius ε)) :
    ε / 8 < ‖f z‖ := by
  have hdiff := garnettFineCell_norm_sub_center_le hf hb hε₀ hε₁ c hz
  have htri : ‖f (c.cellCenter (fineCoreRadius ε))‖ ≤ ‖f z‖ +
      ‖f z - f (c.cellCenter (fineCoreRadius ε))‖ := by
    calc ‖f (c.cellCenter (fineCoreRadius ε))‖
        = ‖f z - (f z - f (c.cellCenter (fineCoreRadius ε)))‖ := by ring_nf
      _ ≤ _ := norm_sub_le _ _
  cases c with
  | core =>
      rw [garnettFineColor_core] at hc
      have hctr : ε / 2 < ‖f 0‖ := not_le.mp (of_decide_eq_false hc)
      rw [GarnettFineCell.cellCenter_core] at htri hdiff
      linarith
  | inner k j =>
      rw [garnettFineColor_inner] at hc
      have hctr : ε / 2 < ‖f (GarnettFineCell.cellCenter (fineCoreRadius ε) (.inner k j))‖ :=
        not_le.mp (of_decide_eq_false hc)
      linarith
  | outer b i j =>
      by_cases hosc : garnettDyadicOsc f ε b
      · rw [garnettFineColor_outer_osc hosc] at hc
        have hctr :
            ε / 2 < ‖f (GarnettFineCell.cellCenter (fineCoreRadius ε) (.outer b i j))‖ :=
          not_le.mp (of_decide_eq_false hc)
        linarith
      · rw [garnettFineColor_outer_not_osc hosc] at hc
        have hz_top := GarnettFineCell.outer_cellSet_subset_topHalf (fineCoreRadius ε) b i j hz
        exact garnettDyadicIn_false_norm_gt hosc hc hε₀ z hz_top

/-- **Fine-contour open region, modulus band, and frontier coverage**: for any holomorphic
$f : \mathbb{D} \to \overline{\mathbb{D}}$ and $\varepsilon \in (0, 1)$, the fine-contour region
$\Omega = \mathrm{fineContourOpen}(r_{\mathrm{core}}(\varepsilon),
\mathrm{garnettFineColor}\,f\,\varepsilon)$
is open in $\mathbb{D}$, satisfies $\|f\| < \varepsilon$ on $\Omega$, $\varepsilon / 8 < \|f\|$
on $\mathbb{D} \setminus \Omega$, $\varepsilon / 8 < \|f\| < \varepsilon$ along every boundary
edge subarc, and covers $\partial\Omega \cap \mathbb{D}$ by boundary edges. -/
theorem garnettFineContour_modulus_band {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (hb : ∀ w ∈ ball (0 : ℂ) 1, ‖f w‖ ≤ 1)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    let M := fineInnerNRad ε
    let N := fineNSub ε
    let S := fineNSub ε
    let r₀ := fineCoreRadius ε
    let col := garnettFineColor f ε
    let Ω := fineContourOpen r₀ col
    let hM : 2 ≤ M := by
      have := fineInnerNRad_ge hε₀ hε₁; dsimp [M]; omega
    let hN : 2 ≤ N := by
      have := fineNSub_ge hε₀ hε₁; dsimp [N]; omega
    let hS : 1 ≤ S := by
      have := fineNSub_pos ε; dsimp [S]; omega
    IsOpen Ω ∧ Ω ⊆ ball (0 : ℂ) 1 ∧ (ε / 8 ∈ Ioo (0 : ℝ) ε) ∧
      (∀ z ∈ Ω, ‖f z‖ < ε) ∧ (∀ z ∈ ball (0 : ℂ) 1 \ Ω, ε / 8 < ‖f z‖) ∧
      (∀ e : GarnettFineEdge M N S,
        col (e.leftCell hM hN hS) ≠ col (e.rightCell hM hN hS) →
        ∀ z ∈ (e.toSubarc r₀).arc, ε / 8 < ‖f z‖ ∧ ‖f z‖ < ε) ∧
      (frontier Ω ∩ ball (0 : ℂ) 1 ⊆
        ⋃ (e : GarnettFineEdge M N S)
          (_ : col (e.leftCell hM hN hS) ≠ col (e.rightCell hM hN hS)),
          (e.toSubarc r₀).arc) := by
  intro M N S r₀ col Ω hM hN hS
  have hr₀ : 0 < r₀ := fineCoreRadius_pos hε₀
  have hr₁ : r₀ < annulusRadLo := fineCoreRadius_lt_annulusRadLo ε
  refine ⟨isOpen_fineContourOpen r₀ col, fineContourOpen_subset_ball hr₀.le hr₁ col,
    ⟨by linarith, by linarith⟩, ?_, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨c, hc, hzc⟩ := mem_fineContourOpen_exists_cell hz
    exact garnettFineColor_true_norm_lt hf hb hε₀ hε₁ hc hzc
  · intro z ⟨hz_ball, hz_not⟩
    obtain ⟨c, hc, hzc⟩ := notMem_fineContourOpen_exists_cell hr₀.le hr₁
      (by omega) (by omega) (by omega) col hz_ball hz_not
    exact garnettFineColor_false_norm_gt hf hb hε₀ hε₁ hc hzc
  · intro e hcol z hz
    have hL := fineEdge_arc_subset_leftCell hM hN hS hr₀.le hr₁ e hz
    have hR := fineEdge_arc_subset_rightCell hM hN hS hr₀.le hr₁ e hz
    cases hcl : col (e.leftCell hM hN hS) <;> cases hcr : col (e.rightCell hM hN hS)
    · exact absurd (hcl.trans hcr.symm) hcol
    · exact ⟨garnettFineColor_false_norm_gt hf hb hε₀ hε₁ hcl hL,
        garnettFineColor_true_norm_lt hf hb hε₀ hε₁ hcr hR⟩
    · exact ⟨garnettFineColor_false_norm_gt hf hb hε₀ hε₁ hcr hR,
        garnettFineColor_true_norm_lt hf hb hε₀ hε₁ hcl hL⟩
    · exact absurd (hcl.trans hcr.symm) hcol
  · exact fineContour_frontier_subset hM hN hS hr₀ hr₁ col

end FineColoring

/-! ### 4. Uniform Endpoint Pseudohyperbolic Spacing -/

section EndpointSpacing

private lemma diskSubarc_endpoints_mem_ball {s : DiskCarlesonSubarc} (hs : s.InUnitDisc) :
    s.leftEndpoint ∈ ball (0 : ℂ) 1 ∧ s.rightEndpoint ∈ ball (0 : ℂ) 1 ∧
      s.leftEndpoint ≠ s.rightEndpoint := by
  have h1 := hs.arc_subset_ball
  have hl_arc : s.leftEndpoint ∈ s.arc := by
    cases s with
    | radial r₁ r₂ θ => exact ⟨r₁, ⟨le_rfl, hs.2.1.le⟩, rfl⟩
    | circular r θ₁ θ₂ => exact ⟨θ₁, ⟨le_rfl, sub_nonneg.mp hs.2.2.1.le⟩, rfl⟩
  have hr_arc : s.rightEndpoint ∈ s.arc := by
    cases s with
    | radial r₁ r₂ θ => exact ⟨r₂, ⟨hs.2.1.le, le_rfl⟩, rfl⟩
    | circular r θ₁ θ₂ => exact ⟨θ₂, ⟨sub_nonneg.mp hs.2.2.1.le, le_rfl⟩, rfl⟩
  refine ⟨h1 hl_arc, h1 hr_arc, ?_⟩
  cases s with
  | radial r₁ r₂ θ =>
      intro heq
      have hn := congrArg norm heq
      simp only [DiskCarlesonSubarc.leftEndpoint_radial, DiskCarlesonSubarc.rightEndpoint_radial,
        norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
        Real.norm_of_nonneg hs.1, Real.norm_of_nonneg (hs.1.trans hs.2.1.le)] at hn
      exact hs.2.1.ne hn
  | circular r θ₁ θ₂ =>
      intro heq
      have hrad := hs.1
      have hlt : 0 < θ₂ - θ₁ := hs.2.2.1
      have hle : θ₂ - θ₁ ≤ Real.pi := hs.2.2.2
      have hn := norm_pcirc_sub_pcirc_same_rad hrad.le θ₁ θ₂
      rw [DiskCarlesonSubarc.leftEndpoint_circular, DiskCarlesonSubarc.rightEndpoint_circular]
        at heq
      rw [heq, sub_self, norm_zero] at hn
      have hsin_le : (2 / Real.pi) * ((θ₂ - θ₁) / 2) ≤ |Real.sin ((θ₁ - θ₂) / 2)| := by
        have h1 : |(θ₂ - θ₁) / 2| ≤ Real.pi / 2 := by
          rw [abs_of_pos (by linarith)]; linarith
        have := Real.mul_abs_le_abs_sin h1
        rw [abs_of_pos (by linarith)] at this
        rw [show (θ₁ - θ₂) / 2 = -((θ₂ - θ₁) / 2) by ring, Real.sin_neg, abs_neg]
        linarith
      have hpos : 0 < 2 * r * |Real.sin ((θ₁ - θ₂) / 2)| := by
        have hsin_pos : 0 < |Real.sin ((θ₁ - θ₂) / 2)| :=
          lt_of_lt_of_le (by positivity) hsin_le
        positivity
      linarith

private lemma outer_pseudoDist_bounds {a b' : ℂ} {w Δ : ℝ}
    (ha_lo : 1 - w ≤ ‖a‖) (ha_hi : ‖a‖ ≤ 1 - w / 2)
    (hb_lo : 1 - w ≤ ‖b'‖) (hb_hi : ‖b'‖ ≤ 1 - w / 2)
    (hw0 : 0 < w) (hw4 : w < 1 / 4) (hΔ0 : 0 < Δ) (hΔ_le : Δ ≤ w / 130)
    (hsub_lo : 3 / (2 * Real.pi) * Δ ≤ ‖a - b'‖) (hsub_hi : ‖a - b'‖ ≤ Δ) :
    3 / (6 * Real.pi) * (Δ / w) ≤ diskPseudoDist a b' ∧
      diskPseudoDist a b' ≤ 2 * (Δ / w) := by
  have ha1 : ‖a‖ < 1 := by linarith
  have hb1 : ‖b'‖ < 1 := by linarith
  have hden_ne : 1 - star b' * a ≠ 0 := by
    have h1 := norm_sub_norm_le (1 : ℂ) (star b' * a)
    simp only [norm_one, norm_mul, norm_star] at h1
    exact norm_pos_iff.mp (by nlinarith [norm_nonneg a, norm_nonneg b'])
  have hden_pos : 0 < ‖1 - star b' * a‖ := norm_pos_iff.mpr hden_ne
  have hden_lo : w / 2 ≤ ‖1 - star b' * a‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) (star b' * a)
    simp only [norm_one, norm_mul, norm_star] at h1
    nlinarith [norm_nonneg a, norm_nonneg b']
  have hden_hi : ‖1 - star b' * a‖ ≤ 3 * w := by
    have hid : 1 - star b' * a = ((1 - ‖b'‖ ^ 2 : ℝ) : ℂ) - star b' * (a - b') := by
      have hmul : star b' * b' = ((‖b'‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      rw [Complex.ofReal_sub, Complex.ofReal_one, ← hmul]; ring
    have h1 : ‖((1 - ‖b'‖ ^ 2 : ℝ) : ℂ)‖ = 1 - ‖b'‖ ^ 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by nlinarith [norm_nonneg b'])]
    have h2 : ‖star b' * (a - b')‖ = ‖b'‖ * ‖a - b'‖ := by rw [norm_mul, norm_star]
    have htri := (hid ▸ norm_sub_le ((1 - ‖b'‖ ^ 2 : ℝ) : ℂ) (star b' * (a - b'))).trans_eq
      (by rw [h1, h2])
    nlinarith [norm_nonneg b', norm_nonneg (a - b')]
  rw [diskPseudoDist_def, diskMobiusSub_def, norm_div]
  refine ⟨?_, ?_⟩
  · calc 3 / (6 * Real.pi) * (Δ / w) = (3 / (2 * Real.pi) * Δ) / (3 * w) := by ring
      _ ≤ ‖a - b'‖ / ‖1 - star b' * a‖ :=
          div_le_div₀ (by positivity) hsub_lo hden_pos hden_hi
  · calc ‖a - b'‖ / ‖1 - star b' * a‖ ≤ Δ / (w / 2) :=
          div_le_div₀ hΔ0.le hsub_hi (by positivity) hden_lo
      _ = 2 * (Δ / w) := by ring

/-- **Uniform endpoint pseudohyperbolic spacing**: for any `ε ∈ (0, 1)`, there exist
`0 < δ₁ ≤ δ₂ < 1` bounding `diskPseudoDist leftEndpoint rightEndpoint` across all fine polar
edges `GarnettFineEdge (fineInnerNRad ε) (fineNSub ε) (fineNSub ε)`. -/
theorem garnettFineEdge_endpoint_pseudoDist_bounds {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ δ₁ δ₂ : ℝ, 0 < δ₁ ∧ δ₁ ≤ δ₂ ∧ δ₂ < 1 ∧
      ∀ e : GarnettFineEdge (fineInnerNRad ε) (fineNSub ε) (fineNSub ε),
        δ₁ ≤ diskPseudoDist (e.toSubarc (fineCoreRadius ε)).leftEndpoint
          (e.toSubarc (fineCoreRadius ε)).rightEndpoint ∧
        diskPseudoDist (e.toSubarc (fineCoreRadius ε)).leftEndpoint
          (e.toSubarc (fineCoreRadius ε)).rightEndpoint ≤ δ₂ := by
  set M := fineInnerNRad ε
  set N := fineNSub ε
  set S := fineNSub ε
  set r₀ := fineCoreRadius ε
  have hr₀ : 0 < r₀ := fineCoreRadius_pos hε₀
  have hr₁ : r₀ < annulusRadLo := fineCoreRadius_lt_annulusRadLo ε
  have hS65 : 65 ≤ S := fineNSub_ge hε₀ hε₁
  have hS0 : 0 < S := by omega
  have hN0 : 0 < N := by dsimp [N]; omega
  let innerSet : Finset (GarnettFineEdge M N S) :=
    (Finset.univ.image .coreCirc) ∪
    (Finset.univ.image fun p : Fin (M - 1) × Fin (64 * S) ↦ .innerCirc p.1 p.2) ∪
    (Finset.univ.image .annCirc) ∪
    (Finset.univ.image fun p : Fin M × Fin (64 * S) ↦ .innerRad p.1 p.2)
  have hne_in : innerSet.Nonempty :=
    ⟨.coreCirc ⟨0, by omega⟩, Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)))⟩
  let D_in : Finset ℝ :=
    innerSet.image fun e ↦ diskPseudoDist (e.toSubarc r₀).leftEndpoint
      (e.toSubarc r₀).rightEndpoint
  have hD_in : D_in.Nonempty := hne_in.image _
  have hD_in_bounds : ∀ d ∈ D_in, 0 < d ∧ d < 1 := by
    intro d hd
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hl, hr, hne⟩ := diskSubarc_endpoints_mem_ball (fineEdge_inUnitDisc hr₀ hr₁ e)
    exact ⟨diskPseudoDist_pos_of_ne hl hr hne, diskPseudoDist_lt_one hl hr⟩
  have hδin₁_pos : 0 < D_in.min' hD_in := (hD_in_bounds _ (D_in.min'_mem hD_in)).1
  have hδin₂_lt : D_in.max' hD_in < 1 := (hD_in_bounds _ (D_in.max'_mem hD_in)).2
  let δ_out₁ : ℝ := 3 / (12 * Real.pi * (S : ℝ))
  let δ_out₂ : ℝ := 1 / (S : ℝ)
  have hδout₁_pos : 0 < δ_out₁ := by positivity
  have hδout₂_lt : δ_out₂ < 1 := by
    dsimp [δ_out₂]; rw [div_lt_one (Nat.cast_pos.mpr hS0)]
    exact_mod_cast (by omega : 1 < S)
  refine ⟨min (D_in.min' hD_in) δ_out₁, max (D_in.max' hD_in) δ_out₂,
    lt_min hδin₁_pos hδout₁_pos, ?_, max_lt hδin₂_lt hδout₂_lt, fun e ↦ ?_⟩
  · have h1 : D_in.min' hD_in ≤ D_in.max' hD_in := Finset.min'_le _ _ (D_in.max'_mem hD_in)
    exact (min_le_left _ _).trans (h1.trans (le_max_left _ _))
  · have in_D_in : e ∈ innerSet →
        min (D_in.min' hD_in) δ_out₁ ≤
          diskPseudoDist (e.toSubarc r₀).leftEndpoint (e.toSubarc r₀).rightEndpoint ∧
        diskPseudoDist (e.toSubarc r₀).leftEndpoint (e.toSubarc r₀).rightEndpoint ≤
          max (D_in.max' hD_in) δ_out₂ := fun he ↦
      ⟨(min_le_left _ _).trans
          (Finset.min'_le D_in _ (Finset.mem_image_of_mem _ he)),
        (Finset.le_max' D_in _ (Finset.mem_image_of_mem _ he)).trans (le_max_left _ _)⟩
    have outer_fin : ∀ (b : GarnettDyadicBox) {a b' : ℂ},
        1 - b.width ≤ ‖a‖ → ‖a‖ ≤ 1 - b.width / 2 →
        1 - b.width ≤ ‖b'‖ → ‖b'‖ ≤ 1 - b.width / 2 →
        3 / (2 * Real.pi) * (b.width / (2 * (S : ℝ))) ≤ ‖a - b'‖ →
        ‖a - b'‖ ≤ b.width / (2 * (S : ℝ)) →
        min (D_in.min' hD_in) δ_out₁ ≤ diskPseudoDist a b' ∧
          diskPseudoDist a b' ≤ max (D_in.max' hD_in) δ_out₂ :=
      fun b {a b'} ha1 ha2 hb1 hb2 hlo hhi ↦ by
        have hS65R : (65 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS65
        have hΔ_le : b.width / (2 * (S : ℝ)) ≤ b.width / 130 :=
          div_le_div_of_nonneg_left b.width_pos.le (by norm_num) (by linarith)
        obtain ⟨h1, h2⟩ := outer_pseudoDist_bounds ha1 ha2 hb1 hb2 b.width_pos b.width_lt_quarter
          (div_pos b.width_pos (by positivity)) hΔ_le hlo hhi
        have h1eq : 3 / (6 * Real.pi) * ((b.width / (2 * (S : ℝ))) / b.width) = δ_out₁ := by
          dsimp [δ_out₁]; field_simp [b.width_pos.ne', Real.pi_ne_zero,
            Nat.cast_ne_zero.mpr hS0.ne']; ring
        have h2eq : 2 * ((b.width / (2 * (S : ℝ))) / b.width) = δ_out₂ := by
          dsimp [δ_out₂]; field_simp [b.width_pos.ne', Nat.cast_ne_zero.mpr hS0.ne']
        rw [h1eq] at h1; rw [h2eq] at h2
        exact ⟨(min_le_right _ _).trans h1, h2.trans (le_max_right _ _)⟩
    cases e with
    | coreCirc j =>
        exact in_D_in (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))))
    | innerCirc k j =>
        exact in_D_in (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (k, j))))))
    | annCirc j =>
        exact in_D_in (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ j))))
    | innerRad k j =>
        exact in_D_in (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ (k, j))))
    | outerCirc b i j =>
        set r := b.radLo + ((i.1 : ℝ) + 1) * fineOuterRadStep b N
        have hr_nn : 0 ≤ r := by
          have := b.radLo_pos; have := fineOuterRadStep_nonneg b N; positivity
        have hr_lo : 1 - b.width ≤ r := by
          dsimp [r]; rw [← GarnettDyadicBox.radLo_def]
          have := fineOuterRadStep_nonneg b N; nlinarith
        have hr_hi : r ≤ 1 - b.width / 2 := by
          dsimp [r]; rw [← GarnettDyadicBox.radHi_def]
          have := fineOuter_rad_hi_le b (by have := i.isLt; omega : i.1 + 1 ≤ N) hN0
          push_cast at this; exact this
        have hr1 : r ≤ 1 := by linarith [b.width_pos]
        have hN34 : 3 / 4 ≤ r := by linarith [b.width_lt_quarter]
        have hΔθ : fineOuterAngStep b S = b.width / (2 * (S : ℝ)) := rfl
        have hbw := b.width_pos
        have hsin_le : |Real.sin ((b.width / (2 * (S : ℝ))) / 2)| ≤ b.width / (4 * (S : ℝ)) := by
          refine (Real.abs_sin_le_abs).trans_eq ?_
          rw [abs_of_pos (by positivity)]; ring
        have hsin_ge : (2 / Real.pi) * (b.width / (4 * (S : ℝ))) ≤
            |Real.sin (-(b.width / (2 * (S : ℝ))) / 2)| := by
          have hle_pi : |b.width / (4 * (S : ℝ))| ≤ Real.pi / 2 := by
            rw [abs_of_pos (div_pos b.width_pos (by positivity))]
            have := b.width_lt_quarter
            have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS0
            have : b.width / (4 * (S : ℝ)) ≤ (1 / 4) / 4 :=
              div_le_div₀ (by positivity) this.le (by norm_num) (by linarith)
            linarith [Real.two_le_pi]
          have hm := Real.mul_abs_le_abs_sin hle_pi
          rw [abs_of_pos (div_pos b.width_pos (by positivity))] at hm
          rw [show -(b.width / (2 * (S : ℝ))) / 2 = -(b.width / (4 * (S : ℝ))) by ring,
            Real.sin_neg, abs_neg]
          linarith
        have hsub_eq :
            ‖((GarnettFineEdge.outerCirc b i j :
                GarnettFineEdge M N S).toSubarc r₀).leftEndpoint -
              ((GarnettFineEdge.outerCirc b i j :
                GarnettFineEdge M N S).toSubarc r₀).rightEndpoint‖ =
              2 * r * |Real.sin (-(b.width / (2 * (S : ℝ))) / 2)| := by
          rw [toSubarc_outerCirc_eq]
          simp only [DiskCarlesonSubarc.leftEndpoint_circular,
            DiskCarlesonSubarc.rightEndpoint_circular]
          rw [norm_pcirc_sub_pcirc_same_rad hr_nn]
          congr 2; rw [hΔθ]; ring_nf
        have hsub_eq2 :
            |Real.sin (-(b.width / (2 * (S : ℝ))) / 2)| =
              |Real.sin ((b.width / (2 * (S : ℝ))) / 2)| := by
          rw [show -(b.width / (2 * (S : ℝ))) / 2 = -((b.width / (2 * (S : ℝ))) / 2) by ring,
            Real.sin_neg, abs_neg]
        have hnL :
            ‖((GarnettFineEdge.outerCirc b i j :
                GarnettFineEdge M N S).toSubarc r₀).leftEndpoint‖ = r := by
          rw [toSubarc_outerCirc_eq, DiskCarlesonSubarc.leftEndpoint_circular]
          exact norm_pcirc hr_nn _
        have hnR :
            ‖((GarnettFineEdge.outerCirc b i j :
                GarnettFineEdge M N S).toSubarc r₀).rightEndpoint‖ = r := by
          rw [toSubarc_outerCirc_eq, DiskCarlesonSubarc.rightEndpoint_circular]
          exact norm_pcirc hr_nn _
        refine outer_fin b (hnL ▸ hr_lo) (hnL ▸ hr_hi) (hnR ▸ hr_lo) (hnR ▸ hr_hi) ?_ ?_
        · rw [hsub_eq]
          calc 3 / (2 * Real.pi) * (b.width / (2 * (S : ℝ)))
              = 2 * (3 / 4) * ((2 / Real.pi) * (b.width / (4 * (S : ℝ)))) := by
                field_simp [Real.pi_ne_zero]; ring
            _ ≤ 2 * r * |Real.sin (-(b.width / (2 * (S : ℝ))) / 2)| := by gcongr
        · rw [hsub_eq, hsub_eq2]
          calc 2 * r * |Real.sin ((b.width / (2 * (S : ℝ))) / 2)|
              ≤ 2 * 1 * (b.width / (4 * (S : ℝ))) := by gcongr
            _ = b.width / (2 * (S : ℝ)) := by ring
    | outerTransCirc b hb j =>
        set r := b.radLo
        have hr_nn : 0 ≤ r := b.radLo_pos.le
        have hr_lo : 1 - b.width ≤ r := b.radLo_def.le
        have hr_hi : r ≤ 1 - b.width / 2 := b.radLo_lt_radHi.le.trans b.radHi_def.le
        have hr1 : r ≤ 1 := by linarith [b.width_pos]
        have hN34 : 3 / 4 ≤ r := b.radLo_gt_three_quarters.le
        have hΔθ : fineOuterAngStep b S = b.width / (2 * (S : ℝ)) := rfl
        have hbw := b.width_pos
        have hsin_le : |Real.sin ((b.width / (2 * (S : ℝ))) / 2)| ≤ b.width / (4 * (S : ℝ)) := by
          refine (Real.abs_sin_le_abs).trans_eq ?_
          rw [abs_of_pos (by positivity)]; ring
        have hsin_ge : (2 / Real.pi) * (b.width / (4 * (S : ℝ))) ≤
            |Real.sin (-(b.width / (2 * (S : ℝ))) / 2)| := by
          have hle_pi : |b.width / (4 * (S : ℝ))| ≤ Real.pi / 2 := by
            rw [abs_of_pos (div_pos b.width_pos (by positivity))]
            have := b.width_lt_quarter
            have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS0
            have : b.width / (4 * (S : ℝ)) ≤ (1 / 4) / 4 :=
              div_le_div₀ (by positivity) this.le (by norm_num) (by linarith)
            linarith [Real.two_le_pi]
          have hm := Real.mul_abs_le_abs_sin hle_pi
          rw [abs_of_pos (div_pos b.width_pos (by positivity))] at hm
          rw [show -(b.width / (2 * (S : ℝ))) / 2 = -(b.width / (4 * (S : ℝ))) by ring,
            Real.sin_neg, abs_neg]
          linarith
        have hsub_eq :
            ‖((GarnettFineEdge.outerTransCirc b hb j :
                GarnettFineEdge M N S).toSubarc r₀).leftEndpoint -
              ((GarnettFineEdge.outerTransCirc b hb j :
                GarnettFineEdge M N S).toSubarc r₀).rightEndpoint‖ =
              2 * r * |Real.sin (-(b.width / (2 * (S : ℝ))) / 2)| := by
          rw [toSubarc_outerTransCirc_eq]
          simp only [DiskCarlesonSubarc.leftEndpoint_circular,
            DiskCarlesonSubarc.rightEndpoint_circular]
          rw [norm_pcirc_sub_pcirc_same_rad hr_nn]
          congr 2; rw [hΔθ]; ring_nf
        have hsub_eq2 :
            |Real.sin (-(b.width / (2 * (S : ℝ))) / 2)| =
              |Real.sin ((b.width / (2 * (S : ℝ))) / 2)| := by
          rw [show -(b.width / (2 * (S : ℝ))) / 2 = -((b.width / (2 * (S : ℝ))) / 2) by ring,
            Real.sin_neg, abs_neg]
        have hnL :
            ‖((GarnettFineEdge.outerTransCirc b hb j :
                GarnettFineEdge M N S).toSubarc r₀).leftEndpoint‖ = r := by
          rw [toSubarc_outerTransCirc_eq, DiskCarlesonSubarc.leftEndpoint_circular]
          exact norm_pcirc hr_nn _
        have hnR :
            ‖((GarnettFineEdge.outerTransCirc b hb j :
                GarnettFineEdge M N S).toSubarc r₀).rightEndpoint‖ = r := by
          rw [toSubarc_outerTransCirc_eq, DiskCarlesonSubarc.rightEndpoint_circular]
          exact norm_pcirc hr_nn _
        refine outer_fin b (hnL ▸ hr_lo) (hnL ▸ hr_hi) (hnR ▸ hr_lo) (hnR ▸ hr_hi) ?_ ?_
        · rw [hsub_eq]
          calc 3 / (2 * Real.pi) * (b.width / (2 * (S : ℝ)))
              = 2 * (3 / 4) * ((2 / Real.pi) * (b.width / (4 * (S : ℝ)))) := by
                field_simp [Real.pi_ne_zero]; ring
            _ ≤ 2 * r * |Real.sin (-(b.width / (2 * (S : ℝ))) / 2)| := by gcongr
        · rw [hsub_eq, hsub_eq2]
          calc 2 * r * |Real.sin ((b.width / (2 * (S : ℝ))) / 2)|
              ≤ 2 * 1 * (b.width / (4 * (S : ℝ))) := by gcongr
            _ = b.width / (2 * (S : ℝ)) := by ring
    | outerRad b i j =>
        set r₁ := b.radLo + (i.1 : ℝ) * fineOuterRadStep b N
        set r₂ := b.radLo + ((i.1 : ℝ) + 1) * fineOuterRadStep b N
        have hr₁_nn : 0 ≤ r₁ := by
          have := b.radLo_pos; have := fineOuterRadStep_nonneg b N; positivity
        have hr₂_nn : 0 ≤ r₂ := by
          have := b.radLo_pos; have := fineOuterRadStep_nonneg b N; positivity
        have hr₁_lo : 1 - b.width ≤ r₁ := by
          dsimp [r₁]; rw [← GarnettDyadicBox.radLo_def]
          have := fineOuterRadStep_nonneg b N; nlinarith
        have hr₁_hi : r₁ ≤ 1 - b.width / 2 := by
          dsimp [r₁]; rw [← GarnettDyadicBox.radHi_def]
          exact fineOuter_rad_hi_le b i.isLt.le hN0
        have hr₂_lo : 1 - b.width ≤ r₂ := by
          dsimp [r₂]; rw [← GarnettDyadicBox.radLo_def]
          have := fineOuterRadStep_nonneg b N; nlinarith
        have hr₂_hi : r₂ ≤ 1 - b.width / 2 := by
          dsimp [r₂]; rw [← GarnettDyadicBox.radHi_def]
          have := fineOuter_rad_hi_le b i.isLt hN0; push_cast at this; exact this
        have hsub_eq :
            ‖((GarnettFineEdge.outerRad b i j :
                GarnettFineEdge M N S).toSubarc r₀).leftEndpoint -
              ((GarnettFineEdge.outerRad b i j :
                GarnettFineEdge M N S).toSubarc r₀).rightEndpoint‖ =
              b.width / (2 * (S : ℝ)) := by
          rw [toSubarc_outerRad_eq]
          simp only [DiskCarlesonSubarc.leftEndpoint_radial,
            DiskCarlesonSubarc.rightEndpoint_radial]
          rw [← sub_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, ← Complex.ofReal_sub,
            Complex.norm_real, Real.norm_eq_abs]
          have hdiff : r₁ - r₂ = -(b.width / (2 * (S : ℝ))) := by
            dsimp [r₁, r₂]
            rw [fineOuterRadStep_def, show (N : ℝ) = (S : ℝ) from rfl]
            ring
          rw [hdiff, abs_neg, abs_of_pos (div_pos b.width_pos (by positivity))]
        have hnL :
            ‖((GarnettFineEdge.outerRad b i j :
                GarnettFineEdge M N S).toSubarc r₀).leftEndpoint‖ = r₁ := by
          rw [toSubarc_outerRad_eq, DiskCarlesonSubarc.leftEndpoint_radial]
          exact norm_pcirc hr₁_nn _
        have hnR :
            ‖((GarnettFineEdge.outerRad b i j :
                GarnettFineEdge M N S).toSubarc r₀).rightEndpoint‖ = r₂ := by
          rw [toSubarc_outerRad_eq, DiskCarlesonSubarc.rightEndpoint_radial]
          exact norm_pcirc hr₂_nn _
        refine outer_fin b (hnL ▸ hr₁_lo) (hnL ▸ hr₁_hi) (hnR ▸ hr₂_lo) (hnR ▸ hr₂_hi) ?_ ?_
        · rw [hsub_eq]
          have hpi3 : 3 / (2 * Real.pi) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith [Real.pi_gt_three]
          nlinarith [div_pos b.width_pos (by positivity : (0 : ℝ) < 2 * (S : ℝ))]
        · rw [hsub_eq]

end EndpointSpacing

end PaperLib.Analysis.InnerFunctionRegularity
