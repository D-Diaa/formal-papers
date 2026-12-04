module

public import PaperLib.Analysis.NonlinearKineticDecoupling.VinogradovMeanValue
public import PaperLib.Analysis.NonlinearKineticDecoupling.WavePacket
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Dilated Frenet Tubes and Affine Symmetry for the Moment Curve

This module develops the geometric and Fourier-analytic primitives for the moment curve
`EuclideanSpace.momentCurve k`: dilated anisotropic Frenet balls and tubes, frequency-space affine
pullbacks on Schwartz space with exact `Lᵖ` and bilinear integral scaling formulas, exact
lower-triangular affine symmetries preserving `EuclideanSpace.momentCurve k` and mapping Frenet
balls bijectively onto rescaled Frenet balls, and coarse-tube absorption.

## Main declarations

- Dilated Frenet balls and tubes: `MeasureTheory.momentFrenetBall`,
  `MeasureTheory.momentFrenetBall_def`, `MeasureTheory.mem_momentFrenetBall_iff`,
  `MeasureTheory.momentCurve_mem_momentFrenetBall`, `MeasureTheory.exists_notMem_momentFrenetBall`,
  `MeasureTheory.momentTube`, `MeasureTheory.momentTube_def`, `MeasureTheory.mem_momentTube_iff`,
  `MeasureTheory.momentTube_one_eq_frenetTube`, `MeasureTheory.momentTube_eq_momentFrenetBall`,
  `MeasureTheory.momentFrenetBall_mono`, `MeasureTheory.momentTube_mono_lam`,
  `MeasureTheory.iteratedDeriv_momentCurve_taylor`,
  `MeasureTheory.momentFrenetBall_subset_unit_coarse`.
- Frequency-space affine pullbacks: `MeasureTheory.schwartzTranslate`,
  `MeasureTheory.schwartzTranslate_apply`, `MeasureTheory.schwartzAffineFreq`,
  `MeasureTheory.fourier_schwartzAffineFreq`, `MeasureTheory.tsupport_fourier_schwartzAffineFreq`,
  `MeasureTheory.measure_map_continuousLinearEquiv`, `MeasureTheory.det_adjoint_eq_det`,
  `MeasureTheory.continuousLinearEquivAdjoint`, `MeasureTheory.continuousLinearEquivAdjoint_apply`,
  `MeasureTheory.integral_comp_continuousLinearEquiv`, `MeasureTheory.schwartzAffineFreq_apply`,
  `MeasureTheory.norm_schwartzAffineFreq_apply`, `MeasureTheory.eLpNorm_schwartzAffineFreq`,
  `MeasureTheory.lintegral_mul_schwartzAffineFreq`.
- Exact affine symmetry of the moment curve: `MeasureTheory.momentAffineLin`,
  `MeasureTheory.momentAffineLin_apply`, `MeasureTheory.momentAffineLin_momentCurve`,
  `MeasureTheory.momentAffineLin_iteratedDeriv`, `MeasureTheory.momentAffineLin_comp`,
  `MeasureTheory.momentAffineLin_zero_one`, `MeasureTheory.momentAffineEquiv`,
  `MeasureTheory.momentAffineEquiv_apply`, `MeasureTheory.det_momentAffineLin`,
  `MeasureTheory.det_momentAffineLin_one`, `MeasureTheory.image_momentFrenetBall_momentAffine`.
-/

@[expose] public section

namespace MeasureTheory

open Complex Real FourierTransform
open scoped ENNReal ContDiff SchwartzMap RealInnerProductSpace Matrix

/-! ### Section 1: Dilated Frenet Tubes and Coarse-Tube Absorption -/

section DilatedFrenetTube

/-- Anisotropic Frenet tube around `EuclideanSpace.momentCurve k` centered at `t₀` with scale
parameter `h ≥ 0` and dilation factor `lam ≥ 0`. -/
noncomputable def momentFrenetBall (k : ℕ) (lam h t₀ : ℝ) :
    Set (EuclideanSpace ℝ (Fin k)) :=
  {x | ∃ c : Fin k → ℝ, (∀ j : Fin k, |c j| ≤ lam * h ^ (j.1 + 1)) ∧
    x = EuclideanSpace.momentCurve k t₀ +
      ∑ j : Fin k, c j • iteratedDeriv (j.1 + 1) (EuclideanSpace.momentCurve k) t₀}

/-- Definitional unfolding of `momentFrenetBall`. -/
lemma momentFrenetBall_def (k : ℕ) (lam h t₀ : ℝ) :
    momentFrenetBall k lam h t₀ =
      {x | ∃ c : Fin k → ℝ, (∀ j : Fin k, |c j| ≤ lam * h ^ (j.1 + 1)) ∧
        x = EuclideanSpace.momentCurve k t₀ +
          ∑ j : Fin k, c j • iteratedDeriv (j.1 + 1) (EuclideanSpace.momentCurve k) t₀} := rfl

/-- Membership characterization for `momentFrenetBall k lam h t₀`. -/
@[grind =]
lemma mem_momentFrenetBall_iff {k : ℕ} {lam h t₀ : ℝ} {x : EuclideanSpace ℝ (Fin k)} :
    x ∈ momentFrenetBall k lam h t₀ ↔
      ∃ c : Fin k → ℝ, (∀ j : Fin k, |c j| ≤ lam * h ^ (j.1 + 1)) ∧
        x = EuclideanSpace.momentCurve k t₀ +
          ∑ j : Fin k, c j • iteratedDeriv (j.1 + 1) (EuclideanSpace.momentCurve k) t₀ := Iff.rfl

/-- Positive non-vacuity witness: `EuclideanSpace.momentCurve k t₀` belongs to
`momentFrenetBall k lam h t₀` whenever `0 ≤ lam` and `0 ≤ h`. -/
lemma momentCurve_mem_momentFrenetBall {k : ℕ} {lam h : ℝ} (hlam : 0 ≤ lam) (hh : 0 ≤ h)
    (t₀ : ℝ) : EuclideanSpace.momentCurve k t₀ ∈ momentFrenetBall k lam h t₀ := by
  refine mem_momentFrenetBall_iff.mpr ⟨0, fun j ↦ ?_, by simp⟩
  simp only [Pi.zero_apply, abs_zero]
  exact mul_nonneg hlam (pow_nonneg hh _)

/-- Negative non-tautology witness: for every `1 ≤ k` and all `lam, h, t₀ : ℝ`, there exists a
point in `EuclideanSpace ℝ (Fin k)` outside `momentFrenetBall k lam h t₀`. -/
lemma exists_notMem_momentFrenetBall {k : ℕ} (hk : 1 ≤ k) (lam h t₀ : ℝ) :
    ∃ x : EuclideanSpace ℝ (Fin k), x ∉ momentFrenetBall k lam h t₀ := by
  refine ⟨WithLp.toLp 2 fun _ : Fin k ↦ t₀ + lam * h + 1, fun hx ↦ ?_⟩
  rcases mem_momentFrenetBall_iff.mp hx with ⟨c, hc, hEq⟩
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin k) ↦ v ⟨0, hk⟩) hEq
  simp only [WithLp.ofLp_add, Pi.add_apply, EuclideanSpace.momentCurve_apply, zero_add, pow_one,
    WithLp.ofLp_sum, Finset.sum_apply] at h0
  have hsum : (∑ j : Fin k,
      (c j • iteratedDeriv (j.1 + 1) (EuclideanSpace.momentCurve k) t₀) ⟨0, hk⟩) =
      c ⟨0, hk⟩ := by
    rw [Finset.sum_eq_single (⟨0, hk⟩ : Fin k)]
    · simp [bourgainDemeterIteratedDeriv_momentCurve]
    · intro j _ hj0
      have hjpos : 1 < j.1 + 1 := by
        have : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h)
        omega
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        bourgainDemeterIteratedDeriv_momentCurve,
        Nat.descFactorial_eq_zero_iff_lt.mpr hjpos, Nat.cast_zero, zero_mul, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum] at h0
  have hc0 : |c ⟨0, hk⟩| ≤ lam * h := by simpa using hc ⟨0, hk⟩
  have hle : c ⟨0, hk⟩ ≤ lam * h := (le_abs_self _).trans hc0
  linarith

/-- Dilated anisotropic Frenet tube over an interval `I ⊆ ℝ` at scale `δ` with dilation `lam`. -/
noncomputable def momentTube (k : ℕ) (lam δ : ℝ) (I : Set ℝ) :
    Set (EuclideanSpace ℝ (Fin k)) :=
  let tMid : ℝ := (sInf I + sSup I) / 2
  {x | ∃ c : Fin k → ℝ,
    (∀ j : Fin k, |c j| ≤ lam * δ ^ (((j.1 + 1 : ℕ) : ℝ) / (k : ℝ))) ∧
    x = EuclideanSpace.momentCurve k tMid +
      ∑ j : Fin k, c j • iteratedDeriv (j.1 + 1) (EuclideanSpace.momentCurve k) tMid}

/-- Definitional unfolding of `momentTube`. -/
lemma momentTube_def (k : ℕ) (lam δ : ℝ) (I : Set ℝ) :
    momentTube k lam δ I =
      let tMid : ℝ := (sInf I + sSup I) / 2
      {x | ∃ c : Fin k → ℝ,
        (∀ j : Fin k, |c j| ≤ lam * δ ^ (((j.1 + 1 : ℕ) : ℝ) / (k : ℝ))) ∧
        x = EuclideanSpace.momentCurve k tMid +
          ∑ j : Fin k, c j • iteratedDeriv (j.1 + 1) (EuclideanSpace.momentCurve k) tMid} := rfl

/-- Membership characterization for `momentTube k lam δ I`. -/
@[grind =]
lemma mem_momentTube_iff {k : ℕ} {lam δ : ℝ} {I : Set ℝ} {x : EuclideanSpace ℝ (Fin k)} :
    x ∈ momentTube k lam δ I ↔
      ∃ c : Fin k → ℝ,
        (∀ j : Fin k, |c j| ≤ lam * δ ^ (((j.1 + 1 : ℕ) : ℝ) / (k : ℝ))) ∧
        x = EuclideanSpace.momentCurve k ((sInf I + sSup I) / 2) +
          ∑ j : Fin k, c j •
            iteratedDeriv (j.1 + 1) (EuclideanSpace.momentCurve k) ((sInf I + sSup I) / 2) :=
  Iff.rfl

/-- At dilation factor `1`, `momentTube k 1 δ I` coincides with `momentCurveFrenetTube k δ I`. -/
@[simp]
lemma momentTube_one_eq_frenetTube (k : ℕ) (δ : ℝ) (I : Set ℝ) :
    momentTube k 1 δ I = momentCurveFrenetTube k δ I := by
  ext x
  simp [mem_momentTube_iff, mem_momentCurveFrenetTube_iff]

/-- For `0 ≤ δ`, `momentTube k lam δ I` equals `momentFrenetBall` centered at the midpoint of `I`
with scale `δ ^ (1 / k)`. -/
lemma momentTube_eq_momentFrenetBall {k : ℕ} {lam δ : ℝ} (hδ : 0 ≤ δ) (I : Set ℝ) :
    momentTube k lam δ I =
      momentFrenetBall k lam (δ ^ (1 / (k : ℝ))) ((sInf I + sSup I) / 2) := by
  ext x
  simp only [mem_momentTube_iff, mem_momentFrenetBall_iff]
  have hrpow : ∀ j : Fin k, (δ ^ (1 / (k : ℝ))) ^ (j.1 + 1) =
      δ ^ (((j.1 + 1 : ℕ) : ℝ) / (k : ℝ)) := fun j ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hδ]
    congr 1
    ring
  simp_rw [hrpow]

/-- Monotonicity of `momentFrenetBall` in the dilation factor `lam` and the scale `h`. -/
lemma momentFrenetBall_mono {k : ℕ} {lam₁ lam₂ h₁ h₂ t₀ : ℝ}
    (hlam : lam₁ ≤ lam₂) (hlam₁ : 0 ≤ lam₁) (hh₁ : 0 ≤ h₁) (hh : h₁ ≤ h₂) :
    momentFrenetBall k lam₁ h₁ t₀ ⊆ momentFrenetBall k lam₂ h₂ t₀ := by
  rintro x ⟨c, hc, rfl⟩
  refine ⟨c, fun j ↦ (hc j).trans ?_, rfl⟩
  exact mul_le_mul hlam (pow_le_pow_left₀ hh₁ hh _) (pow_nonneg hh₁ _) (hlam₁.trans hlam)

/-- Monotonicity of `momentTube` in the dilation factor `lam` for `0 ≤ δ`. -/
lemma momentTube_mono_lam {k : ℕ} {lam₁ lam₂ δ : ℝ} (hδ : 0 ≤ δ) (hlam : lam₁ ≤ lam₂)
    (I : Set ℝ) : momentTube k lam₁ δ I ⊆ momentTube k lam₂ δ I := by
  rintro x ⟨c, hc, rfl⟩
  refine ⟨c, fun j ↦ (hc j).trans ?_, rfl⟩
  exact mul_le_mul_of_nonneg_right hlam (Real.rpow_nonneg hδ _)

/-- Exact polynomial Taylor expansion of the `m`-th derivative of `EuclideanSpace.momentCurve k`
around `t₀`. -/
lemma iteratedDeriv_momentCurve_taylor (k m : ℕ) (t₀ s : ℝ) :
    iteratedDeriv m (EuclideanSpace.momentCurve k) s =
      ∑ l ∈ Finset.range (k + 1 - m),
        ((s - t₀) ^ l / (l.factorial : ℝ)) •
          iteratedDeriv (m + l) (EuclideanSpace.momentCurve k) t₀ := by
  ext i
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [bourgainDemeterIteratedDeriv_momentCurve, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul]
  by_cases hmi : i.1 + 1 < m
  · have hdesc : (i.1 + 1).descFactorial m = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hmi
    rw [hdesc, Nat.cast_zero, zero_mul]
    symm
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    have hdesc' : (i.1 + 1).descFactorial (m + l) = 0 :=
      Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    rw [hdesc', Nat.cast_zero, zero_mul, mul_zero]
  · push Not at hmi
    set d := i.1 + 1 - m with hd_def
    have hd_lt : d < k + 1 - m := by omega
    rw [show s ^ d = ((s - t₀) + t₀) ^ d by ring, add_pow, Finset.mul_sum]
    have hfilter : ∑ l ∈ Finset.range (k + 1 - m),
        (s - t₀) ^ l / (l.factorial : ℝ) *
          (((i.1 + 1).descFactorial (m + l) : ℝ) * t₀ ^ (i.1 + 1 - (m + l))) =
        ∑ l ∈ Finset.range (d + 1),
          (s - t₀) ^ l / (l.factorial : ℝ) *
            (((i.1 + 1).descFactorial (m + l) : ℝ) * t₀ ^ (i.1 + 1 - (m + l))) := by
      refine (Finset.sum_subset (Finset.range_mono (by omega)) fun l _ hl ↦ ?_).symm
      rw [Finset.mem_range] at hl
      have h0 : (i.1 + 1).descFactorial (m + l) = 0 :=
        Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      rw [h0, Nat.cast_zero, zero_mul, mul_zero]
    rw [hfilter]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [Finset.mem_range] at hl
    have hle : l ≤ d := by omega
    have hsub : i.1 + 1 - (m + l) = d - l := by omega
    rw [hsub]
    have hdesc_split : (i.1 + 1).descFactorial (m + l) =
        (i.1 + 1).descFactorial m * d.descFactorial l := by
      clear hle hsub hl
      induction l with
      | zero => simp
      | succ l ih =>
        rw [← add_assoc, Nat.descFactorial_succ, Nat.descFactorial_succ, ih,
          show i.1 + 1 - (m + l) = d - l by omega]
        ring
    rw [hdesc_split, Nat.cast_mul, Nat.choose_eq_descFactorial_div_factorial,
      Nat.cast_div (Nat.factorial_dvd_descFactorial d l)
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l))]
    ring

private lemma inv_two_pow_mul_factorial_sum_le (n : ℕ) :
    ∑ l ∈ Finset.range (n + 1), (1 : ℝ) / ((2 : ℝ) ^ l * (l.factorial : ℝ)) ≤ 2 := by
  have hle : ∀ l : ℕ, (1 : ℝ) / ((2 : ℝ) ^ l * (l.factorial : ℝ)) ≤ (1 / 2 : ℝ) ^ l := fun l ↦ by
    rw [one_div_pow, one_div_le_one_div (by positivity) (by positivity)]
    have hfac : (1 : ℝ) ≤ (l.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos l
    nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 2) l]
  calc ∑ l ∈ Finset.range (n + 1), (1 : ℝ) / ((2 : ℝ) ^ l * (l.factorial : ℝ))
      ≤ ∑ l ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ l := Finset.sum_le_sum fun l _ ↦ hle l
    _ = ((1 / 2 : ℝ) ^ (n + 1) - 1) / ((1 / 2 : ℝ) - 1) :=
        geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1) (n + 1)
    _ ≤ 2 := by
      have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 1) := by positivity
      have hdiv : ((1 / 2 : ℝ) ^ (n + 1) - 1) / ((1 / 2 : ℝ) - 1) =
          2 * (1 - (1 / 2 : ℝ) ^ (n + 1)) := by ring
      rw [hdiv]
      linarith

/-- **Coarse-tube absorption**: any `lam`-dilated Frenet tube around `t₁` of scale `h` is contained
in the unit-radius (`1`-dilated) Frenet tube around `t₂` of scale `H` whenever `|t₁ - t₂| ≤ H / 2`
and `4 * lam * h ≤ H` (with `h ≤ H`). -/
theorem momentFrenetBall_subset_unit_coarse {k : ℕ} {lam h H t₁ t₂ : ℝ}
    (hlam : 0 ≤ lam) (hh : 0 < h) (hH : h ≤ H) (hdist : |t₁ - t₂| ≤ H / 2)
    (habsorb : 4 * lam * h ≤ H) :
    momentFrenetBall k lam h t₁ ⊆ momentFrenetBall k 1 H t₂ := by
  rintro x ⟨c, hc, rfl⟩
  have hH_pos : 0 < H := hh.trans_le hH
  -- Rewrite `x` in the Frenet basis at `t₂` using Taylor expansion of `Γ_k` and `Γ_k^{(j+1)}`.
  let d : Fin k → ℝ := fun m ↦
    (t₁ - t₂) ^ (m.1 + 1) / ((m.1 + 1).factorial : ℝ) +
      ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.1 ≤ m.1),
        c j * ((t₁ - t₂) ^ (m.1 - j.1) / ((m.1 - j.1).factorial : ℝ))
  refine ⟨d, fun m ↦ ?_, ?_⟩
  · -- Bound `|d m| ≤ 1 * H ^ (m.1 + 1)`.
    rw [one_mul]
    have hterm1 : |(t₁ - t₂) ^ (m.1 + 1) / ((m.1 + 1).factorial : ℝ)| ≤ H ^ (m.1 + 1) / 2 := by
      have hfp : (0 : ℝ) < ((m.1 + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      rw [abs_div, abs_pow, abs_of_pos hfp]
      have h1 : |t₁ - t₂| ^ (m.1 + 1) ≤ (H / 2) ^ (m.1 + 1) :=
        pow_le_pow_left₀ (abs_nonneg _) hdist _
      have h2 : (H / 2) ^ (m.1 + 1) ≤ H ^ (m.1 + 1) / 2 := by
        rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        have h2pow : (2 : ℝ) ≤ (2 : ℝ) ^ (m.1 + 1) := by
          calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
            _ ≤ (2 : ℝ) ^ (m.1 + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        nlinarith [pow_nonneg hH_pos.le (m.1 + 1)]
      have hfac : (1 : ℝ) ≤ ((m.1 + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
      calc |t₁ - t₂| ^ (m.1 + 1) / ((m.1 + 1).factorial : ℝ)
          ≤ |t₁ - t₂| ^ (m.1 + 1) / 1 :=
            div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg _) _) zero_lt_one hfac
        _ = |t₁ - t₂| ^ (m.1 + 1) := div_one _
        _ ≤ (H / 2) ^ (m.1 + 1) := h1
        _ ≤ H ^ (m.1 + 1) / 2 := h2
    have hterm2 : |∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.1 ≤ m.1),
        c j * ((t₁ - t₂) ^ (m.1 - j.1) / ((m.1 - j.1).factorial : ℝ))| ≤ H ^ (m.1 + 1) / 2 := by
      have hsum_le : |∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.1 ≤ m.1),
          c j * ((t₁ - t₂) ^ (m.1 - j.1) / ((m.1 - j.1).factorial : ℝ))| ≤
          ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.1 ≤ m.1),
            (lam * h) * H ^ m.1 *
              (1 / ((2 : ℝ) ^ (m.1 - j.1) * ((m.1 - j.1).factorial : ℝ))) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
        have hjm : j.1 ≤ m.1 := (Finset.mem_filter.mp hj).2
        have hfp : (0 : ℝ) < ((m.1 - j.1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
        rw [abs_mul, abs_div, abs_pow, abs_of_pos hfp]
        have hcj : |c j| ≤ lam * h * H ^ j.1 := by
          calc |c j| ≤ lam * h ^ (j.1 + 1) := hc j
            _ = lam * h * h ^ j.1 := by rw [pow_succ']; ring
            _ ≤ lam * h * H ^ j.1 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh.le hH _) (by positivity)
        have hdiff : |t₁ - t₂| ^ (m.1 - j.1) ≤ H ^ (m.1 - j.1) / (2 : ℝ) ^ (m.1 - j.1) := by
          rw [← div_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) hdist _
        calc |c j| * (|t₁ - t₂| ^ (m.1 - j.1) / ((m.1 - j.1).factorial : ℝ))
            ≤ (lam * h * H ^ j.1) *
                ((H ^ (m.1 - j.1) / (2 : ℝ) ^ (m.1 - j.1)) / ((m.1 - j.1).factorial : ℝ)) :=
              mul_le_mul hcj (div_le_div_of_nonneg_right hdiff (by positivity))
                (by positivity) (by positivity)
          _ = (lam * h) * (H ^ j.1 * H ^ (m.1 - j.1)) *
                (1 / ((2 : ℝ) ^ (m.1 - j.1) * ((m.1 - j.1).factorial : ℝ))) := by ring
          _ = (lam * h) * H ^ m.1 *
                (1 / ((2 : ℝ) ^ (m.1 - j.1) * ((m.1 - j.1).factorial : ℝ))) := by
              rw [← pow_add, Nat.add_sub_of_le hjm]
      have hreindex : ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.1 ≤ m.1),
          (1 : ℝ) / ((2 : ℝ) ^ (m.1 - j.1) * ((m.1 - j.1).factorial : ℝ)) =
          ∑ l ∈ Finset.range (m.1 + 1),
            (1 : ℝ) / ((2 : ℝ) ^ l * (l.factorial : ℝ)) := by
        refine Finset.sum_bij (fun j _ ↦ m.1 - j.1)
          (fun j hj ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hj).2; omega))
          (fun j₁ hj₁ j₂ hj₂ hEq ↦ by
            have h1 := (Finset.mem_filter.mp hj₁).2
            have h2 := (Finset.mem_filter.mp hj₂).2
            exact Fin.ext (by omega))
          (fun l hl ↦ ⟨⟨m.1 - l, by have := Finset.mem_range.mp hl; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              dsimp only; have := Finset.mem_range.mp hl; omega⟩,
            by dsimp only; have := Finset.mem_range.mp hl; omega⟩)
          (fun _ _ ↦ rfl)
      calc |∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.1 ≤ m.1),
            c j * ((t₁ - t₂) ^ (m.1 - j.1) / ((m.1 - j.1).factorial : ℝ))|
          ≤ (lam * h) * H ^ m.1 *
              ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.1 ≤ m.1),
                (1 : ℝ) / ((2 : ℝ) ^ (m.1 - j.1) * ((m.1 - j.1).factorial : ℝ)) := by
            rwa [← Finset.mul_sum] at hsum_le
        _ = (lam * h) * H ^ m.1 *
              ∑ l ∈ Finset.range (m.1 + 1),
                (1 : ℝ) / ((2 : ℝ) ^ l * (l.factorial : ℝ)) := by rw [hreindex]
        _ ≤ (lam * h) * H ^ m.1 * 2 :=
            mul_le_mul_of_nonneg_left (inv_two_pow_mul_factorial_sum_le m.1) (by positivity)
        _ ≤ H ^ (m.1 + 1) / 2 := by
            rw [pow_succ']
            nlinarith [pow_nonneg hH_pos.le m.1]
    exact (abs_add_le _ _).trans (by linarith)
  · -- Verify the exact algebraic identity in `ℝ^k`.
    rw [bourgainDemeterMomentCurve_taylor k t₂ t₁, add_assoc]
    congr 1
    have hderiv_sum : ∑ j : Fin k,
        c j • iteratedDeriv (j.1 + 1) (EuclideanSpace.momentCurve k) t₁ =
        ∑ m : Fin k,
          (∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.1 ≤ m.1),
            c j * ((t₁ - t₂) ^ (m.1 - j.1) / ((m.1 - j.1).factorial : ℝ))) •
            iteratedDeriv (m.1 + 1) (EuclideanSpace.momentCurve k) t₂ := by
      have hexp : ∀ j : Fin k,
          c j • iteratedDeriv (j.1 + 1) (EuclideanSpace.momentCurve k) t₁ =
            ∑ m ∈ Finset.univ.filter (fun m : Fin k ↦ j.1 ≤ m.1),
              (c j * ((t₁ - t₂) ^ (m.1 - j.1) / ((m.1 - j.1).factorial : ℝ))) •
                iteratedDeriv (m.1 + 1) (EuclideanSpace.momentCurve k) t₂ := fun j ↦ by
        rw [iteratedDeriv_momentCurve_taylor k (j.1 + 1) t₂ t₁, Finset.smul_sum]
        refine Finset.sum_bij
          (fun l hl ↦ (⟨j.1 + l, by rw [Finset.mem_range] at hl; omega⟩ : Fin k))
          (fun l hl ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩)
          (fun l₁ _ l₂ _ hEq ↦ by
            have hval := congrArg Fin.val hEq
            dsimp at hval
            omega)
          (fun m hm ↦ ⟨m.1 - j.1,
            Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hm).2; omega),
            Fin.ext (by dsimp only; have := (Finset.mem_filter.mp hm).2; omega)⟩)
          (fun l hl ↦ ?_)
        have hsub : j.1 + l - j.1 = l := Nat.add_sub_cancel_left j.1 l
        have hadd : j.1 + 1 + l = j.1 + l + 1 := by omega
        dsimp only
        rw [hsub, hadd, smul_smul]
      simp_rw [hexp, Finset.sum_smul]
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩)
        (fun p hp ↦ by
          simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp ⊢
          exact hp)
        (fun p₁ _ p₂ _ hEq ↦ by
          cases p₁; cases p₂; simp only [Sigma.mk.inj_iff, heq_eq_eq] at hEq
          simp [hEq.1, hEq.2])
        (fun q hq ↦ ⟨⟨q.2, q.1⟩, by
          simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hq ⊢
          exact hq, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hderiv_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← add_smul]

end DilatedFrenetTube

/-! ### Section 2: Frequency-Space Affine Pullback on Schwartz Functions -/

section SchwartzAffineFreq

variable {k : ℕ}

/-- Coordinate translation `g ↦ (η ↦ g (η - b))` as a continuous linear map on Schwartz space. -/
noncomputable def schwartzTranslate (b : EuclideanSpace ℝ (Fin k)) :
    𝓢(EuclideanSpace ℝ (Fin k), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin k), ℂ) :=
  SchwartzMap.compCLMOfAntilipschitz ℂ
    ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k))).hasTemperateGrowth.sub
      (Function.HasTemperateGrowth.const b))
    (K := 1) (fun x y ↦ by simp [eDist_eq_eNorm_sub])

/-- Pointwise evaluation of the coordinate translation `schwartzTranslate b` on a Schwartz
function. -/
@[simp]
lemma schwartzTranslate_apply (b : EuclideanSpace ℝ (Fin k))
    (f : 𝓢(EuclideanSpace ℝ (Fin k), ℂ)) (η : EuclideanSpace ℝ (Fin k)) :
    schwartzTranslate b f η = f (η - b) := by
  simp [schwartzTranslate]

/-- Frequency-space affine pullback `f ↦ 𝓕⁻ (η ↦ 𝓕 f (L⁻¹ (η - b)))` on Schwartz space. -/
noncomputable def schwartzAffineFreq
    (L : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k))
    (b : EuclideanSpace ℝ (Fin k)) :
    𝓢(EuclideanSpace ℝ (Fin k), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin k), ℂ) :=
  ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin k)))).comp
    (SchwartzMap.fourierTransformCLM ℂ)).comp <|
    (schwartzTranslate b).comp <|
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ L.symm).comp
        (SchwartzMap.fourierTransformCLM ℂ)

/-- Pointwise Fourier transform of `schwartzAffineFreq L b f` as an affine pullback of `𝓕 f`. -/
@[simp]
lemma fourier_schwartzAffineFreq
    (L : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k))
    (b : EuclideanSpace ℝ (Fin k)) (f : 𝓢(EuclideanSpace ℝ (Fin k), ℂ))
    (η : EuclideanSpace ℝ (Fin k)) :
    𝓕 (schwartzAffineFreq L b f) η = 𝓕 f (L.symm (η - b)) := by
  have h1 : 𝓕 (schwartzAffineFreq L b f) =
      schwartzTranslate b (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ L.symm (𝓕 f)) := by
    change 𝓕 (𝓕⁻ (schwartzTranslate b
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ L.symm (𝓕 f)))) = _
    exact FourierTransform.fourier_fourierInv_eq _
  rw [h1, schwartzTranslate_apply]
  rfl

/-- The Fourier topological support of `schwartzAffineFreq L b f` is the affine image of
`tsupport (𝓕 f)` under `ξ ↦ b + L ξ`. -/
lemma tsupport_fourier_schwartzAffineFreq
    (L : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k))
    (b : EuclideanSpace ℝ (Fin k)) (f : 𝓢(EuclideanSpace ℝ (Fin k), ℂ)) :
    tsupport (𝓕 (schwartzAffineFreq L b f : EuclideanSpace ℝ (Fin k) → ℂ)) =
      (fun ξ ↦ b + L ξ) '' tsupport (𝓕 (f : EuclideanSpace ℝ (Fin k) → ℂ)) := by
  let h : EuclideanSpace ℝ (Fin k) ≃ₜ EuclideanSpace ℝ (Fin k) :=
    L.toHomeomorph.trans (Homeomorph.addLeft b)
  have hsymm : ∀ η, h.symm η = L.symm (η - b) := fun η ↦ by
    change L.symm (-b + η) = L.symm (η - b)
    rw [sub_eq_neg_add]
  have hfeq : (𝓕 (schwartzAffineFreq L b f : EuclideanSpace ℝ (Fin k) → ℂ)) =
      (𝓕 (f : EuclideanSpace ℝ (Fin k) → ℂ)) ∘ h.symm := by
    ext η
    rw [← SchwartzMap.fourier_coe, fourier_schwartzAffineFreq, Function.comp_apply,
      SchwartzMap.fourier_coe, hsymm]
  rw [hfeq, tsupport_comp_eq_preimage _ h.symm, ← h.image_eq_preimage_symm]
  rfl

private lemma det_ne_zero_of_cle
    (L : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) :
    LinearMap.det L.toLinearMap ≠ 0 := by
  let b := (EuclideanSpace.basisFun (Fin k) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b]
  have hcomp : L.toLinearMap.comp L.symm.toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact L.apply_symm_apply x
  have hmul : LinearMap.toMatrix b b L.toLinearMap *
      LinearMap.toMatrix b b L.symm.toLinearMap = 1 := by
    rw [← LinearMap.toMatrix_comp, hcomp, LinearMap.toMatrix_id]
  intro h0
  have h1 : (1 : ℝ) = 0 := by
    calc (1 : ℝ) = Matrix.det (1 : Matrix (Fin k) (Fin k) ℝ) := Matrix.det_one.symm
      _ = Matrix.det (LinearMap.toMatrix b b L.toLinearMap *
            LinearMap.toMatrix b b L.symm.toLinearMap) := by rw [hmul]
      _ = Matrix.det (LinearMap.toMatrix b b L.toLinearMap) *
            Matrix.det (LinearMap.toMatrix b b L.symm.toLinearMap) := Matrix.det_mul _ _
      _ = 0 := by rw [h0, zero_mul]
  exact one_ne_zero h1

/-- Pushforward of Lebesgue measure under a continuous linear equivalence `L` on `ℝ^k`. -/
lemma measure_map_continuousLinearEquiv
    (L : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) :
    Measure.map L (volume : Measure (EuclideanSpace ℝ (Fin k))) =
      ENNReal.ofReal |LinearMap.det L.toLinearMap|⁻¹ • volume := by
  have hdet : LinearMap.det L.toLinearMap ≠ 0 := det_ne_zero_of_cle L
  ext s hs
  rw [Measure.map_apply L.continuous.measurable hs, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  change volume ((L.toLinearMap : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)) ⁻¹' s) = _
  rw [Measure.addHaar_preimage_linearMap volume hdet s, abs_inv]

/-- Determinant of the adjoint equals the determinant of `L` on `EuclideanSpace ℝ (Fin k)`. -/
lemma det_adjoint_eq_det
    (L : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) :
    LinearMap.det L.toContinuousLinearMap.adjoint.toLinearMap =
      LinearMap.det L.toLinearMap := by
  let b := EuclideanSpace.basisFun (Fin k) ℝ
  rw [← LinearMap.det_toMatrix b.toBasis, ← LinearMap.det_toMatrix b.toBasis]
  have hT : LinearMap.toMatrix b.toBasis b.toBasis L.toContinuousLinearMap.adjoint.toLinearMap =
      (LinearMap.toMatrix b.toBasis b.toBasis L.toLinearMap)ᵀ := by
    ext i j
    rw [Matrix.transpose_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
    have hrep : ∀ (v : EuclideanSpace ℝ (Fin k)) (m : Fin k),
        b.toBasis.repr v m = inner ℝ (b m) v := fun v m ↦ by
      simpa [b, OrthonormalBasis.coe_toBasis_repr_apply] using b.repr_apply_apply v m
    rw [hrep, hrep]
    change inner ℝ (b i) (L.toContinuousLinearMap.adjoint (b j)) = inner ℝ (b j) (L (b i))
    rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
    rfl
  rw [hT, Matrix.det_transpose]

/-- Adjoint of a continuous linear equivalence on `EuclideanSpace ℝ (Fin k)` as a continuous
linear equivalence. -/
noncomputable def continuousLinearEquivAdjoint
    (L : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k) :=
  (LinearEquiv.ofLinearMap
    L.toContinuousLinearMap.adjoint.toLinearMap
    L.symm.toContinuousLinearMap.adjoint.toLinearMap
    (by
      apply LinearMap.ext
      intro x
      apply ext_inner_right ℝ
      intro y
      simp only [LinearMap.comp_apply, LinearMap.id_apply, ContinuousLinearMap.coe_coe]
      rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
      exact congrArg (inner ℝ x) (L.symm_apply_apply y))
    (by
      apply LinearMap.ext
      intro x
      apply ext_inner_right ℝ
      intro y
      simp only [LinearMap.comp_apply, LinearMap.id_apply, ContinuousLinearMap.coe_coe]
      rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
      exact congrArg (inner ℝ x) (L.apply_symm_apply y))).toContinuousLinearEquiv

/-- Pointwise action of `continuousLinearEquivAdjoint L` as the Hilbert-space adjoint of `L`. -/
@[simp]
lemma continuousLinearEquivAdjoint_apply
    (L : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin k)) :
    continuousLinearEquivAdjoint L x = L.toContinuousLinearMap.adjoint x := rfl

/-- Change-of-variables formula for the Bochner integral under a continuous linear equivalence on
`EuclideanSpace ℝ (Fin k)`. -/
lemma integral_comp_continuousLinearEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k))
    (g : EuclideanSpace ℝ (Fin k) → E) :
    ∫ x, g (L x) = |LinearMap.det L.toLinearMap|⁻¹ • ∫ y, g y := by
  have hmeas : AEMeasurable L (volume : Measure (EuclideanSpace ℝ (Fin k))) :=
    L.continuous.measurable.aemeasurable
  have hmap := measure_map_continuousLinearEquiv L
  by_cases hg : AEStronglyMeasurable g (Measure.map L volume)
  · have h1 := integral_map hmeas hg
    rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (by positivity)] at h1
    exact h1.symm
  · have h1 : ¬ AEStronglyMeasurable (g ∘ L) volume := by
      intro hcomp
      apply hg
      have hLsymm : Measurable L.symm := L.symm.continuous.measurable
      have hqmp : QuasiMeasurePreserving L.symm (Measure.map L volume) volume := by
        rw [hmap]
        refine ⟨hLsymm.aemeasurable, ?_⟩
        have hmap_smul : Measure.map L.symm
            (ENNReal.ofReal |LinearMap.det L.toLinearMap|⁻¹ •
              (volume : Measure (EuclideanSpace ℝ (Fin k)))) =
            ENNReal.ofReal |LinearMap.det L.toLinearMap|⁻¹ •
              Measure.map L.symm (volume : Measure (EuclideanSpace ℝ (Fin k))) := by
          ext s hs
          simp [Measure.map_apply hLsymm hs]
        have hmap_symm := measure_map_continuousLinearEquiv L.symm
        rw [hmap_smul, hmap_symm, smul_smul]
        exact Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _
      have := hcomp.comp_quasiMeasurePreserving hqmp
      simpa [Function.comp_def] using this
    have h2 : ¬ AEStronglyMeasurable g volume := by
      intro hgv
      apply hg
      rw [hmap]
      exact hgv.smul_measure _
    change ∫ x, (g ∘ L) x = _
    rw [integral_undef (mt Integrable.aestronglyMeasurable h1),
      integral_undef (mt Integrable.aestronglyMeasurable h2), smul_zero]

/-- Explicit physical-space formula for `schwartzAffineFreq L b f`:
`(schwartzAffineFreq L b f) x = e^{2π i ⟨x, b⟩} * |det L| * f (L^* x)`. -/
theorem schwartzAffineFreq_apply
    (L : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k))
    (b : EuclideanSpace ℝ (Fin k)) (f : 𝓢(EuclideanSpace ℝ (Fin k), ℂ))
    (x : EuclideanSpace ℝ (Fin k)) :
    schwartzAffineFreq L b f x =
      Complex.exp (2 * Real.pi * Complex.I * (inner ℝ x b : ℂ)) *
        ((|LinearMap.det L.toLinearMap| : ℝ) : ℂ) *
        f (L.toContinuousLinearMap.adjoint x) := by
  have hdet_pos : 0 < |LinearMap.det L.toLinearMap| := abs_pos.mpr (det_ne_zero_of_cle L)
  have h1 : schwartzAffineFreq L b f x =
      𝓕⁻ (fun η ↦ 𝓕 (f : EuclideanSpace ℝ (Fin k) → ℂ) (L.symm (η - b))) x := by
    have h := congrArg (fun g : 𝓢(EuclideanSpace ℝ (Fin k), ℂ) ↦ g x)
      (SchwartzMap.instFourierPair.fourierInv_fourier_eq (schwartzAffineFreq L b f))
    rw [← h, SchwartzMap.fourierInv_coe]
    refine congrFun (congrArg 𝓕⁻ (funext fun η ↦ ?_)) x
    rw [← SchwartzMap.fourier_coe, fourier_schwartzAffineFreq, SchwartzMap.fourier_coe]
  rw [h1, Real.fourierInv_eq']
  have htrans : ∫ η, Complex.exp (((2 * Real.pi * inner ℝ η x : ℝ) : ℂ) * Complex.I) •
      𝓕 (f : EuclideanSpace ℝ (Fin k) → ℂ) (L.symm (η - b)) =
      ∫ w, Complex.exp (((2 * Real.pi * inner ℝ (w + b) x : ℝ) : ℂ) * Complex.I) •
        𝓕 (f : EuclideanSpace ℝ (Fin k) → ℂ) (L.symm w) := by
    rw [← integral_add_right_eq_self _ b]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
    dsimp only
    rw [add_sub_cancel_right]
  rw [htrans]
  have hcomp := integral_comp_continuousLinearEquiv L
    (fun w ↦ Complex.exp (((2 * Real.pi * inner ℝ (w + b) x : ℝ) : ℂ) * Complex.I) •
      𝓕 (f : EuclideanSpace ℝ (Fin k) → ℂ) (L.symm w))
  simp only [L.symm_apply_apply] at hcomp
  have hmul : ∫ w, Complex.exp (((2 * Real.pi * inner ℝ (w + b) x : ℝ) : ℂ) * Complex.I) •
      𝓕 (f : EuclideanSpace ℝ (Fin k) → ℂ) (L.symm w) =
      |LinearMap.det L.toLinearMap| •
        ∫ ξ, Complex.exp (((2 * Real.pi * inner ℝ (L ξ + b) x : ℝ) : ℂ) * Complex.I) •
          𝓕 (f : EuclideanSpace ℝ (Fin k) → ℂ) ξ := by
    rw [hcomp, smul_smul, mul_inv_cancel₀ hdet_pos.ne', one_smul]
  rw [hmul, Complex.real_smul]
  have hinner : ∀ ξ,
      Complex.exp (((2 * Real.pi * inner ℝ (L ξ + b) x : ℝ) : ℂ) * Complex.I) •
        𝓕 (f : EuclideanSpace ℝ (Fin k) → ℂ) ξ =
      Complex.exp (2 * Real.pi * Complex.I * (inner ℝ x b : ℂ)) *
        (Complex.exp (((2 * Real.pi *
          inner ℝ ξ (L.toContinuousLinearMap.adjoint x) : ℝ) : ℂ) * Complex.I) •
          𝓕 (f : EuclideanSpace ℝ (Fin k) → ℂ) ξ) := fun ξ ↦ by
    have hadj : inner ℝ (L ξ) x = inner ℝ ξ (L.toContinuousLinearMap.adjoint x) :=
      (ContinuousLinearMap.adjoint_inner_right L.toContinuousLinearMap ξ x).symm
    have hsym : inner ℝ b x = inner ℝ x b := real_inner_comm x b
    simp only [smul_eq_mul, inner_add_left, hadj, hsym]
    rw [show ((2 * Real.pi * (inner ℝ ξ (L.toContinuousLinearMap.adjoint x) +
        inner ℝ x b) : ℝ) : ℂ) * Complex.I =
        2 * Real.pi * Complex.I * (inner ℝ x b : ℂ) +
        ((2 * Real.pi * inner ℝ ξ (L.toContinuousLinearMap.adjoint x) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_add]
    ring
  simp_rw [hinner, integral_const_mul]
  have hinv : ∫ ξ, Complex.exp (((2 * Real.pi *
      inner ℝ ξ (L.toContinuousLinearMap.adjoint x) : ℝ) : ℂ) * Complex.I) •
      𝓕 (f : EuclideanSpace ℝ (Fin k) → ℂ) ξ =
      f (L.toContinuousLinearMap.adjoint x) := by
    rw [← Real.fourierInv_eq', ← SchwartzMap.fourier_coe, ← SchwartzMap.fourierInv_coe]
    exact congrArg (fun g : 𝓢(EuclideanSpace ℝ (Fin k), ℂ) ↦ g _)
      (SchwartzMap.instFourierPair.fourierInv_fourier_eq f)
  rw [hinv]
  ring

/-- Pointwise norm of `schwartzAffineFreq L b f` in terms of `|det L|` and the adjoint pullback
of `f`. -/
lemma norm_schwartzAffineFreq_apply
    (L : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k))
    (b : EuclideanSpace ℝ (Fin k)) (f : 𝓢(EuclideanSpace ℝ (Fin k), ℂ))
    (x : EuclideanSpace ℝ (Fin k)) :
    ‖schwartzAffineFreq L b f x‖ =
      |LinearMap.det L.toLinearMap| * ‖f (L.toContinuousLinearMap.adjoint x)‖ := by
  rw [schwartzAffineFreq_apply, norm_mul, norm_mul]
  have hexp : ‖Complex.exp (2 * Real.pi * Complex.I * (inner ℝ x b : ℂ))‖ = 1 := by
    rw [show 2 * Real.pi * Complex.I * (inner ℝ x b : ℂ) =
      ((2 * Real.pi * inner ℝ x b : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [hexp, one_mul, Complex.norm_real, Real.norm_of_nonneg (abs_nonneg _)]

/-- Exact `eLpNorm` scaling under `schwartzAffineFreq L b`. -/
theorem eLpNorm_schwartzAffineFreq
    (L : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k))
    (b : EuclideanSpace ℝ (Fin k)) (f : 𝓢(EuclideanSpace ℝ (Fin k), ℂ))
    {p : ℝ} (hp : 0 < p) :
    eLpNorm (schwartzAffineFreq L b f) (ENNReal.ofReal p) volume =
      ENNReal.ofReal (|LinearMap.det L.toLinearMap| ^ (1 - 1 / p)) *
        eLpNorm f (ENNReal.ofReal p) volume := by
  let A := continuousLinearEquivAdjoint L
  have hAeq : A.toLinearMap = L.toContinuousLinearMap.adjoint.toLinearMap := by
    ext x
    rfl
  have hdetA : |LinearMap.det A.toLinearMap| = |LinearMap.det L.toLinearMap| := by
    rw [hAeq, det_adjoint_eq_det]
  have hdet_pos : 0 < |LinearMap.det L.toLinearMap| := abs_pos.mpr (det_ne_zero_of_cle L)
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hptop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop
      (schwartzAffineFreq L b f).continuous.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop f.continuous.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le]
  have hnorm_eq : ∀ x, ‖schwartzAffineFreq L b f x‖ₑ ^ p =
      ENNReal.ofReal (|LinearMap.det L.toLinearMap| ^ p) * ‖f (A x)‖ₑ ^ p := fun x ↦ by
    rw [← ofReal_norm, ← ofReal_norm, norm_schwartzAffineFreq_apply,
      continuousLinearEquivAdjoint_apply, ENNReal.ofReal_mul (abs_nonneg _),
      ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
  simp_rw [hnorm_eq]
  have hmeasA : Measurable (fun x : EuclideanSpace ℝ (Fin k) ↦ ‖f (A x)‖ₑ ^ p) :=
    (f.continuous.measurable.eNorm.pow_const p).comp A.continuous.measurable
  rw [lintegral_const_mul _ hmeasA]
  have hmapA : Measure.map A (volume : Measure (EuclideanSpace ℝ (Fin k))) =
      ENNReal.ofReal |LinearMap.det L.toLinearMap|⁻¹ • volume := by
    rw [measure_map_continuousLinearEquiv A, hdetA]
  have hlint : ∫⁻ x, ‖f (A x)‖ₑ ^ p =
      ENNReal.ofReal |LinearMap.det L.toLinearMap|⁻¹ * ∫⁻ y, ‖f y‖ₑ ^ p := by
    have h := lintegral_map (μ := (volume : Measure (EuclideanSpace ℝ (Fin k))))
      (f.continuous.measurable.eNorm.pow_const p) A.continuous.measurable
    rw [hmapA, lintegral_smul_measure, smul_eq_mul] at h
    exact h.symm
  rw [hlint, ← mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  congr 1
  rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_neg_one, ← Real.rpow_add hdet_pos,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← Real.rpow_mul hdet_pos.le]
  congr 2
  field_simp [hp.ne']
  ring

/-- Exact bilinear `lintegral` scaling under `schwartzAffineFreq L b`. -/
theorem lintegral_mul_schwartzAffineFreq
    (L : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k))
    (b : EuclideanSpace ℝ (Fin k)) (f₁ f₂ : 𝓢(EuclideanSpace ℝ (Fin k), ℂ))
    {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) :
    ∫⁻ x, ‖schwartzAffineFreq L b f₁ x‖ₑ ^ c * ‖schwartzAffineFreq L b f₂ x‖ₑ ^ d =
      ENNReal.ofReal (|LinearMap.det L.toLinearMap| ^ (c + d - 1)) *
        ∫⁻ y, ‖f₁ y‖ₑ ^ c * ‖f₂ y‖ₑ ^ d := by
  let A := continuousLinearEquivAdjoint L
  have hAeq : A.toLinearMap = L.toContinuousLinearMap.adjoint.toLinearMap := by
    ext x
    rfl
  have hdetA : |LinearMap.det A.toLinearMap| = |LinearMap.det L.toLinearMap| := by
    rw [hAeq, det_adjoint_eq_det]
  have hdet_pos : 0 < |LinearMap.det L.toLinearMap| := abs_pos.mpr (det_ne_zero_of_cle L)
  have hpt : ∀ x, ‖schwartzAffineFreq L b f₁ x‖ₑ ^ c * ‖schwartzAffineFreq L b f₂ x‖ₑ ^ d =
      ENNReal.ofReal (|LinearMap.det L.toLinearMap| ^ (c + d)) *
        (‖f₁ (A x)‖ₑ ^ c * ‖f₂ (A x)‖ₑ ^ d) := fun x ↦ by
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
      norm_schwartzAffineFreq_apply, norm_schwartzAffineFreq_apply,
      ← continuousLinearEquivAdjoint_apply, ENNReal.ofReal_mul (abs_nonneg _),
      ENNReal.ofReal_mul (abs_nonneg _), ENNReal.mul_rpow_of_nonneg _ _ hc,
      ENNReal.mul_rpow_of_nonneg _ _ hd, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hc,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hd]
    rw [show ENNReal.ofReal (|LinearMap.det L.toLinearMap| ^ c) * ENNReal.ofReal ‖f₁ (A x)‖ ^ c *
        (ENNReal.ofReal (|LinearMap.det L.toLinearMap| ^ d) * ENNReal.ofReal ‖f₂ (A x)‖ ^ d) =
        (ENNReal.ofReal (|LinearMap.det L.toLinearMap| ^ c) *
          ENNReal.ofReal (|LinearMap.det L.toLinearMap| ^ d)) *
          (ENNReal.ofReal ‖f₁ (A x)‖ ^ c * ENNReal.ofReal ‖f₂ (A x)‖ ^ d) by ring,
      ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hdet_pos]
  simp_rw [hpt]
  have hm : Measurable (fun y : EuclideanSpace ℝ (Fin k) ↦ ‖f₁ y‖ₑ ^ c * ‖f₂ y‖ₑ ^ d) :=
    (f₁.continuous.measurable.eNorm.pow_const c).mul (f₂.continuous.measurable.eNorm.pow_const d)
  have hmA : Measurable (fun x : EuclideanSpace ℝ (Fin k) ↦ ‖f₁ (A x)‖ₑ ^ c * ‖f₂ (A x)‖ₑ ^ d) :=
    hm.comp A.continuous.measurable
  rw [lintegral_const_mul _ hmA]
  have hmapA : Measure.map A (volume : Measure (EuclideanSpace ℝ (Fin k))) =
      ENNReal.ofReal |LinearMap.det L.toLinearMap|⁻¹ • volume := by
    rw [measure_map_continuousLinearEquiv A, hdetA]
  have hlint : ∫⁻ x, ‖f₁ (A x)‖ₑ ^ c * ‖f₂ (A x)‖ₑ ^ d =
      ENNReal.ofReal |LinearMap.det L.toLinearMap|⁻¹ * ∫⁻ y, ‖f₁ y‖ₑ ^ c * ‖f₂ y‖ₑ ^ d := by
    have h := lintegral_map (μ := (volume : Measure (EuclideanSpace ℝ (Fin k))))
      hm A.continuous.measurable
    rw [hmapA, lintegral_smul_measure, smul_eq_mul] at h
    exact h.symm
  rw [hlint, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_neg_one,
    ← Real.rpow_add hdet_pos, sub_eq_add_neg]

end SchwartzAffineFreq

/-! ### Section 3: Exact Affine Symmetry of the Moment Curve -/

section MomentAffineSymmetry

/-- Lower-triangular linear part `L_{a, σ}` of the exact affine symmetry of `Γ_k`, mapping
`Γ_k(t)` to `Γ_k(a + σ t) - Γ_k(a)`. -/
noncomputable def momentAffineLin (k : ℕ) (a σ : ℝ) :
    EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) where
  toFun v := WithLp.toLp 2 fun i : Fin k ↦
    ∑ j : Fin k, ((i.1 + 1).choose (j.1 + 1) : ℝ) * a ^ (i.1 - j.1) * σ ^ (j.1 + 1) * v j
  map_add' u v := by
    ext i
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' r v := by
    ext i
    simp only [RingHom.id_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Coordinate formula for the lower-triangular linear map `momentAffineLin k a σ`. -/
@[simp]
lemma momentAffineLin_apply (k : ℕ) (a σ : ℝ) (v : EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    momentAffineLin k a σ v i =
      ∑ j : Fin k, ((i.1 + 1).choose (j.1 + 1) : ℝ) * a ^ (i.1 - j.1) * σ ^ (j.1 + 1) * v j :=
  rfl

/-- Exact affine invariance of `EuclideanSpace.momentCurve k`:
`Γ_k(a + σ t) = Γ_k(a) + L_{a, σ}(Γ_k(t))`. -/
theorem momentAffineLin_momentCurve (k : ℕ) (a σ t : ℝ) :
    EuclideanSpace.momentCurve k (a + σ * t) =
      EuclideanSpace.momentCurve k a + momentAffineLin k a σ (EuclideanSpace.momentCurve k t) := by
  ext i
  simp only [WithLp.ofLp_add, Pi.add_apply, EuclideanSpace.momentCurve_apply, momentAffineLin_apply]
  rw [add_comm a (σ * t), add_pow,
    show Finset.range (i.1 + 2) = insert 0 ((Finset.range (i.1 + 1)).image Nat.succ) by
      ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image]
      rcases m with _ | m'
      · simp
      · simp only [Nat.succ_eq_add_one, Nat.add_eq_zero_iff, one_ne_zero, and_false, false_or,
          Nat.add_right_cancel_iff, exists_eq_right]; omega,
    Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ.inj h)]
  simp only [pow_zero, one_mul, tsub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
  congr 1
  have hfilter : ∑ j : Fin k,
      ((i.1 + 1).choose (j.1 + 1) : ℝ) * a ^ (i.1 - j.1) * σ ^ (j.1 + 1) * t ^ (j.1 + 1) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.1 < i.1 + 1),
        ((i.1 + 1).choose (j.1 + 1) : ℝ) * a ^ (i.1 - j.1) * σ ^ (j.1 + 1) * t ^ (j.1 + 1) := by
    refine (Finset.sum_filter_of_ne fun j _ hne ↦ ?_).symm
    by_contra hlt
    rw [Nat.choose_eq_zero_of_lt (by omega)] at hne
    exact hne (by simp)
  rw [hfilter]
  refine Finset.sum_bij (fun m hm ↦ (⟨m, by have := Finset.mem_range.mp hm; omega⟩ : Fin k))
    (fun m hm ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩)
    (fun _ _ _ _ h ↦ congrArg Fin.val h)
    (fun j hj ↦ ⟨j.1, Finset.mem_range.mpr (Finset.mem_filter.mp hj).2, rfl⟩) fun m hm ↦ ?_
  have hm' : m ≤ i.1 := by have := Finset.mem_range.mp hm; omega
  rw [Nat.succ_eq_add_one, show i.1 + 1 - (m + 1) = i.1 - m by omega, mul_pow]
  ring

/-- Action of `momentAffineLin k a σ` on derivatives of the moment curve:
`L_{a, σ}(Γ_k^{(m)}(t)) = σ^m • Γ_k^{(m)}(a + σ t)` for `m ≥ 1`. -/
theorem momentAffineLin_iteratedDeriv (k : ℕ) (a σ t : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    momentAffineLin k a σ (iteratedDeriv m (EuclideanSpace.momentCurve k) t) =
      σ ^ m • iteratedDeriv m (EuclideanSpace.momentCurve k) (a + σ * t) := by
  have hfun : (fun s ↦ EuclideanSpace.momentCurve k (a + σ * s)) =
      fun s ↦ EuclideanSpace.momentCurve k a +
        (momentAffineLin k a σ).toContinuousLinearMap (EuclideanSpace.momentCurve k s) :=
    funext fun s ↦ momentAffineLin_momentCurve k a σ s
  have hsmooth : ContDiff ℝ ∞ (EuclideanSpace.momentCurve k) := by
    refine (WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).symm.toContinuousLinearMap.contDiff.comp ?_
    exact contDiff_pi.mpr fun i ↦ contDiff_id.pow (i.1 + 1)
  have hsmooth_shift : ContDiff ℝ m (fun u ↦ EuclideanSpace.momentCurve k (u + a)) :=
    (hsmooth.of_le (by simp)).comp (contDiff_id.add contDiff_const)
  have hLHS : iteratedDeriv m (fun s ↦ EuclideanSpace.momentCurve k (a + σ * s)) t =
      σ ^ m • iteratedDeriv m (EuclideanSpace.momentCurve k) (a + σ * t) := by
    have hcomp : (fun s ↦ EuclideanSpace.momentCurve k (a + σ * s)) =
        fun s ↦ (fun u ↦ EuclideanSpace.momentCurve k (u + a)) (σ * s) :=
      funext fun s ↦ by rw [add_comm]
    rw [hcomp, congrFun (iteratedDeriv_comp_const_smul hsmooth_shift σ) t,
      congrFun (iteratedDeriv_comp_add_const (n := m) (f := EuclideanSpace.momentCurve k) (s := a))
        (σ * t), add_comm]
  have hRHS : iteratedDeriv m
      (fun s ↦ EuclideanSpace.momentCurve k a +
        (momentAffineLin k a σ).toContinuousLinearMap (EuclideanSpace.momentCurve k s)) t =
      momentAffineLin k a σ (iteratedDeriv m (EuclideanSpace.momentCurve k) t) := by
    rw [iteratedDeriv_const_add (by omega : 0 < m)]
    have hclm : ∀ (n : ℕ),
        iteratedDeriv n (fun s ↦ (momentAffineLin k a σ).toContinuousLinearMap
          (EuclideanSpace.momentCurve k s)) =
        fun s ↦ (momentAffineLin k a σ).toContinuousLinearMap
          (iteratedDeriv n (EuclideanSpace.momentCurve k) s) := by
      intro n
      induction n with
      | zero => ext s; simp
      | succ n ih =>
        rw [iteratedDeriv_succ, iteratedDeriv_succ, ih]
        ext s
        have hdiff : DifferentiableAt ℝ (iteratedDeriv n (EuclideanSpace.momentCurve k)) s :=
          (hsmooth.differentiable_iteratedDeriv n
            (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n))).differentiableAt
        exact congrFun (congrArg WithLp.ofLp
          ((momentAffineLin k a σ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
            hdiff.hasDerivAt).deriv) _
    exact congrFun (hclm m) t
  rw [← hLHS, hfun, hRHS]

/-- Composition law `L_{a₁, σ₁} ∘ L_{a₂, σ₂} = L_{a₁ + σ₁ a₂, σ₁ σ₂}`. -/
lemma momentAffineLin_comp (k : ℕ) (a₁ σ₁ a₂ σ₂ : ℝ) :
    (momentAffineLin k a₁ σ₁).comp (momentAffineLin k a₂ σ₂) =
      momentAffineLin k (a₁ + σ₁ * a₂) (σ₁ * σ₂) := by
  ext v i
  simp only [LinearMap.comp_apply, momentAffineLin_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hpull : ∑ j : Fin k,
      ((i.1 + 1).choose (j.1 + 1) : ℝ) * a₁ ^ (i.1 - j.1) * σ₁ ^ (j.1 + 1) *
        (((j.1 + 1).choose (l.1 + 1) : ℝ) * a₂ ^ (j.1 - l.1) * σ₂ ^ (l.1 + 1) * v l) =
      (∑ j : Fin k,
        ((i.1 + 1).choose (j.1 + 1) : ℝ) * a₁ ^ (i.1 - j.1) * σ₁ ^ (j.1 + 1) *
          (((j.1 + 1).choose (l.1 + 1) : ℝ) * a₂ ^ (j.1 - l.1) * σ₂ ^ (l.1 + 1))) * v l := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hpull]
  congr 1
  by_cases hli : l.1 ≤ i.1
  · have hfilter : ∑ j : Fin k,
        ((i.1 + 1).choose (j.1 + 1) : ℝ) * a₁ ^ (i.1 - j.1) * σ₁ ^ (j.1 + 1) *
          (((j.1 + 1).choose (l.1 + 1) : ℝ) * a₂ ^ (j.1 - l.1) * σ₂ ^ (l.1 + 1)) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ l.1 ≤ j.1 ∧ j.1 ≤ i.1),
          ((i.1 + 1).choose (j.1 + 1) : ℝ) * a₁ ^ (i.1 - j.1) * σ₁ ^ (j.1 + 1) *
            (((j.1 + 1).choose (l.1 + 1) : ℝ) * a₂ ^ (j.1 - l.1) * σ₂ ^ (l.1 + 1)) := by
      refine (Finset.sum_filter_of_ne fun j _ hne ↦ ?_).symm
      by_contra hnot
      rw [not_and_or, not_le, not_le] at hnot
      rcases hnot with hlt | hgt
      · rw [Nat.choose_eq_zero_of_lt (show j.1 + 1 < l.1 + 1 by omega)] at hne; exact hne (by simp)
      · rw [Nat.choose_eq_zero_of_lt (show i.1 + 1 < j.1 + 1 by omega)] at hne; exact hne (by simp)
    rw [hfilter, add_comm a₁ (σ₁ * a₂), add_pow, mul_pow]
    rw [show ((i.1 + 1).choose (l.1 + 1) : ℝ) *
        (∑ m ∈ Finset.range (i.1 - l.1 + 1),
          (σ₁ * a₂) ^ m * a₁ ^ (i.1 - l.1 - m) * ((i.1 - l.1).choose m : ℝ)) *
        (σ₁ ^ (l.1 + 1) * σ₂ ^ (l.1 + 1)) =
        ∑ m ∈ Finset.range (i.1 - l.1 + 1),
          ((i.1 + 1).choose (l.1 + 1) : ℝ) * ((i.1 - l.1).choose m : ℝ) *
            a₁ ^ (i.1 - l.1 - m) * (σ₁ * a₂) ^ m * (σ₁ ^ (l.1 + 1) * σ₂ ^ (l.1 + 1)) by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ by ring]
    refine Finset.sum_bij (fun j _ ↦ j.1 - l.1)
      (fun j hj ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hj).2; omega))
      (fun j₁ hj₁ j₂ hj₂ hEq ↦ by
        have h1 := (Finset.mem_filter.mp hj₁).2
        have h2 := (Finset.mem_filter.mp hj₂).2
        exact Fin.ext (by omega))
      (fun m hm ↦ by
        have hm' : m < i.1 - l.1 + 1 := Finset.mem_range.mp hm
        refine ⟨⟨l.1 + m, by have := i.2; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
          by dsimp only; omega⟩)
      (fun j hj ↦ ?_)
    have hlj : l.1 ≤ j.1 := (Finset.mem_filter.mp hj).2.1
    have hji : j.1 ≤ i.1 := (Finset.mem_filter.mp hj).2.2
    have hchoose : (i.1 + 1).choose (j.1 + 1) * (j.1 + 1).choose (l.1 + 1) =
        (i.1 + 1).choose (l.1 + 1) * (i.1 - l.1).choose (j.1 - l.1) := by
      have h1 := Nat.choose_mul (n := i.1 + 1) (k := j.1 + 1) (s := l.1 + 1) (by omega)
      rw [show i.1 + 1 - (l.1 + 1) = i.1 - l.1 by omega,
        show j.1 + 1 - (l.1 + 1) = j.1 - l.1 by omega] at h1
      exact h1
    have hcast : ((i.1 + 1).choose (j.1 + 1) : ℝ) * ((j.1 + 1).choose (l.1 + 1) : ℝ) =
        ((i.1 + 1).choose (l.1 + 1) : ℝ) * ((i.1 - l.1).choose (j.1 - l.1) : ℝ) := by
      exact_mod_cast hchoose
    rw [show i.1 - l.1 - (j.1 - l.1) = i.1 - j.1 by omega, mul_pow,
      show σ₁ ^ (j.1 + 1) = σ₁ ^ (j.1 - l.1) * σ₁ ^ (l.1 + 1) by
        rw [← pow_add]; congr 1; omega]
    calc ((i.1 + 1).choose (j.1 + 1) : ℝ) * a₁ ^ (i.1 - j.1) *
          (σ₁ ^ (j.1 - l.1) * σ₁ ^ (l.1 + 1)) *
          (((j.1 + 1).choose (l.1 + 1) : ℝ) * a₂ ^ (j.1 - l.1) * σ₂ ^ (l.1 + 1))
        = (((i.1 + 1).choose (j.1 + 1) : ℝ) * ((j.1 + 1).choose (l.1 + 1) : ℝ)) *
          a₁ ^ (i.1 - j.1) * (σ₁ ^ (j.1 - l.1) * a₂ ^ (j.1 - l.1)) *
          (σ₁ ^ (l.1 + 1) * σ₂ ^ (l.1 + 1)) := by ring
      _ = ((i.1 + 1).choose (l.1 + 1) : ℝ) * ((i.1 - l.1).choose (j.1 - l.1) : ℝ) *
          a₁ ^ (i.1 - j.1) * (σ₁ ^ (j.1 - l.1) * a₂ ^ (j.1 - l.1)) *
          (σ₁ ^ (l.1 + 1) * σ₂ ^ (l.1 + 1)) := by rw [hcast]
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul, zero_mul]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hlj : l.1 ≤ j.1
    · rw [Nat.choose_eq_zero_of_lt (show i.1 + 1 < j.1 + 1 by omega)]; simp
    · rw [Nat.choose_eq_zero_of_lt (show j.1 + 1 < l.1 + 1 by omega)]; simp

/-- At shift `a = 0` and scale `σ = 1`, `momentAffineLin k 0 1` is the identity linear map. -/
lemma momentAffineLin_zero_one (k : ℕ) :
    momentAffineLin k 0 1 = LinearMap.id := by
  ext v i
  simp only [momentAffineLin_apply, one_pow, mul_one, LinearMap.id_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    by_cases hij : j.1 < i.1
    · rw [zero_pow (by omega : i.1 - j.1 ≠ 0)]; simp
    · rw [Nat.choose_eq_zero_of_lt (by omega : i.1 + 1 < j.1 + 1)]; simp
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Continuous linear equivalence `L_{a, σ}` on `ℝ^k` for `σ ≠ 0`. -/
noncomputable def momentAffineEquiv (k : ℕ) (a : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k) :=
  (LinearEquiv.ofLinearMap
    (momentAffineLin k a σ)
    (momentAffineLin k (-a / σ) σ⁻¹)
    (by
      ext v i
      have h := congrArg (fun f : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) ↦ f v i)
        (momentAffineLin_comp k a σ (-a / σ) σ⁻¹)
      have h0 : a + σ * (-a / σ) = 0 := by field_simp [hσ]; ring
      have h1 : σ * σ⁻¹ = 1 := mul_inv_cancel₀ hσ
      rw [h0, h1, momentAffineLin_zero_one] at h
      exact h)
    (by
      ext v i
      have h := congrArg (fun f : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) ↦ f v i)
        (momentAffineLin_comp k (-a / σ) σ⁻¹ a σ)
      have h0 : -a / σ + σ⁻¹ * a = 0 := by field_simp [hσ]; ring
      have h1 : σ⁻¹ * σ = 1 := inv_mul_cancel₀ hσ
      rw [h0, h1, momentAffineLin_zero_one] at h
      exact h)).toContinuousLinearEquiv

/-- Pointwise evaluation of `momentAffineEquiv k a hσ` agrees with `momentAffineLin k a σ`. -/
@[simp]
lemma momentAffineEquiv_apply (k : ℕ) (a : ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (v : EuclideanSpace ℝ (Fin k)) :
    momentAffineEquiv k a hσ v = momentAffineLin k a σ v := rfl

/-- Determinant of the lower-triangular map `momentAffineLin k a σ` as `∏ i : Fin k, σ ^ (i + 1)`.
-/
lemma det_momentAffineLin (k : ℕ) (a σ : ℝ) :
    LinearMap.det (momentAffineLin k a σ) = ∏ i : Fin k, σ ^ (i.1 + 1) := by
  let b := EuclideanSpace.basisFun (Fin k) ℝ
  rw [← LinearMap.det_toMatrix b.toBasis]
  have hrep : ∀ (v : EuclideanSpace ℝ (Fin k)) (m : Fin k),
      b.toBasis.repr v m = v m := fun v m ↦ by
    simp [b, OrthonormalBasis.coe_toBasis_repr_apply]
  have htri :
      (LinearMap.toMatrix b.toBasis b.toBasis (momentAffineLin k a σ)).IsLowerTriangular := by
    intro i j hij
    rw [LinearMap.toMatrix_apply, hrep]
    change momentAffineLin k a σ (b j) i = 0
    rw [momentAffineLin_apply, Finset.sum_eq_single j]
    · have hij' : i.1 < j.1 := hij
      have hchoose : (i.1 + 1).choose (j.1 + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [hchoose]
    · intro l _ hlj
      have : (b j : EuclideanSpace ℝ (Fin k)) l = 0 := by
        simp [b, EuclideanSpace.basisFun_apply, hlj]
      rw [this, mul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [Matrix.det_of_isLowerTriangular _ htri]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [LinearMap.toMatrix_apply, hrep]
  change momentAffineLin k a σ (b i) i = σ ^ (i.1 + 1)
  rw [momentAffineLin_apply, Finset.sum_eq_single i]
  · simp [b]
  · intro j _ hji
    have : (b i : EuclideanSpace ℝ (Fin k)) j = 0 := by
      simp [b, EuclideanSpace.basisFun_apply, hji]
    rw [this, mul_zero]
  · intro hi'; exact absurd (Finset.mem_univ i) hi'

/-- At unit scale `σ = 1`, the affine symmetry `momentAffineLin k a 1` has determinant `1`. -/
lemma det_momentAffineLin_one (k : ℕ) (a : ℝ) :
    LinearMap.det (momentAffineLin k a 1) = 1 := by
  rw [det_momentAffineLin]
  simp

/-- Exact image of `momentFrenetBall` under the affine symmetry `ξ ↦ Γ_k(a) + L_{a, σ}(ξ)`. -/
theorem image_momentFrenetBall_momentAffine {k : ℕ} (a : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (lam h t₀ : ℝ) :
    (fun ξ ↦ EuclideanSpace.momentCurve k a + momentAffineLin k a σ ξ) ''
        momentFrenetBall k lam h t₀ =
      momentFrenetBall k lam (σ * h) (a + σ * t₀) := by
  ext y
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    refine ⟨fun j ↦ σ ^ (j.1 + 1) * c j, fun j ↦ ?_, ?_⟩
    · rw [abs_mul, abs_pow, abs_of_pos hσ, mul_pow]
      calc σ ^ (j.1 + 1) * |c j|
          ≤ σ ^ (j.1 + 1) * (lam * h ^ (j.1 + 1)) :=
            mul_le_mul_of_nonneg_left (hc j) (pow_nonneg hσ.le _)
        _ = lam * (σ ^ (j.1 + 1) * h ^ (j.1 + 1)) := by ring
    · dsimp only
      rw [map_add, ← add_assoc, ← momentAffineLin_momentCurve, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, momentAffineLin_iteratedDeriv k a σ t₀ (by omega), smul_smul, mul_comm]
  · rintro ⟨d, hd, rfl⟩
    refine ⟨EuclideanSpace.momentCurve k t₀ +
      ∑ j : Fin k, ((σ ^ (j.1 + 1))⁻¹ * d j) •
        iteratedDeriv (j.1 + 1) (EuclideanSpace.momentCurve k) t₀, ?_, ?_⟩
    · refine ⟨fun j ↦ (σ ^ (j.1 + 1))⁻¹ * d j, fun j ↦ ?_, rfl⟩
      rw [abs_mul, abs_inv, abs_pow, abs_of_pos hσ]
      have hpos : 0 < σ ^ (j.1 + 1) := pow_pos hσ _
      calc (σ ^ (j.1 + 1))⁻¹ * |d j|
          ≤ (σ ^ (j.1 + 1))⁻¹ * (lam * (σ * h) ^ (j.1 + 1)) :=
            mul_le_mul_of_nonneg_left (hd j) (inv_nonneg.mpr hpos.le)
        _ = lam * h ^ (j.1 + 1) := by
            rw [mul_pow]
            field_simp [hpos.ne']
    · dsimp only
      rw [map_add, ← add_assoc, ← momentAffineLin_momentCurve, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, momentAffineLin_iteratedDeriv k a σ t₀ (by omega), smul_smul]
      congr 1
      have hpos : (σ ^ (j.1 + 1)) ≠ 0 := (pow_pos hσ _).ne'
      field_simp [hpos]

end MomentAffineSymmetry

end MeasureTheory
