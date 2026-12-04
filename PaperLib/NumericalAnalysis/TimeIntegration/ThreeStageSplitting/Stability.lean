module

public import PaperLib.NumericalAnalysis.TimeIntegration.ThreeStageSplitting.Basic
public import PaperLib.NumericalAnalysis.TimeIntegration.TwoStageSplitting.Expectation

/-!
# Linear Stability Intervals and BCSS Energy-Error Bound for Three-Stage Splitting

Sharp connected linear stability intervals, extended-real BCSS energy-error bound $\rho_3(h, b)$,
expected harmonic-oscillator energy error, and Hybrid Monte Carlo (HMC) Metropolis acceptance
probability lower bounds along the hyperbola $6 a b - 2 a - b + 1 / 2 = 0$ of three-stage
palindromic splitting integrators (Blanes–Casas–Sanz-Serna 2014; Campos–Sanz-Serna 2017;
Predescu et al. 2012).

## Main declarations

- **BCSS bound**: `threeStageHyperbolaDenom`, `threeStageHyperbolaNumPoly`, `bcssRho3Real`,
  `bcssRho3Raw`, `bcssRho3`, `bcssRho3Real_nonneg`, `bcssRho3Real_vv3_eq`,
  `bcssRho3_eq_bcssRho3Raw_of_pos`, `bcssRho3_vv3_three_sqrt_three`,
  `one_sub_threeStageOscA_hyperbola_sq`, `threeStageOscB_add_threeStageOscC_hyperbola`,
  `bcssRho3Real_eq_div` (in `NumericalAnalysis`).
- **Stability interval**: `threeStageStabilityLimit`, `threeStageStabilityLimit_vv3`,
  `threeStageStabilityLimit_pos`, `threeStageStabilityLimit_lt_three_sqrt_three`,
  `threeStageStabilityLimit_le_six`, `threeStageStabilityLimit_eq_six_iff`,
  `threeStageHyperbolaDenom_pos_of_lt_limit`, `threeStageOscillatorMatrix_vv3_three_sqrt_three`,
  `threeStageOscillatorMatrix_vv3_six`, `threeStageOscillatorMatrix_vv3_six_unbounded`,
  `threeStageOscillatorMatrix_hyperbola_pow_bounded_of_lt_limit`,
  `threeStageOscillatorMatrix_unbounded_of_one_lt_abs_A`,
  `threeStageOscillatorMatrix_hyperbola_stabilityLimit_unbounded`,
  `bcssRho3_eq_top_at_stabilityLimit`, `continuousOn_bcssRho3Real_Ico_limit`.
- **Expectation, HMC, and witness**: `integral_harmonicEnergyError_threeStage_eq`,
  `integral_harmonicEnergyError_threeStage_le`,
  `hmcAcceptanceFactor_bcssRho3Real_le_integral`,
  `exists_threeStage_stability_separation_witness`.
-/

public section

open Matrix MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace NumericalAnalysis

section HyperbolaBCSSBound

/-- Stability denominator polynomial along the three-stage hyperbola $a(b) = (b - 1/2)/(6b - 2)$. -/
noncomputable def threeStageHyperbolaDenom (h b : ℝ) : ℝ :=
  (3 * b - b * h ^ 2 * (b - 1 / 4) - 1) * (1 - 3 * b - b * h ^ 2 * (b - 1 / 2) ^ 2) *
    (-9 * b ^ 2 + 6 * b - h ^ 2 * (b ^ 3 - 5 / 4 * b ^ 2 + b / 2 - 1 / 16) - 1)

theorem threeStageHyperbolaDenom_def : threeStageHyperbolaDenom = fun h b ↦
    (3 * b - b * h ^ 2 * (b - 1 / 4) - 1) * (1 - 3 * b - b * h ^ 2 * (b - 1 / 2) ^ 2) *
      (-9 * b ^ 2 + 6 * b - h ^ 2 * (b ^ 3 - 5 / 4 * b ^ 2 + b / 2 - 1 / 16) - 1) := by
  ext h b; unfold threeStageHyperbolaDenom; rfl

theorem threeStageHyperbolaDenom_apply (h b : ℝ) :
    threeStageHyperbolaDenom h b =
      (3 * b - b * h ^ 2 * (b - 1 / 4) - 1) * (1 - 3 * b - b * h ^ 2 * (b - 1 / 2) ^ 2) *
        (-9 * b ^ 2 + 6 * b - h ^ 2 * (b ^ 3 - 5 / 4 * b ^ 2 + b / 2 - 1 / 16) - 1) := by
  unfold threeStageHyperbolaDenom; rfl

private lemma threeStageHyperbolaDenom_vv3 (h : ℝ) :
    threeStageHyperbolaDenom h (1 / 6) = (36 - h ^ 2) * (27 - h ^ 2) ^ 2 / 419904 := by
  rw [threeStageHyperbolaDenom_apply]; ring

/-- Numerator polynomial factor along the three-stage hyperbola $a(b) = (b - 1/2)/(6b - 2)$. -/
noncomputable def threeStageHyperbolaNumPoly (h b : ℝ) : ℝ :=
  -3 * b ^ 4 + 8 * b ^ 3 - 19 / 4 * b ^ 2 + b +
    b ^ 2 * h ^ 2 * (b ^ 3 - 5 / 4 * b ^ 2 + b / 2 - 1 / 16) - 1 / 16

theorem threeStageHyperbolaNumPoly_def : threeStageHyperbolaNumPoly = fun h b ↦
    -3 * b ^ 4 + 8 * b ^ 3 - 19 / 4 * b ^ 2 + b +
      b ^ 2 * h ^ 2 * (b ^ 3 - 5 / 4 * b ^ 2 + b / 2 - 1 / 16) - 1 / 16 := by
  ext h b; unfold threeStageHyperbolaNumPoly; rfl

theorem threeStageHyperbolaNumPoly_apply (h b : ℝ) :
    threeStageHyperbolaNumPoly h b = -3 * b ^ 4 + 8 * b ^ 3 - 19 / 4 * b ^ 2 + b +
      b ^ 2 * h ^ 2 * (b ^ 3 - 5 / 4 * b ^ 2 + b / 2 - 1 / 16) - 1 / 16 := by
  unfold threeStageHyperbolaNumPoly; rfl

private lemma threeStageHyperbolaNumPoly_vv3 (h : ℝ) :
    threeStageHyperbolaNumPoly h (1 / 6) = (27 - h ^ 2) / 3888 := by
  rw [threeStageHyperbolaNumPoly_apply]; ring

/-- Real-valued BCSS energy-error bound $\rho_{3,\mathbb{R}}(h, b)$ along the hyperbola. -/
noncomputable def bcssRho3Real (h b : ℝ) : ℝ :=
  if b = 1 / 6 then if h ^ 2 < 36 then h ^ 4 / (72 * (36 - h ^ 2)) else 0
  else if 0 < threeStageHyperbolaDenom h b then
    h ^ 4 * threeStageHyperbolaNumPoly h b ^ 2 / (2 * threeStageHyperbolaDenom h b) else 0

theorem bcssRho3Real_def : bcssRho3Real = fun h b ↦
    if b = 1 / 6 then if h ^ 2 < 36 then h ^ 4 / (72 * (36 - h ^ 2)) else 0
    else if 0 < threeStageHyperbolaDenom h b then
      h ^ 4 * threeStageHyperbolaNumPoly h b ^ 2 / (2 * threeStageHyperbolaDenom h b) else 0 := by
  ext h b; unfold bcssRho3Real; rfl

theorem bcssRho3Real_apply (h b : ℝ) : bcssRho3Real h b =
    if b = 1 / 6 then if h ^ 2 < 36 then h ^ 4 / (72 * (36 - h ^ 2)) else 0
    else if 0 < threeStageHyperbolaDenom h b then
      h ^ 4 * threeStageHyperbolaNumPoly h b ^ 2 / (2 * threeStageHyperbolaDenom h b) else 0 := by
  unfold bcssRho3Real; rfl

/-- Raw extended-real BCSS energy-error bound $\rho_{3,\mathrm{raw}}(h, b)$. -/
noncomputable def bcssRho3Raw (h b : ℝ) : WithTop ℝ :=
  if 0 < threeStageHyperbolaDenom h b then
    ((h ^ 4 * threeStageHyperbolaNumPoly h b ^ 2 / (2 * threeStageHyperbolaDenom h b) : ℝ) :
      WithTop ℝ) else ⊤

theorem bcssRho3Raw_def : bcssRho3Raw = fun h b ↦
    if 0 < threeStageHyperbolaDenom h b then
      ((h ^ 4 * threeStageHyperbolaNumPoly h b ^ 2 / (2 * threeStageHyperbolaDenom h b) : ℝ) :
        WithTop ℝ) else ⊤ := by ext h b; unfold bcssRho3Raw; rfl

theorem bcssRho3Raw_apply (h b : ℝ) : bcssRho3Raw h b =
    if 0 < threeStageHyperbolaDenom h b then
      ((h ^ 4 * threeStageHyperbolaNumPoly h b ^ 2 / (2 * threeStageHyperbolaDenom h b) : ℝ) :
        WithTop ℝ) else ⊤ := by unfold bcssRho3Raw; rfl

/-- Extended-real BCSS energy-error bound $\rho_3(h, b) : \mathrm{WithTop}\,\mathbb{R}$ cancelling
the removable factor $(27 - h^2)^2$ at $b = 1/6$ on $h^2 < 36$. -/
noncomputable def bcssRho3 (h b : ℝ) : WithTop ℝ :=
  if b = 1 / 6 then if h ^ 2 < 36 then ((h ^ 4 / (72 * (36 - h ^ 2)) : ℝ) : WithTop ℝ) else ⊤
  else bcssRho3Raw h b

theorem bcssRho3_def : bcssRho3 = fun h b ↦
    if b = 1 / 6 then if h ^ 2 < 36 then ((h ^ 4 / (72 * (36 - h ^ 2)) : ℝ) : WithTop ℝ) else ⊤
    else bcssRho3Raw h b := by ext h b; unfold bcssRho3; rfl

theorem bcssRho3_apply (h b : ℝ) : bcssRho3 h b =
    if b = 1 / 6 then if h ^ 2 < 36 then ((h ^ 4 / (72 * (36 - h ^ 2)) : ℝ) : WithTop ℝ) else ⊤
    else bcssRho3Raw h b := by unfold bcssRho3; rfl

/-- At zero step size, `bcssRho3Real 0 b = 0`. -/
@[simp] theorem bcssRho3Real_zero (b : ℝ) : bcssRho3Real 0 b = 0 := by
  rw [bcssRho3Real_apply]; split_ifs <;> simp

/-- Nonnegativity of `bcssRho3Real h b` for all `h, b : ℝ`. -/
theorem bcssRho3Real_nonneg (h b : ℝ) : 0 ≤ bcssRho3Real h b := by
  rw [bcssRho3Real_apply]; split_ifs
  · exact div_nonneg (by positivity) (by nlinarith)
  · exact le_rfl
  · exact div_nonneg (by positivity) (by positivity)
  · exact le_rfl

/-- Reduced closed-form formula for `bcssRho3Real h (1 / 6)` whenever `h ^ 2 < 36`. -/
theorem bcssRho3Real_vv3_eq {h : ℝ} (hh : h ^ 2 < 36) :
    bcssRho3Real h (1 / 6) = h ^ 4 / (72 * (36 - h ^ 2)) := by
  simp only [bcssRho3Real_apply, hh, ↓reduceIte]

/-- Whenever `0 < threeStageHyperbolaDenom h b`, `bcssRho3`, `bcssRho3Raw`, and `bcssRho3Real`
coincide. -/
theorem bcssRho3_eq_bcssRho3Raw_of_pos {h b : ℝ} (hden : 0 < threeStageHyperbolaDenom h b) :
    bcssRho3 h b = bcssRho3Raw h b ∧ bcssRho3Raw h b = ↑(bcssRho3Real h b) := by
  by_cases hb : b = 1 / 6
  · subst hb; have hden' := hden; rw [threeStageHyperbolaDenom_vv3] at hden'
    have h27 : 27 - h ^ 2 ≠ 0 := fun h0 ↦ by rw [h0] at hden'; norm_num at hden'
    have h36 : h ^ 2 < 36 := by nlinarith [sq_pos_of_ne_zero h27]
    have heq : h ^ 4 * threeStageHyperbolaNumPoly h (1 / 6) ^ 2 /
        (2 * threeStageHyperbolaDenom h (1 / 6)) = h ^ 4 / (72 * (36 - h ^ 2)) := by
      rw [threeStageHyperbolaNumPoly_vv3, threeStageHyperbolaDenom_vv3,
        div_eq_div_iff (by linarith) (by linarith)]; ring
    simp only [bcssRho3_apply, bcssRho3Raw_apply, bcssRho3Real_vv3_eq h36, h36, hden, ↓reduceIte,
      heq, and_self]
  · exact ⟨by simp only [bcssRho3_apply, hb, ↓reduceIte],
      by simp only [bcssRho3Raw_apply, bcssRho3Real_apply, hb, hden, ↓reduceIte]⟩

/-- At `h = 3 * √3` and `b = 1 / 6`, `bcssRho3Raw` evaluates to `⊤` while `bcssRho3` resolves the
removable singularity to `9 / 8`. -/
theorem bcssRho3_vv3_three_sqrt_three : bcssRho3Raw (3 * Real.sqrt 3) (1 / 6) = ⊤ ∧
    bcssRho3 (3 * Real.sqrt 3) (1 / 6) = ↑(9 / 8 : ℝ) := by
  have hsq : (3 * Real.sqrt 3) ^ 2 = 27 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have h4 : (3 * Real.sqrt 3) ^ 4 = 729 := by
    rw [show (3 * Real.sqrt 3) ^ 4 = ((3 * Real.sqrt 3) ^ 2) ^ 2 by ring, hsq]; norm_num
  have hnot : ¬(0 < threeStageHyperbolaDenom (3 * Real.sqrt 3) (1 / 6)) := by
    rw [threeStageHyperbolaDenom_vv3, hsq]; norm_num
  have hlt : (3 * Real.sqrt 3) ^ 2 < 36 := by linarith
  exact ⟨by simp only [bcssRho3Raw_apply, hnot, ↓reduceIte],
    by simp only [bcssRho3_apply, hlt, ↓reduceIte]; congr 1; rw [hsq, h4]; norm_num⟩

private lemma hyperbolaA_mul_den {b : ℝ} (hb : b ≠ 1 / 3) :
    threeStageHyperbolaA b * (6 * b - 2) = b - 1 / 2 := by
  rw [threeStageHyperbolaA_def, div_mul_cancel₀ _ (fun h0 ↦ hb (by linarith))]

private lemma clear_hyperbola_den3 {b x y : ℝ} (hb : b ≠ 1 / 3)
    (h : x * (6 * b - 2) ^ 3 = y) : x = y / (8 * (3 * b - 1) ^ 3) := by
  have hd : 6 * b - 2 ≠ 0 := fun h0 ↦ hb (by linarith)
  rw [show 8 * (3 * b - 1) ^ 3 = (6 * b - 2) ^ 3 by ring, eq_div_iff (pow_ne_zero 3 hd)]
  exact h

/-- Exact polynomial identity for $1 - A_h(a(b), b)^2$ along the hyperbola ($b \ne 1/3$). -/
theorem one_sub_threeStageOscA_hyperbola_sq {b : ℝ} (hb : b ≠ 1 / 3) (h : ℝ) :
    1 - threeStageOscA h (threeStageHyperbolaA b) b ^ 2 =
      -(threeStageOscB h (threeStageHyperbolaA b) b *
          threeStageOscC h (threeStageHyperbolaA b) b) ∧
    1 - threeStageOscA h (threeStageHyperbolaA b) b ^ 2 =
      h ^ 2 * ((4 * b ^ 2 - 4 * b + 1) * h ^ 2 + 24 * b - 8) ^ 2 *
        threeStageHyperbolaDenom h b / (64 * (3 * b - 1) ^ 6) := by
  refine ⟨one_sub_threeStageOscA_sq h (threeStageHyperbolaA b) b, ?_⟩
  set a := threeStageHyperbolaA b; set d := 6 * b - 2
  have hd : d ≠ 0 := fun h0 ↦ hb (by dsimp [d] at h0; linarith)
  have hAmul : threeStageOscA h a b * d ^ 3 = d ^ 3 - d ^ 3 * h ^ 2 / 2 +
      (b - 1 / 2) * d * (1 / 2 - b) * ((1 / 2 + b) * d - (b - 1 / 2)) * h ^ 4 -
      2 * (b - 1 / 2) ^ 2 * b * (d / 2 - (b - 1 / 2)) * (1 / 2 - b) ^ 2 * h ^ 6 := by
    rw [show threeStageOscA h a b * d ^ 3 = d ^ 3 - d ^ 3 * h ^ 2 / 2 +
      (a * d) * d * (1 / 2 - b) * ((1 / 2 + b) * d - (a * d)) * h ^ 4 -
      2 * (a * d) ^ 2 * b * (d / 2 - (a * d)) * (1 / 2 - b) ^ 2 * h ^ 6 by
        rw [threeStageOscA_def]; ring, hyperbolaA_mul_den hb]
  rw [show 64 * (3 * b - 1) ^ 6 = d ^ 6 by dsimp [d]; ring, eq_div_iff (pow_ne_zero 6 hd),
    show (1 - threeStageOscA h a b ^ 2) * d ^ 6 = d ^ 6 - (threeStageOscA h a b * d ^ 3) ^ 2 by
      ring, hAmul, threeStageHyperbolaDenom_apply]; dsimp [d]; ring

private lemma threeStageOscB_hyperbola_factored {b : ℝ} (hb : b ≠ 1 / 3) (h : ℝ) :
    threeStageOscB h (threeStageHyperbolaA b) b =
      -h * ((4 * b ^ 2 - 4 * b + 1) * h ^ 2 + 24 * b - 8) *
        (-9 * b ^ 2 + 6 * b - h ^ 2 * (b ^ 3 - 5 / 4 * b ^ 2 + b / 2 - 1 / 16) - 1) /
        (8 * (3 * b - 1) ^ 3) := by
  refine clear_hyperbola_den3 hb ?_
  set a := threeStageHyperbolaA b; set d := 6 * b - 2
  rw [show threeStageOscB h a b * d ^ 3 = h * d ^ 3 -
      2 * (a * d) * (d - (a * d)) * d * (1 / 2 - b) * h ^ 3 +
      2 * (a * d) ^ 2 * (d / 2 - (a * d)) * (1 / 2 - b) ^ 2 * h ^ 5 by
    rw [threeStageOscB_def]; ring, hyperbolaA_mul_den hb]; dsimp [d]; ring

private lemma threeStageOscC_hyperbola_factored {b : ℝ} (hb : b ≠ 1 / 3) (h : ℝ) :
    threeStageOscC h (threeStageHyperbolaA b) b =
      h * ((4 * b ^ 2 - 4 * b + 1) * h ^ 2 + 24 * b - 8) *
        (3 * b - b * h ^ 2 * (b - 1 / 4) - 1) * (1 - 3 * b - b * h ^ 2 * (b - 1 / 2) ^ 2) /
        (8 * (3 * b - 1) ^ 3) := by
  refine clear_hyperbola_den3 hb ?_
  set a := threeStageHyperbolaA b; set d := 6 * b - 2
  rw [show threeStageOscC h a b * d ^ 3 = -h * d ^ 3 +
      (2 * (a * d) * b * (1 - b) - (a * d) / 2 + d / 4) * d ^ 2 * h ^ 3 +
      2 * (a * d) * b * (1 / 2 - b) * ((a * d) * (1 - b) - d / 2) * d * h ^ 5 +
      2 * (a * d) ^ 2 * b ^ 2 * (d / 2 - (a * d)) * (1 / 2 - b) ^ 2 * h ^ 7 by
    rw [threeStageOscC_def]; ring, hyperbolaA_mul_den hb]; dsimp [d]; ring

/-- Exact polynomial factorization for $B_h(a(b), b) + C_h(a(b), b)$ along the hyperbola. -/
theorem threeStageOscB_add_threeStageOscC_hyperbola {b : ℝ} (hb : b ≠ 1 / 3) (h : ℝ) :
    threeStageOscB h (threeStageHyperbolaA b) b + threeStageOscC h (threeStageHyperbolaA b) b =
      h ^ 3 * ((4 * b ^ 2 - 4 * b + 1) * h ^ 2 + 24 * b - 8) *
        threeStageHyperbolaNumPoly h b / (8 * (3 * b - 1) ^ 3) := by
  rw [threeStageOscB_hyperbola_factored hb, threeStageOscC_hyperbola_factored hb,
    threeStageHyperbolaNumPoly_apply, ← add_div]; congr 1; ring

/-- Algebraic identity $(B_h + C_h)^2 / (2(1 - A_h^2)) = \rho_{3,\mathbb{R}}(h, b)$ along the
hyperbola whenever $b \ne 1/3$, $h \ne 0$, $0 < \mathrm{threeStageHyperbolaDenom}(h, b)$, and
$(4 b^2 - 4 b + 1) h^2 + 24 b - 8 \ne 0$. -/
theorem bcssRho3Real_eq_div {h b : ℝ} (hb : b ≠ 1 / 3) (hh : h ≠ 0)
    (hden : 0 < threeStageHyperbolaDenom h b)
    (hres : (4 * b ^ 2 - 4 * b + 1) * h ^ 2 + 24 * b - 8 ≠ 0) :
    (threeStageOscB h (threeStageHyperbolaA b) b +
        threeStageOscC h (threeStageHyperbolaA b) b) ^ 2 /
      (2 * (1 - threeStageOscA h (threeStageHyperbolaA b) b ^ 2)) = bcssRho3Real h b := by
  have hraw := (bcssRho3_eq_bcssRho3Raw_of_pos hden).2
  simp only [bcssRho3Raw_apply, hden, ↓reduceIte] at hraw
  have hd : 6 * b - 2 ≠ 0 := fun h0 ↦ hb (by linarith)
  have hc_ne : h ^ 2 * ((4 * b ^ 2 - 4 * b + 1) * h ^ 2 + 24 * b - 8) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hh) (pow_ne_zero 2 hres)
  have hnum : (threeStageOscB h (threeStageHyperbolaA b) b +
      threeStageOscC h (threeStageHyperbolaA b) b) ^ 2 =
      (h ^ 2 * ((4 * b ^ 2 - 4 * b + 1) * h ^ 2 + 24 * b - 8) ^ 2) *
        (h ^ 4 * threeStageHyperbolaNumPoly h b ^ 2) / (6 * b - 2) ^ 6 := by
    rw [threeStageOscB_add_threeStageOscC_hyperbola hb,
      show 8 * (3 * b - 1) ^ 3 = (6 * b - 2) ^ 3 by ring, div_pow, ← pow_mul]; congr 1; ring
  have hden' : 2 * (1 - threeStageOscA h (threeStageHyperbolaA b) b ^ 2) =
      (h ^ 2 * ((4 * b ^ 2 - 4 * b + 1) * h ^ 2 + 24 * b - 8) ^ 2) *
        (2 * threeStageHyperbolaDenom h b) / (6 * b - 2) ^ 6 := by
    rw [(one_sub_threeStageOscA_hyperbola_sq hb h).2,
      show 64 * (3 * b - 1) ^ 6 = (6 * b - 2) ^ 6 by ring, mul_div_assoc']; congr 1; ring
  rw [(WithTop.coe_eq_coe.mp hraw).symm, hnum, hden', div_div_div_cancel_right₀ (pow_ne_zero 6 hd),
    mul_div_mul_left _ _ hc_ne]

end HyperbolaBCSSBound

section StabilityInterval

/-- Connected linear stability limit $\mathrm{stab}_3(b)$ along the three-stage hyperbola. -/
noncomputable def threeStageStabilityLimit (b : ℝ) : ℝ :=
  if b = 1 / 6 then 6
  else if b ≤ 1 / 6 then Real.sqrt (-(3 * b - 1) ^ 2 / ((b - 1 / 4) * (b - 1 / 2) ^ 2))
  else Real.sqrt ((1 - 3 * b) / (b * (b - 1 / 2) ^ 2))

theorem threeStageStabilityLimit_def : threeStageStabilityLimit = fun b ↦
    if b = 1 / 6 then 6
    else if b ≤ 1 / 6 then Real.sqrt (-(3 * b - 1) ^ 2 / ((b - 1 / 4) * (b - 1 / 2) ^ 2))
    else Real.sqrt ((1 - 3 * b) / (b * (b - 1 / 2) ^ 2)) := by
  ext b; unfold threeStageStabilityLimit; rfl

theorem threeStageStabilityLimit_apply (b : ℝ) : threeStageStabilityLimit b =
    if b = 1 / 6 then 6
    else if b ≤ 1 / 6 then Real.sqrt (-(3 * b - 1) ^ 2 / ((b - 1 / 4) * (b - 1 / 2) ^ 2))
    else Real.sqrt ((1 - 3 * b) / (b * (b - 1 / 2) ^ 2)) := by
  unfold threeStageStabilityLimit; rfl

theorem threeStageStabilityLimit_vv3 : threeStageStabilityLimit (1 / 6) = 6 := by
  simp only [threeStageStabilityLimit_apply, ↓reduceIte]

private lemma limit_left_sq {b : ℝ} (hb₄ : b < 1 / 4) (h16 : b ≠ 1 / 6) (hle : b ≤ 1 / 6) :
    threeStageStabilityLimit b ^ 2 = (1 - 3 * b) ^ 2 / ((1 / 4 - b) * (1 / 2 - b) ^ 2) := by
  have hden : 0 < (1 / 4 - b) * (1 / 2 - b) ^ 2 :=
    mul_pos (by linarith) (sq_pos_of_ne_zero (by linarith))
  have heq : -(3 * b - 1) ^ 2 / ((b - 1 / 4) * (b - 1 / 2) ^ 2) =
      (1 - 3 * b) ^ 2 / ((1 / 4 - b) * (1 / 2 - b) ^ 2) := by
    rw [div_eq_div_iff (by nlinarith) hden.ne']; ring
  simp only [threeStageStabilityLimit_apply, h16, hle, ↓reduceIte, heq]
  exact Real.sq_sqrt (div_nonneg (sq_nonneg _) hden.le)

private lemma limit_right_sq {b : ℝ} (hb₀ : 0 < b) (hb₄ : b < 1 / 4) (h16 : b ≠ 1 / 6)
    (hle : ¬b ≤ 1 / 6) :
    threeStageStabilityLimit b ^ 2 = (1 - 3 * b) / (b * (b - 1 / 2) ^ 2) := by
  have hden : 0 < b * (b - 1 / 2) ^ 2 := mul_pos hb₀ (sq_pos_of_ne_zero (by linarith))
  simp only [threeStageStabilityLimit_apply, h16, hle, ↓reduceIte]
  exact Real.sq_sqrt (div_nonneg (by linarith) hden.le)

/-- Strict positivity of `threeStageStabilityLimit b` for every `b ∈ (0, 1 / 4)`. -/
theorem threeStageStabilityLimit_pos {b : ℝ} (hb₀ : 0 < b) (hb₄ : b < 1 / 4) :
    0 < threeStageStabilityLimit b := by
  rw [threeStageStabilityLimit_apply]; split_ifs
  · norm_num
  · exact Real.sqrt_pos.mpr (div_pos_of_neg_of_neg
      (neg_lt_zero.mpr (sq_pos_of_ne_zero (by linarith : 3 * b - 1 ≠ 0)))
      (mul_neg_of_neg_of_pos (by linarith) (sq_pos_of_ne_zero (by linarith))))
  · exact Real.sqrt_pos.mpr (div_pos (by linarith) (mul_pos hb₀ (sq_pos_of_ne_zero (by linarith))))

/-- Strict upper bound `threeStageStabilityLimit b < 3 * Real.sqrt 3` for `b ∈ (0, 1 / 4)` with
`b ≠ 1 / 6`. -/
theorem threeStageStabilityLimit_lt_three_sqrt_three {b : ℝ} (hb₀ : 0 < b) (hb₄ : b < 1 / 4)
    (hne : b ≠ 1 / 6) : threeStageStabilityLimit b < 3 * Real.sqrt 3 := by
  rw [← show Real.sqrt 27 = 3 * Real.sqrt 3 by
    rw [show (27 : ℝ) = 3 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)], threeStageStabilityLimit_apply]
  simp only [hne, ↓reduceIte]; split_ifs with hle
  · have hb16 : b < 1 / 6 := lt_of_le_of_ne hle hne
    have hd : 0 < (1 / 4 - b) * (1 / 2 - b) ^ 2 :=
      mul_pos (by linarith) (sq_pos_of_ne_zero (by linarith))
    rw [show -(3 * b - 1) ^ 2 / ((b - 1 / 4) * (b - 1 / 2) ^ 2) =
        (1 - 3 * b) ^ 2 / ((1 / 4 - b) * (1 / 2 - b) ^ 2) by
      rw [div_eq_div_iff (by nlinarith) hd.ne']; ring]
    refine Real.sqrt_lt_sqrt (div_nonneg (sq_nonneg _) hd.le) ((div_lt_iff₀ hd).mpr ?_)
    linarith [div_pos (mul_pos (by linarith : 0 < 1 - 6 * b)
        (by nlinarith [sq_nonneg (b - 3 / 8)] : 0 < 72 * b ^ 2 - 54 * b + 11))
        (by norm_num : (0 : ℝ) < 16),
      show 27 * ((1 / 4 - b) * (1 / 2 - b) ^ 2) - (1 - 3 * b) ^ 2 =
        (1 - 6 * b) * (72 * b ^ 2 - 54 * b + 11) / 16 by ring]
  · have hb16 : 1 / 6 < b := lt_of_not_ge hle
    have hd : 0 < b * (b - 1 / 2) ^ 2 := mul_pos hb₀ (sq_pos_of_ne_zero (by linarith))
    refine Real.sqrt_lt_sqrt (div_nonneg (by linarith) hd.le) ((div_lt_iff₀ hd).mpr ?_)
    linarith [div_pos (mul_pos (by linarith : 0 < 6 * b - 1)
        (by nlinarith [sq_nonneg (b - 5 / 12)] : 0 < 18 * b ^ 2 - 15 * b + 4))
        (by norm_num : (0 : ℝ) < 4),
      show 27 * (b * (b - 1 / 2) ^ 2) - (1 - 3 * b) =
        (6 * b - 1) * (18 * b ^ 2 - 15 * b + 4) / 4 by ring]

/-- Sharp upper bound `threeStageStabilityLimit b ≤ 6` for every `b ∈ (0, 1 / 4)`. -/
theorem threeStageStabilityLimit_le_six {b : ℝ} (hb₀ : 0 < b) (hb₄ : b < 1 / 4) :
    threeStageStabilityLimit b ≤ 6 := by
  by_cases h16 : b = 1 / 6
  · rw [h16, threeStageStabilityLimit_vv3]
  · have h2 : Real.sqrt 3 < 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    exact ((threeStageStabilityLimit_lt_three_sqrt_three hb₀ hb₄ h16).trans (by linarith)).le

/-- Uniqueness of the optimal velocity-Verlet parameter `b = 1 / 6` on `(0, 1 / 4)`. -/
theorem threeStageStabilityLimit_eq_six_iff {b : ℝ} (hb₀ : 0 < b) (hb₄ : b < 1 / 4) :
    threeStageStabilityLimit b = 6 ↔ b = 1 / 6 := by
  refine ⟨fun heq ↦ by_contra fun hne ↦ ?_, fun h ↦ by rw [h, threeStageStabilityLimit_vv3]⟩
  have hlt := threeStageStabilityLimit_lt_three_sqrt_three hb₀ hb₄ hne
  have h2 : Real.sqrt 3 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

private lemma threeStageHyperbolaDenom_pos_of_sq_lt {b h : ℝ} (hb₀ : 0 < b) (hb₄ : b < 1 / 4)
    (hne : b ≠ 1 / 6) (hh : h ^ 2 < threeStageStabilityLimit b ^ 2) :
    0 < threeStageHyperbolaDenom h b := by
  have h14 : 0 < 1 / 4 - b := by linarith
  have h12 : 0 < 1 / 2 - b := by linarith
  rw [threeStageHyperbolaDenom_apply, show
    (3 * b - b * h ^ 2 * (b - 1 / 4) - 1) * (1 - 3 * b - b * h ^ 2 * (b - 1 / 2) ^ 2) *
      (-9 * b ^ 2 + 6 * b - h ^ 2 * (b ^ 3 - 5 / 4 * b ^ 2 + b / 2 - 1 / 16) - 1) =
    (1 - 3 * b - b * (1 / 4 - b) * h ^ 2) * (1 - 3 * b - b * (1 / 2 - b) ^ 2 * h ^ 2) *
      ((1 - 3 * b) ^ 2 - (1 / 4 - b) * (1 / 2 - b) ^ 2 * h ^ 2) by ring]
  have hf1_of_f3 (hf3 : 0 < (1 - 3 * b) ^ 2 - (1 / 4 - b) * (1 / 2 - b) ^ 2 * h ^ 2) :
      0 < 1 - 3 * b - b * (1 / 4 - b) * h ^ 2 := by
    nlinarith [show (1 / 2 - b) ^ 2 - b * (1 - 3 * b) = 4 * (b - 1 / 4) ^ 2 by ring,
      sq_pos_of_ne_zero (by linarith : b - 1 / 4 ≠ 0), sq_nonneg h]
  by_cases hle : b ≤ 1 / 6
  · have hb16 : b < 1 / 6 := lt_of_le_of_ne hle hne
    rw [limit_left_sq hb₄ hne hle, lt_div_iff₀ (mul_pos h14 (sq_pos_of_ne_zero h12.ne'))] at hh
    have hf3 : 0 < (1 - 3 * b) ^ 2 - (1 / 4 - b) * (1 / 2 - b) ^ 2 * h ^ 2 := by linarith
    refine mul_pos (mul_pos (hf1_of_f3 hf3) ?_) hf3
    nlinarith [show (1 / 4 - b) - b * (1 - 3 * b) = (1 - 6 * b) * (1 / 2 - b) / 2 by ring,
      mul_pos (by linarith : 0 < 1 - 6 * b) h12, sq_nonneg h, sq_nonneg (1 / 2 - b)]
  · have hb16 : 1 / 6 < b := lt_of_not_ge hle
    rw [limit_right_sq hb₀ hb₄ hne hle, show (b - 1 / 2) ^ 2 = (1 / 2 - b) ^ 2 by ring,
      lt_div_iff₀ (mul_pos hb₀ (sq_pos_of_ne_zero h12.ne'))] at hh
    have hf3 : 0 < (1 - 3 * b) ^ 2 - (1 / 4 - b) * (1 / 2 - b) ^ 2 * h ^ 2 := by
      nlinarith [show b * (1 - 3 * b) - (1 / 4 - b) = (6 * b - 1) * (1 / 2 - b) / 2 by ring,
        mul_pos (by linarith : 0 < 6 * b - 1) h12, sq_nonneg h, sq_nonneg (1 / 2 - b)]
    exact mul_pos (mul_pos (hf1_of_f3 hf3) (by linarith)) hf3

/-- Positivity of `threeStageHyperbolaDenom h b` and strict inequality `|A_h(a(b), b)| < 1`
throughout `(0, threeStageStabilityLimit b)` away from the removable resonances. -/
theorem threeStageHyperbolaDenom_pos_of_lt_limit {b h : ℝ} (hb₀ : 0 < b) (hb₄ : b < 1 / 4)
    (hh₀ : 0 < h) (hh₁ : h < threeStageStabilityLimit b)
    (h27 : b = 1 / 6 → h ≠ 3 * Real.sqrt 3) :
    0 < threeStageHyperbolaDenom h b ∧
      (h ≠ Real.sqrt (8 * (1 - 3 * b)) / (1 - 2 * b) →
        |threeStageOscA h (threeStageHyperbolaA b) b| < 1) := by
  have hden : 0 < threeStageHyperbolaDenom h b := by
    by_cases h16 : b = 1 / 6
    · subst h16; rw [threeStageStabilityLimit_vv3] at hh₁
      have hsq27 : h ^ 2 ≠ 27 := fun heq ↦ h27 rfl <| by
        rw [← show Real.sqrt 27 = 3 * Real.sqrt 3 by
          rw [show (27 : ℝ) = 3 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
            Real.sqrt_sq (by norm_num)], ← heq, Real.sqrt_sq hh₀.le]
      rw [threeStageHyperbolaDenom_vv3]
      exact div_pos (mul_pos (by nlinarith)
        (sq_pos_of_ne_zero fun h0 ↦ hsq27 (by linarith))) (by norm_num)
    · exact threeStageHyperbolaDenom_pos_of_sq_lt hb₀ hb₄ h16 (sq_lt_sq' (by linarith) hh₁)
  refine ⟨hden, fun hres ↦ ?_⟩
  have hfac_ne : (4 * b ^ 2 - 4 * b + 1) * h ^ 2 + 24 * b - 8 ≠ 0 := fun h0 ↦ hres <| by
    have h12 : 0 < 1 - 2 * b := by linarith
    rw [← Real.sqrt_sq hh₀.le, eq_div_of_mul_eq (pow_ne_zero 2 h12.ne') (by linarith :
      h ^ 2 * (1 - 2 * b) ^ 2 = 8 * (1 - 3 * b)), Real.sqrt_div (by linarith),
      Real.sqrt_sq h12.le]
  have h1 := (one_sub_threeStageOscA_hyperbola_sq (by linarith : b ≠ 1 / 3) h).2
  have hpos : 0 < h ^ 2 * ((4 * b ^ 2 - 4 * b + 1) * h ^ 2 + 24 * b - 8) ^ 2 *
      threeStageHyperbolaDenom h b / (64 * (3 * b - 1) ^ 6) := by
    rw [show 64 * (3 * b - 1) ^ 6 = (6 * b - 2) ^ 6 by ring]
    exact div_pos (mul_pos (mul_pos (sq_pos_of_ne_zero hh₀.ne') (sq_pos_of_ne_zero hfac_ne)) hden)
      (even_iff_two_dvd.mpr ⟨3, rfl⟩ |>.pow_pos (by linarith : 6 * b - 2 ≠ 0))
  exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩

/-- At `b = 1 / 6`, `a = 1 / 3`, and `h = 3 * √3`, the VV3 propagator equals `+1`. -/
theorem threeStageOscillatorMatrix_vv3_three_sqrt_three :
    threeStageOscillatorMatrix (3 * Real.sqrt 3) (1 / 3) (1 / 6) = 1 := by
  set h := 3 * Real.sqrt 3
  have hsq : h ^ 2 = 27 := by dsimp [h]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hA : threeStageOscA h (1 / 3) (1 / 6) = 1 := by
    rw [threeStageOscA_def, show h ^ 4 = (h ^ 2) ^ 2 by ring,
      show h ^ 6 = (h ^ 2) ^ 3 by ring, hsq]; norm_num
  have hB : threeStageOscB h (1 / 3) (1 / 6) = 0 := by
    rw [← threeStageHyperbolaA_sixth, threeStageOscB_hyperbola_factored (by norm_num), hsq]
    norm_num
  have hC : threeStageOscC h (1 / 3) (1 / 6) = 0 := by
    rw [← threeStageHyperbolaA_sixth, threeStageOscC_hyperbola_factored (by norm_num), hsq]
    norm_num
  ext i j; revert i j
  simp only [Fin.forall_fin_two, threeStageOscillatorMatrix_00, threeStageOscillatorMatrix_01,
    threeStageOscillatorMatrix_10, threeStageOscillatorMatrix_11, hA, hB, hC,
    Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, zero_ne_one, not_false_eq_true, one_ne_zero]
  trivial

/-- Exact VV3 propagator matrix at `h = 6`, `b = 1 / 6`: `[[-1, 6], [0, -1]]`. -/
theorem threeStageOscillatorMatrix_vv3_six :
    threeStageOscillatorMatrix 6 (1 / 3) (1 / 6) = Matrix.of fun i j : Fin 2 ↦
      match i, j with | 0, 0 => -1 | 0, 1 => 6 | 1, 0 => 0 | 1, 1 => -1 := by
  ext i j; revert i j
  simp only [Fin.forall_fin_two, threeStageOscillatorMatrix_00, threeStageOscillatorMatrix_01,
    threeStageOscillatorMatrix_10, threeStageOscillatorMatrix_11, Matrix.of_apply,
    threeStageOscA_def, threeStageOscB_def, threeStageOscC_def]; norm_num

/-- Uniform orbit boundedness across `(0, threeStageStabilityLimit b)` for `b ∈ (0, 1 / 4)`. -/
theorem threeStageOscillatorMatrix_hyperbola_pow_bounded_of_lt_limit {b h : ℝ}
    (hb₀ : 0 < b) (hb₄ : b < 1 / 4) (hh₀ : 0 < h) (hh₁ : h < threeStageStabilityLimit b)
    (v : Fin 2 → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ I : ℕ, ‖threeStageOscillatorMatrix h (threeStageHyperbolaA b) b ^ I *ᵥ v‖ ≤ C := by
  by_cases hres : h = Real.sqrt (8 * (1 - 3 * b)) / (1 - 2 * b)
  · rw [hres]; exact threeStageOscillatorMatrix_hyperbola_resonance_pow_bounded (by linarith) v
  · by_cases h27 : b = 1 / 6 ∧ h = 3 * Real.sqrt 3
    · rcases h27 with ⟨rfl, rfl⟩; refine ⟨‖v‖, norm_nonneg v, fun I ↦ ?_⟩
      rw [threeStageHyperbolaA_sixth, threeStageOscillatorMatrix_vv3_three_sqrt_three, one_pow,
        Matrix.one_mulVec]
    · exact threeStageOscillatorMatrix_pow_bounded
        ((threeStageHyperbolaDenom_pos_of_lt_limit hb₀ hb₄ hh₀ hh₁
          fun h16 hh27 ↦ h27 ⟨h16, hh27⟩).2 hres) v

/-- Exponential instability whenever `1 < |threeStageOscA h a b|`. -/
theorem threeStageOscillatorMatrix_unbounded_of_one_lt_abs_A {h a b : ℝ}
    (hA : 1 < |threeStageOscA h a b|) :
    ∃ v : Fin 2 → ℝ, ∀ R : ℝ, ∃ I : ℕ, R < ‖threeStageOscillatorMatrix h a b ^ I *ᵥ v‖ := by
  have h1 := one_sub_threeStageOscA_sq h a b
  have hlt : 1 < threeStageOscA h a b ^ 2 := by
    have : (1 : ℝ) ^ 2 < |threeStageOscA h a b| ^ 2 := sq_lt_sq' (by linarith) hA
    rwa [one_pow, sq_abs] at this
  have hB_ne : threeStageOscB h a b ≠ 0 := fun hB ↦ by
    nlinarith [show threeStageOscB h a b * threeStageOscC h a b = 0 by rw [hB, zero_mul]]
  have hrad : 0 < threeStageOscA h a b ^ 2 - 1 := by linarith
  set A := threeStageOscA h a b; set B := threeStageOscB h a b; set C := threeStageOscC h a b
  set sgn : ℝ := if 0 ≤ A then 1 else -1; set ev : ℝ := A + sgn * Real.sqrt (A ^ 2 - 1)
  have hsgn_sq : sgn ^ 2 = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  have hev_gt : 1 < |ev| := by
    have hsqrt : 0 < Real.sqrt (A ^ 2 - 1) := Real.sqrt_pos.mpr hrad
    dsimp [ev, sgn]; split_ifs with hA0
    · rw [abs_of_pos (by nlinarith)]; nlinarith
    · push Not at hA0; rw [abs_of_neg (by nlinarith)]; nlinarith
  set v : Fin 2 → ℝ := ![B, ev - A]
  have hv_eig : ∀ I : ℕ, threeStageOscillatorMatrix h a b ^ I *ᵥ v = ev ^ I • v := fun I ↦ by
    induction I with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, pow_succ, mul_smul]; congr 1
      have hsq_id : (ev - A) ^ 2 = B * C := by
        have h1' : (ev - A) ^ 2 = sgn ^ 2 * (A ^ 2 - 1) := by
          dsimp [ev]; rw [add_sub_cancel_left, mul_pow, Real.sq_sqrt hrad.le]
        rw [hsgn_sq, one_mul] at h1'; linarith [h1]
      funext i; revert i
      simp only [Fin.forall_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        threeStageOscillatorMatrix_00, threeStageOscillatorMatrix_01,
        threeStageOscillatorMatrix_10, threeStageOscillatorMatrix_11, v, Matrix.cons_val_zero,
        Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
      exact ⟨by change A * B + B * (ev - A) = ev * B; ring,
        by change C * B + A * (ev - A) = ev * (ev - A); nlinarith [hsq_id]⟩
  refine ⟨v, fun R ↦ ?_⟩
  obtain ⟨I, hI⟩ := pow_unbounded_of_one_lt (R / |B|) hev_gt
  refine ⟨I, ?_⟩; rw [hv_eig I, norm_smul, Real.norm_eq_abs, abs_pow]
  have hBv : |B| ≤ ‖v‖ := by
    simpa only [v, Matrix.cons_val_zero, Real.norm_eq_abs] using norm_le_pi_norm v 0
  exact lt_of_lt_of_le ((div_lt_iff₀ (abs_pos.mpr hB_ne)).mp hI)
    (mul_le_mul_of_nonneg_left hBv (pow_nonneg (abs_nonneg _) _))

private lemma jordan3_pow {h a b : ℝ} (hBC : threeStageOscB h a b * threeStageOscC h a b = 0)
    (I : ℕ) : threeStageOscillatorMatrix h a b ^ I = Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | 0, 0 => threeStageOscA h a b ^ I
      | 0, 1 => (I : ℝ) * threeStageOscA h a b ^ (I - 1) * threeStageOscB h a b
      | 1, 0 => (I : ℝ) * threeStageOscA h a b ^ (I - 1) * threeStageOscC h a b
      | 1, 1 => threeStageOscA h a b ^ I := by
  induction I with
  | zero => ext i j; revert i j; simp [Fin.forall_fin_two]
  | succ k ih =>
    rw [pow_succ, ih]; ext i j; revert i j
    simp only [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      threeStageOscillatorMatrix_00, threeStageOscillatorMatrix_01,
      threeStageOscillatorMatrix_10, threeStageOscillatorMatrix_11]
    have hstep (c : ℝ) : threeStageOscA h a b ^ k * c +
        (k : ℝ) * threeStageOscA h a b ^ (k - 1) * c * threeStageOscA h a b =
        ((k + 1 : ℕ) : ℝ) * threeStageOscA h a b ^ k * c := by
      cases k with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel, Nat.cast_succ]; rw [pow_succ (threeStageOscA h a b) m]; ring
    have h10 : (k : ℝ) * threeStageOscA h a b ^ (k - 1) * threeStageOscC h a b *
        threeStageOscA h a b + threeStageOscA h a b ^ k * threeStageOscC h a b =
        ((k + 1 : ℕ) : ℝ) * threeStageOscA h a b ^ (k + 1 - 1) * threeStageOscC h a b := by
      rw [add_comm]; exact hstep _
    exact ⟨⟨by linear_combination (k : ℝ) * threeStageOscA h a b ^ (k - 1) * hBC -
        pow_succ (threeStageOscA h a b) k, hstep _⟩,
      ⟨h10, by linear_combination (k : ℝ) * threeStageOscA h a b ^ (k - 1) * hBC -
        pow_succ (threeStageOscA h a b) k⟩⟩

private lemma threeStageOscillatorMatrix_unbounded_of_sq_eq_one {h a b : ℝ}
    (hA_sq : threeStageOscA h a b ^ 2 = 1)
    (hBC : threeStageOscB h a b ≠ 0 ∨ threeStageOscC h a b ≠ 0) :
    ∃ v : Fin 2 → ℝ, ∀ R : ℝ, ∃ I : ℕ, R < ‖threeStageOscillatorMatrix h a b ^ I *ᵥ v‖ := by
  have hBC_zero : threeStageOscB h a b * threeStageOscC h a b = 0 := by
    linarith [one_sub_threeStageOscA_sq h a b]
  have hunb (v : Fin 2 → ℝ) (i : Fin 2) (c : ℝ) (hc : c ≠ 0)
      (hle : ∀ I : ℕ, |((I + 1 : ℕ) : ℝ) * threeStageOscA h a b ^ I * c| ≤
        ‖(threeStageOscillatorMatrix h a b ^ (I + 1) *ᵥ v) i‖) (R : ℝ) :
      ∃ I : ℕ, R < ‖threeStageOscillatorMatrix h a b ^ I *ᵥ v‖ := by
    obtain ⟨I, hI⟩ := exists_nat_gt (R / |c|)
    have hA_abs : |threeStageOscA h a b ^ I| = 1 := by
      rw [abs_pow]; rcases sq_eq_one_iff.mp hA_sq with h1 | h1 <;> simp [h1]
    have hval :
        |((I + 1 : ℕ) : ℝ) * threeStageOscA h a b ^ I * c| = ((I + 1 : ℕ) : ℝ) * |c| := by
      rw [abs_mul, abs_mul, hA_abs, mul_one, abs_of_nonneg (Nat.cast_nonneg _)]
    have hI1 : R / |c| < ((I + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hR := (div_lt_iff₀ (abs_pos.mpr hc)).mp hI1
    exact ⟨I + 1, by
      have hle' := (hle I).trans
        (norm_le_pi_norm (threeStageOscillatorMatrix h a b ^ (I + 1) *ᵥ v) i)
      linarith⟩
  rcases hBC with hB_ne | hC_ne
  · refine ⟨![0, 1], hunb ![0, 1] 0 _ hB_ne fun I ↦ ?_⟩
    rw [jordan3_pow hBC_zero (I + 1)]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · refine ⟨![1, 0], hunb ![1, 0] 1 _ hC_ne fun I ↦ ?_⟩
    rw [jordan3_pow hBC_zero (I + 1)]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- At `h = 6`, `b = 1 / 6`, the VV3 propagator `[[-1, 6], [0, -1]]` has Jordan-block blowup. -/
theorem threeStageOscillatorMatrix_vv3_six_unbounded :
    ∃ v : Fin 2 → ℝ, ∀ R : ℝ, ∃ I : ℕ,
      R < ‖threeStageOscillatorMatrix 6 (1 / 3) (1 / 6) ^ I *ᵥ v‖ :=
  threeStageOscillatorMatrix_unbounded_of_sq_eq_one
    (by rw [threeStageOscA_def]; norm_num) (Or.inl (by rw [threeStageOscB_def]; norm_num))

private lemma threeStageHyperbolaDenom_stabilityLimit {b : ℝ} (hb₀ : 0 < b) (hb₄ : b < 1 / 4) :
    threeStageHyperbolaDenom (threeStageStabilityLimit b) b = 0 := by
  by_cases h16 : b = 1 / 6
  · subst h16; rw [threeStageStabilityLimit_vv3, threeStageHyperbolaDenom_vv3]; norm_num
  · rw [threeStageHyperbolaDenom_apply]; by_cases hle : b ≤ 1 / 6
    · have hden3 : 0 < (1 / 4 - b) * (1 / 2 - b) ^ 2 :=
        mul_pos (by linarith) (sq_pos_of_ne_zero (by linarith))
      rw [show -9 * b ^ 2 + 6 * b -
          threeStageStabilityLimit b ^ 2 * (b ^ 3 - 5 / 4 * b ^ 2 + b / 2 - 1 / 16) - 1 = 0 by
        rw [limit_left_sq hb₄ h16 hle,
          show b ^ 3 - 5 / 4 * b ^ 2 + b / 2 - 1 / 16 = -((1 / 4 - b) * (1 / 2 - b) ^ 2) by ring,
          mul_neg, div_mul_cancel₀ _ hden3.ne']; ring, mul_zero]
    · have hden2 : 0 < b * (b - 1 / 2) ^ 2 := mul_pos hb₀ (sq_pos_of_ne_zero (by linarith))
      rw [show 1 - 3 * b - b * threeStageStabilityLimit b ^ 2 * (b - 1 / 2) ^ 2 = 0 by
        rw [limit_right_sq hb₀ hb₄ h16 hle,
          show b * ((1 - 3 * b) / (b * (b - 1 / 2) ^ 2)) * (b - 1 / 2) ^ 2 =
            (1 - 3 * b) * ((b * (b - 1 / 2) ^ 2) / (b * (b - 1 / 2) ^ 2)) by ring,
          div_self hden2.ne']; ring, mul_zero, zero_mul]

/-- Sharpness at the upper endpoint: for `b ∈ (0, 1 / 4)` at `h = threeStageStabilityLimit b`, the
three-stage propagator exhibits linear Jordan-block blowup. -/
theorem threeStageOscillatorMatrix_hyperbola_stabilityLimit_unbounded {b : ℝ}
    (hb₀ : 0 < b) (hb₄ : b < 1 / 4) :
    ∃ v : Fin 2 → ℝ, ∀ R : ℝ, ∃ I : ℕ,
      R < ‖threeStageOscillatorMatrix (threeStageStabilityLimit b)
        (threeStageHyperbolaA b) b ^ I *ᵥ v‖ := by
  by_cases h16 : b = 1 / 6
  · subst h16; rw [threeStageStabilityLimit_vv3, threeStageHyperbolaA_sixth]
    exact threeStageOscillatorMatrix_vv3_six_unbounded
  · set L := threeStageStabilityLimit b
    have hL_pos : 0 < L := threeStageStabilityLimit_pos hb₀ hb₄
    have hb13 : b ≠ 1 / 3 := by linarith
    have hA_sq : threeStageOscA L (threeStageHyperbolaA b) b ^ 2 = 1 := by
      have h1 := (one_sub_threeStageOscA_hyperbola_sq hb13 L).2
      rw [threeStageHyperbolaDenom_stabilityLimit hb₀ hb₄, mul_zero, zero_div] at h1; linarith
    have h12 : 0 < 1 - 2 * b := by linarith
    have h13 : 0 < 1 - 3 * b := by linarith
    have h14 : 0 < 1 / 4 - b := by linarith
    have h12' : 0 < 1 / 2 - b := by linarith
    have hden3_ne : 8 * (3 * b - 1) ^ 3 ≠ 0 :=
      mul_ne_zero (by norm_num) (pow_ne_zero 3 (by linarith))
    refine threeStageOscillatorMatrix_unbounded_of_sq_eq_one hA_sq ?_
    have hsq_contra {num den p q : ℝ} (hden : 0 < den) (hL_sq : L ^ 2 = num / den)
        (hmul : p * L ^ 2 = q) (hdiff : 0 < q * den - p * num) : False := by
      rw [hL_sq, ← mul_div_assoc, div_eq_iff hden.ne'] at hmul; linarith
    by_cases hle : b ≤ 1 / 6
    · have hden3 : 0 < (1 / 4 - b) * (1 / 2 - b) ^ 2 := mul_pos h14 (sq_pos_of_ne_zero h12'.ne')
      have hL_sq := limit_left_sq hb₄ h16 hle
      have hres_ne : (4 * b ^ 2 - 4 * b + 1) * L ^ 2 + 24 * b - 8 ≠ 0 := fun h0 ↦
        hsq_contra hden3 hL_sq
          (by linear_combination -h0 : -(1 - 2 * b) ^ 2 * L ^ 2 = -8 * (1 - 3 * b))
          (by have := mul_pos h13 (pow_pos h12 3); nlinarith)
      have hf1_ne : 3 * b - b * L ^ 2 * (b - 1 / 4) - 1 ≠ 0 := fun h0 ↦
        hsq_contra hden3 hL_sq
          (by linear_combination h0 : b * (1 / 4 - b) * L ^ 2 = 1 - 3 * b)
          (by have := mul_pos (mul_pos h13 h14) (sq_pos_of_ne_zero (by linarith : b - 1 / 4 ≠ 0))
              nlinarith)
      have hf2_ne : 1 - 3 * b - b * L ^ 2 * (b - 1 / 2) ^ 2 ≠ 0 := fun h0 ↦
        hsq_contra hden3 hL_sq
          (by linear_combination -h0 : b * (1 / 2 - b) ^ 2 * L ^ 2 = 1 - 3 * b)
          (by have := mul_pos (mul_pos h13 (pow_pos h12' 3))
                (by linarith [lt_of_le_of_ne hle h16] : 0 < 1 - 6 * b); nlinarith)
      refine Or.inr ?_; rw [threeStageOscC_hyperbola_factored hb13 L]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hL_pos.ne' hres_ne) hf1_ne)
        hf2_ne) hden3_ne
    · have hden2 : 0 < b * (b - 1 / 2) ^ 2 := mul_pos hb₀ (sq_pos_of_ne_zero (by linarith))
      have hL_sq := limit_right_sq hb₀ hb₄ h16 hle
      have hres_ne : (4 * b ^ 2 - 4 * b + 1) * L ^ 2 + 24 * b - 8 ≠ 0 := fun h0 ↦
        hsq_contra hden2 hL_sq
          (by linear_combination -h0 : -(1 - 2 * b) ^ 2 * L ^ 2 = -8 * (1 - 3 * b))
          (by have := mul_pos h13 (pow_pos h12 3); nlinarith)
      have hf3_ne : -9 * b ^ 2 + 6 * b -
          L ^ 2 * (b ^ 3 - 5 / 4 * b ^ 2 + b / 2 - 1 / 16) - 1 ≠ 0 := fun h0 ↦
        hsq_contra hden2 hL_sq
          (by linear_combination h0 : (1 / 4 - b) * (b - 1 / 2) ^ 2 * L ^ 2 = (1 - 3 * b) ^ 2)
          (by have := mul_pos (mul_pos h13 (pow_pos h12' 3))
                (by linarith [lt_of_not_ge hle] : 0 < 6 * b - 1); nlinarith)
      refine Or.inl ?_; rw [threeStageOscB_hyperbola_factored hb13 L]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hL_pos.ne') hres_ne)
        hf3_ne) hden3_ne

/-- At `h = threeStageStabilityLimit b` (`b ∈ (0, 1 / 4)`), `bcssRho3` evaluates to `⊤`. -/
theorem bcssRho3_eq_top_at_stabilityLimit {b : ℝ} (hb₀ : 0 < b) (hb₄ : b < 1 / 4) :
    bcssRho3 (threeStageStabilityLimit b) b = ⊤ := by
  by_cases h16 : b = 1 / 6
  · subst h16; rw [threeStageStabilityLimit_vv3, bcssRho3_apply]
    simp only [↓reduceIte, show ¬((6 : ℝ) ^ 2 < 36) by norm_num]
  · have hnot : ¬(0 < threeStageHyperbolaDenom (threeStageStabilityLimit b) b) := by
      rw [threeStageHyperbolaDenom_stabilityLimit hb₀ hb₄]; exact lt_irrefl 0
    simp only [bcssRho3_apply, h16, bcssRho3Raw_apply, hnot, ↓reduceIte]

/-- Continuity of `bcssRho3Real · b` on `[0, threeStageStabilityLimit b)` for `b ∈ (0, 1 / 4)`. -/
theorem continuousOn_bcssRho3Real_Ico_limit {b : ℝ} (hb₀ : 0 < b) (hb₄ : b < 1 / 4) :
    ContinuousOn (fun h ↦ bcssRho3Real h b) (Set.Ico 0 (threeStageStabilityLimit b)) := by
  by_cases h16 : b = 1 / 6
  · subst h16; rw [threeStageStabilityLimit_vv3]
    refine ContinuousOn.congr (ContinuousOn.div (by fun_prop) (by fun_prop) fun h hh ↦
      by nlinarith [hh.1, hh.2]) fun h hh ↦ bcssRho3Real_vv3_eq (by nlinarith [hh.1, hh.2])
  · have hpos_den : ∀ h ∈ Set.Ico 0 (threeStageStabilityLimit b),
        0 < threeStageHyperbolaDenom h b := fun h hh ↦ by
      rcases eq_or_lt_of_le hh.1 with rfl | hpos
      · rw [threeStageHyperbolaDenom_apply, show
          (3 * b - b * 0 ^ 2 * (b - 1 / 4) - 1) * (1 - 3 * b - b * 0 ^ 2 * (b - 1 / 2) ^ 2) *
            (-9 * b ^ 2 + 6 * b - 0 ^ 2 * (b ^ 3 - 5 / 4 * b ^ 2 + b / 2 - 1 / 16) - 1) =
          (3 * b - 1) ^ 4 by ring]
        exact even_iff_two_dvd.mpr ⟨2, rfl⟩ |>.pow_pos (by linarith)
      · exact (threeStageHyperbolaDenom_pos_of_lt_limit hb₀ hb₄ hpos hh.2 (absurd · h16)).1
    have hcont_num : Continuous fun h : ℝ ↦ h ^ 4 * threeStageHyperbolaNumPoly h b ^ 2 := by
      simp_rw [threeStageHyperbolaNumPoly_apply]; fun_prop
    have hcont_den : Continuous fun h : ℝ ↦ 2 * threeStageHyperbolaDenom h b := by
      simp_rw [threeStageHyperbolaDenom_apply]; fun_prop
    refine ContinuousOn.congr
      (ContinuousOn.div hcont_num.continuousOn hcont_den.continuousOn fun h hh ↦
        (mul_pos (by norm_num) (hpos_den h hh)).ne')
      fun h hh ↦ by simp only [Pi.div_apply, bcssRho3Real_apply, h16, hpos_den h hh, ↓reduceIte]

end StabilityInterval

section ExpectationAndWitness

/-- **Exact BCSS Energy-Error Identity for Three-Stage Hyperbola Splitting**:
`E[Δ] = sin^2(I * arccos (A_h(a(b), b))) * bcssRho3Real h b`. -/
theorem integral_harmonicEnergyError_threeStage_eq {μ : Measure (ℝ × ℝ)}
    (hx2 : Integrable (fun z : ℝ × ℝ ↦ z.1 ^ 2) μ) (hy2 : Integrable (fun z : ℝ × ℝ ↦ z.2 ^ 2) μ)
    (hxy : Integrable (fun z : ℝ × ℝ ↦ z.1 * z.2) μ)
    (hx2_eq : ∫ z : ℝ × ℝ, z.1 ^ 2 ∂μ = 1) (hy2_eq : ∫ z : ℝ × ℝ, z.2 ^ 2 ∂μ = 1)
    (hxy_eq : ∫ z : ℝ × ℝ, z.1 * z.2 ∂μ = 0)
    {b h : ℝ} (hb₀ : 0 < b) (hb₄ : b < 1 / 4)
    (hh₀ : 0 < h) (hh₁ : h < threeStageStabilityLimit b) (I : ℕ) :
    ∫ z : ℝ × ℝ,
        harmonicEnergyError (threeStageOscillatorMatrix h (threeStageHyperbolaA b) b ^ I) z ∂μ =
      Real.sin ((I : ℝ) * Real.arccos (threeStageOscA h (threeStageHyperbolaA b) b)) ^ 2 *
        bcssRho3Real h b := by
  by_cases hres : h = Real.sqrt (8 * (1 - 3 * b)) / (1 - 2 * b)
  · rw [hres]
    have hpow : threeStageOscillatorMatrix (Real.sqrt (8 * (1 - 3 * b)) / (1 - 2 * b))
        (threeStageHyperbolaA b) b ^ I = ((-1 : ℝ) ^ I) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [threeStageOscillatorMatrix_hyperbola_resonance (by linarith : b < 1 / 3),
        ← neg_one_smul ℝ (1 : Matrix (Fin 2) (Fin 2) ℝ), smul_pow, one_pow]
    have hΔ0 (z : ℝ × ℝ) : harmonicEnergyError (threeStageOscillatorMatrix
        (Real.sqrt (8 * (1 - 3 * b)) / (1 - 2 * b)) (threeStageHyperbolaA b) b ^ I) z = 0 := by
      rw [harmonicEnergyError_def, hpow, Matrix.smul_mulVec, Matrix.one_mulVec]
      have hs : ((-1 : ℝ) ^ I) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination (z.1 ^ 2 + z.2 ^ 2) * hs / 2
    simp_rw [hΔ0, integral_zero, threeStageOscA_hyperbola_resonance (by linarith : b < 1 / 3),
      Real.arccos_neg_one, Real.sin_nat_mul_pi, zero_pow (by norm_num : 2 ≠ 0), zero_mul]
  · by_cases h27 : b = 1 / 6 ∧ h = 3 * Real.sqrt 3
    · rcases h27 with ⟨rfl, rfl⟩
      rw [threeStageHyperbolaA_sixth, threeStageOscillatorMatrix_vv3_three_sqrt_three, one_pow]
      have hA1 : threeStageOscA (3 * Real.sqrt 3) (1 / 3) (1 / 6) = 1 := by
        simpa [threeStageOscillatorMatrix_00] using
          congrFun (congrFun threeStageOscillatorMatrix_vv3_three_sqrt_three 0) 0
      simp_rw [harmonicEnergyError_one, integral_zero, hA1, Real.arccos_one, mul_zero,
        Real.sin_zero, zero_pow (by norm_num : 2 ≠ 0), zero_mul]
    · obtain ⟨hden, hA⟩ := threeStageHyperbolaDenom_pos_of_lt_limit hb₀ hb₄ hh₀ hh₁
        fun h16 hh27 ↦ h27 ⟨h16, hh27⟩
      have hA_lt := hA hres; have hA1 := abs_lt.mp hA_lt
      set A := threeStageOscA h (threeStageHyperbolaA b) b
      set B := threeStageOscB h (threeStageHyperbolaA b) b
      set C := threeStageOscC h (threeStageHyperbolaA b) b; set θ := Real.arccos A
      have hsin_sq : Real.sin θ ^ 2 = -(B * C) := by
        nlinarith [one_sub_threeStageOscA_sq h (threeStageHyperbolaA b) b,
          Real.sin_sq_add_cos_sq θ, Real.cos_arccos hA1.1.le hA1.2.le]
      have hsin_ne : Real.sin θ ≠ 0 :=
        (Real.sin_pos_of_pos_of_lt_pi (Real.arccos_pos.mpr hA1.2)
          (Real.arccos_lt_pi.mpr hA1.1)).ne'
      set α := B / Real.sin θ; set β := C / Real.sin θ
      have hBC_ne : B * C ≠ 0 := fun h0 ↦ pow_ne_zero 2 hsin_ne (by rw [hsin_sq, h0, neg_zero])
      have hαβ : α * β = -1 := by
        dsimp [α, β]; rw [div_mul_div_comm, ← sq, hsin_sq, div_neg, div_self hBC_ne]
      rw [integral_harmonicEnergyError_eq_trace hx2 hy2 hxy hx2_eq hy2_eq hxy_eq,
        threeStageOscillatorMatrix_pow_of_abs_lt_one hA_lt I]
      simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.of_apply]
      have htr : ((Real.cos ((I : ℝ) * θ) * Real.cos ((I : ℝ) * θ) +
          (β * Real.sin ((I : ℝ) * θ)) * (β * Real.sin ((I : ℝ) * θ))) +
          (α * Real.sin ((I : ℝ) * θ) * (α * Real.sin ((I : ℝ) * θ)) +
          Real.cos ((I : ℝ) * θ) * Real.cos ((I : ℝ) * θ)) - 2) / 2 =
          Real.sin ((I : ℝ) * θ) ^ 2 * ((α + β) ^ 2 / 2) := by
        linear_combination -(Real.sin_sq_add_cos_sq ((I : ℝ) * θ)).symm -
          Real.sin ((I : ℝ) * θ) ^ 2 * hαβ
      have hb13 : b ≠ 1 / 3 := by linarith
      have hfac_ne : (4 * b ^ 2 - 4 * b + 1) * h ^ 2 + 24 * b - 8 ≠ 0 := fun h0 ↦ by
        have h1 := (one_sub_threeStageOscA_hyperbola_sq hb13 h).2
        rw [h0, zero_pow two_ne_zero, mul_zero, zero_mul, zero_div] at h1
        rcases sq_eq_one_iff.mp (by dsimp [A]; linarith : A ^ 2 = 1) with h1' | h1' <;>
          · rw [h1'] at hA_lt; norm_num at hA_lt
      rw [htr, ← bcssRho3Real_eq_div hb13 hh₀.ne' hden hfac_ne]; congr 1; dsimp [α, β]
      rw [← add_div, div_pow, hsin_sq, one_sub_threeStageOscA_sq h (threeStageHyperbolaA b) b]
      ring

/-- **BCSS Energy-Error Inequality for Three-Stage Hyperbola Splitting**:
$0 \le \mathbb{E}[\Delta] \le \rho_{3,\mathbb{R}}(h, b)$ for $b \in (0, 1 / 4)$ and
$0 < h < \mathrm{stab}_3(b)$. -/
theorem integral_harmonicEnergyError_threeStage_le {μ : Measure (ℝ × ℝ)}
    (hx2 : Integrable (fun z : ℝ × ℝ ↦ z.1 ^ 2) μ) (hy2 : Integrable (fun z : ℝ × ℝ ↦ z.2 ^ 2) μ)
    (hxy : Integrable (fun z : ℝ × ℝ ↦ z.1 * z.2) μ)
    (hx2_eq : ∫ z : ℝ × ℝ, z.1 ^ 2 ∂μ = 1) (hy2_eq : ∫ z : ℝ × ℝ, z.2 ^ 2 ∂μ = 1)
    (hxy_eq : ∫ z : ℝ × ℝ, z.1 * z.2 ∂μ = 0)
    {b h : ℝ} (hb₀ : 0 < b) (hb₄ : b < 1 / 4)
    (hh₀ : 0 < h) (hh₁ : h < threeStageStabilityLimit b) (I : ℕ) :
    0 ≤ ∫ z : ℝ × ℝ,
        harmonicEnergyError (threeStageOscillatorMatrix h (threeStageHyperbolaA b) b ^ I) z ∂μ ∧
      ∫ z : ℝ × ℝ,
        harmonicEnergyError (threeStageOscillatorMatrix h (threeStageHyperbolaA b) b ^ I) z ∂μ ≤
        bcssRho3Real h b := by
  rw [integral_harmonicEnergyError_threeStage_eq hx2 hy2 hxy hx2_eq hy2_eq hxy_eq hb₀ hb₄ hh₀ hh₁ I]
  have hrho : 0 ≤ bcssRho3Real h b := bcssRho3Real_nonneg h b
  set φ := (I : ℝ) * Real.arccos (threeStageOscA h (threeStageHyperbolaA b) b)
  exact ⟨mul_nonneg (sq_nonneg _) hrho, mul_le_of_le_one_left hrho
    (by linarith [Real.sin_sq_add_cos_sq φ, sq_nonneg (Real.cos φ)])⟩

/-- **BCSS Lower Bound on HMC Metropolis Acceptance Probability for Three-Stage Splitting**. -/
theorem hmcAcceptanceFactor_bcssRho3Real_le_integral {b h : ℝ} (hb₀ : 0 < b) (hb₄ : b < 1 / 4)
    (hh₀ : 0 < h) (hh₁ : h < threeStageStabilityLimit b) (I : ℕ) :
    hmcAcceptanceFactor (bcssRho3Real h b) ≤
      ∫ z : ℝ × ℝ, min 1 (Real.exp (-harmonicEnergyError
        (threeStageOscillatorMatrix h (threeStageHyperbolaA b) b ^ I) z))
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  obtain ⟨hx2, hy2, hxy, hx2_eq, hy2_eq, hxy_eq⟩ := integrable_prod_gaussianReal_moments
  have hdet : (threeStageOscillatorMatrix h (threeStageHyperbolaA b) b ^ I).det = 1 := by
    rw [Matrix.det_pow, det_threeStageOscillatorMatrix, one_pow]
  have hle := integral_harmonicEnergyError_threeStage_le hx2 hy2 hxy hx2_eq hy2_eq hxy_eq
    hb₀ hb₄ hh₀ hh₁ I
  rw [integral_hmcAccept_symplectic_eq hdet,
    ← integral_harmonicEnergyError_eq_trace hx2 hy2 hxy hx2_eq hy2_eq hxy_eq]
  exact strictAntiOn_hmcAcceptanceFactor.antitoneOn hle.1 (bcssRho3Real_nonneg h b) hle.2

/-- **Instability Separation Witness between ME3 and VV3** at $h = 5$. -/
theorem exists_threeStage_stability_separation_witness :
    threeStageHyperbolaDenom 5 (108991 / 1000000) < 0 ∧
    (∃ v : Fin 2 → ℝ, ∀ R : ℝ, ∃ I : ℕ,
      R < ‖threeStageOscillatorMatrix 5 (threeStageHyperbolaA (108991 / 1000000))
        (108991 / 1000000) ^ I *ᵥ v‖) ∧
    (∀ v : Fin 2 → ℝ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ I : ℕ, ‖threeStageOscillatorMatrix 5 (threeStageHyperbolaA (1 / 6)) (1 / 6) ^ I *ᵥ v‖ ≤
        C) := by
  refine ⟨by rw [threeStageHyperbolaDenom_apply]; norm_num, ?_, ?_⟩
  · refine threeStageOscillatorMatrix_unbounded_of_one_lt_abs_A ?_
    rw [threeStageOscA_def, threeStageHyperbolaA_def]; norm_num
  · exact threeStageOscillatorMatrix_hyperbola_pow_bounded_of_lt_limit
      (by norm_num) (by norm_num) (by norm_num) (by rw [threeStageStabilityLimit_vv3]; norm_num)

end ExpectationAndWitness

end NumericalAnalysis
