module

public import PaperLib.Analysis.FunctionalSpaces.GagliardoNirenberg
public import PaperLib.InformationTheory.Renyi.Differential

/-!
# Barenblatt Profiles, Savaré–Toscani Concavity, and Del Pino–Dolbeault Equivalences

Stationary and self-similar Barenblatt profiles `barenblattProfile` and `barenblattSolution` on
finite-dimensional real inner product spaces `E`, their pressure gradients, $p$-Fisher
information, $p$-Cramér–Rao equality, and generalized De Bruijn identity, power-convexity tangent
inequalities and unconditional Rényi–variance optimality, the Savaré–Toscani Bochner–Hessian
quadratic form with `n ≥ 3` sharpness counterexamples, and Del Pino–Dolbeault Gagliardo–Nirenberg
equivalences.

## Main declarations

- Parameters & solutions: `barenblattMu`, `barenblattLambda`, `barenblattProfile`,
  `barenblattSolution`, `continuous_barenblattProfile`, `densityFirstMoment_barenblattProfile`,
  `exists_hasFiniteSecondMoment_barenblattProfile`, `renyiEntropyPower_barenblattSolution`,
  `hasDerivAt_renyiEntropyPower_barenblattSolution`,
  `hasDerivAt_deriv_renyiEntropyPower_barenblattSolution`.
- Pressure gradient, $p$-Fisher, $p$-Cramér–Rao & De Bruijn:
  `hasFDerivAt_barenblattProfile_rpow_sub_one`, `fderiv_barenblattProfile_rpow_sub_one`,
  `hasFDerivAt_barenblattProfile_rpow`, `fderiv_barenblattProfile_rpow`,
  `pFisherNumerator_barenblattProfile`, `setIntegral_fderiv_barenblattProfile_rpow_apply`,
  `densitySecondMoment_barenblattProfile_eq_of_ibp`, `pFisherInfo_barenblattProfile`,
  `p_cramerRao_barenblattProfile_eq`, `p_cramerRao_exp_renyiDiffEntropy_barenblattProfile_eq`,
  `pFisherInfo_barenblattSolution`, `hasDerivAt_renyiDiffEntropy_barenblattSolution`,
  `hasDerivAt_densitySecondMoment_barenblattSolution`, `barenblattIsoperimetricConst`,
  `renyiEntropyPower_mul_pFisherInfo_barenblattSolution`.
- Optimality & Bochner–Hessian: `rpow_sub_rpow_ge_tangent`,
  `renyiVarianceFunctional_le_barenblattProfile`,
  `renyiEntropyPower_div_secondMoment_rpow_le_barenblattProfile`, `bochner_hessian_trace_decomp`,
  `savareToscani_trace_coeff_nonneg_iff`, `bochner_hessian_quad_nonneg`,
  `exists_gt_criticalVarianceExponent_neg_bochner_hessian_quad`.
- Del Pino–Dolbeault & Gagliardo–Nirenberg: `delPinoDolbeaultDensity`,
  `isProbabilityDensity_delPinoDolbeaultDensity`, `delPinoDolbeaultDensity_rpow_sub_half`,
  `integral_delPinoDolbeaultDensity_rpow`, `pFisherNumerator_delPinoDolbeaultDensity`,
  `delPinoDolbeaultGNConst`, `pFisherNumerator_delPinoDolbeault_iff_gagliardoNirenberg_sub`,
  `pFisherNumerator_delPinoDolbeault_iff_gagliardoNirenberg_super`.
-/

@[expose] public section
open Filter MeasureTheory Real Set
open scoped Pointwise RealInnerProductSpace Topology
noncomputable section
namespace InformationTheory

section BarenblattParametersAndSolutions
/-- Barenblatt self-similar scaling parameter `μ(n, p) = 2 + n * (p - 1)`. -/
def barenblattMu (n : ℕ) (p : ℝ) : ℝ := 2 + (n : ℝ) * (p - 1)

theorem barenblattMu_def (n : ℕ) (p : ℝ) : barenblattMu n p = 2 + (n : ℝ) * (p - 1) := rfl

@[simp, grind =] theorem barenblattMu_one (n : ℕ) : barenblattMu n 1 = 2 := by
  simp [barenblattMu_def]

/-- For `n ≥ 1`, `0 < barenblattMu n p` iff `criticalMassExponent n < p`. -/
theorem barenblattMu_pos_iff {n : ℕ} {p : ℝ} (hn : 1 ≤ n) :
    0 < barenblattMu n p ↔ criticalMassExponent n < p := by
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [criticalMassExponent_lt_iff hn, barenblattMu_def,
    show 2 + (n : ℝ) * (p - 1) = (n : ℝ) * (2 / (n : ℝ) + p - 1) by field_simp [hn0.ne']; ring,
    mul_pos_iff_of_pos_left hn0]

/-- Above `criticalVarianceExponent n`, `barenblattMu n p` is strictly positive for all `n`. -/
theorem barenblattMu_pos_of_gt_criticalVarianceExponent {n : ℕ} {p : ℝ}
    (hp : criticalVarianceExponent n < p) : 0 < barenblattMu n p := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [barenblattMu_def]
  · exact (barenblattMu_pos_iff hn).mpr
      ((criticalMassExponent_lt_criticalVarianceExponent hn).trans hp)

/-- Barenblatt quadratic coefficient `(p - 1) / (2 * μ(n, p) * p)`, guarded to `0` when
`μ(n, p) = 0` or `p = 0`. -/
def barenblattLambda (n : ℕ) (p : ℝ) : ℝ :=
  if barenblattMu n p = 0 ∨ p = 0 then 0 else (p - 1) / (2 * barenblattMu n p * p)

theorem barenblattLambda_def (n : ℕ) (p : ℝ) : barenblattLambda n p =
    if barenblattMu n p = 0 ∨ p = 0 then 0 else (p - 1) / (2 * barenblattMu n p * p) := rfl

theorem barenblattLambda_of_ne {n : ℕ} {p : ℝ} (hmu : barenblattMu n p ≠ 0) (hp : p ≠ 0) :
    barenblattLambda n p = (p - 1) / (2 * barenblattMu n p * p) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_or.mpr ⟨hmu, hp⟩)

@[simp, grind =] theorem barenblattLambda_one (n : ℕ) : barenblattLambda n 1 = 0 := by
  rw [barenblattLambda_def]; split_ifs <;> simp_all

theorem barenblattLambda_pos {n : ℕ} {p : ℝ} (hp : 1 < p) : 0 < barenblattLambda n p := by
  have hmu : 0 < barenblattMu n p := by
    rw [barenblattMu_def]; linarith [mul_nonneg (Nat.cast_nonneg n) (sub_pos.mpr hp).le]
  rw [barenblattLambda_of_ne hmu.ne' (zero_lt_one.trans hp).ne']
  exact div_pos (sub_pos.mpr hp) (by positivity)

theorem barenblattLambda_neg {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hmu : 0 < barenblattMu n p) : barenblattLambda n p < 0 := by
  rw [barenblattLambda_of_ne hmu.ne' hp0.ne']
  exact div_neg_of_neg_of_pos (sub_neg.mpr hp1) (by positivity)

section BarenblattProfileBasic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- Stationary Barenblatt profile `M̃_p(x) = max (C - λ(n, p) * ‖x‖²) 0 ^ (1 / (p - 1))` for
`p ≠ 1`, guarded to `0` at `p = 1`. -/
def barenblattProfile (p C : ℝ) (x : E) : ℝ :=
  if p = 1 then 0
  else (max (C - barenblattLambda (Module.finrank ℝ E) p * ‖x‖ ^ 2) 0) ^ (1 / (p - 1))

theorem barenblattProfile_def (p C : ℝ) (x : E) : barenblattProfile p C x =
    if p = 1 then 0
    else (max (C - barenblattLambda (Module.finrank ℝ E) p * ‖x‖ ^ 2) 0) ^ (1 / (p - 1)) := rfl

theorem barenblattProfile_of_ne_one {p : ℝ} (hp : p ≠ 1) (C : ℝ) (x : E) :
    barenblattProfile p C x =
      (max (C - barenblattLambda (Module.finrank ℝ E) p * ‖x‖ ^ 2) 0) ^ (1 / (p - 1)) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hp

@[simp, grind =] theorem barenblattProfile_one (C : ℝ) (x : E) : barenblattProfile 1 C x = 0 :=
  ite_eq_left_iff.mpr fun h ↦ absurd rfl h

theorem barenblattProfile_nonneg (p C : ℝ) (x : E) : 0 ≤ barenblattProfile p C x := by
  rw [barenblattProfile_def]; split_ifs
  · exact le_rfl
  · exact Real.rpow_nonneg (le_max_right _ _) _

theorem barenblattProfile_neg (p C : ℝ) (x : E) :
    barenblattProfile p C (-x) = barenblattProfile p C x := by
  simp only [barenblattProfile_def, norm_neg]

/-- For `p ≠ 1`, `barenblattProfile p C x` is positive iff `0 < C - λ(n, p) * ‖x‖²`. -/
theorem barenblattProfile_pos_iff {p C : ℝ} (hp : p ≠ 1) (x : E) :
    0 < barenblattProfile p C x ↔ 0 < C - barenblattLambda (Module.finrank ℝ E) p * ‖x‖ ^ 2 := by
  rw [barenblattProfile_of_ne_one hp]
  exact ⟨fun hx ↦ lt_of_not_ge fun hle ↦ by
      rw [max_eq_right hle, Real.zero_rpow (one_div_ne_zero (sub_ne_zero.mpr hp))] at hx
      exact lt_irrefl 0 hx,
    fun hx ↦ by rw [max_eq_left hx.le]; exact Real.rpow_pos_of_pos hx _⟩

/-- For `p ≠ 1`, positivity of `barenblattProfile p C x` implies `0 < C - λ(n, p) * ‖x‖²`. -/
theorem pos_sub_barenblattLambda_of_barenblattProfile_pos {p C : ℝ} {x : E} (hp : p ≠ 1)
    (hx : 0 < barenblattProfile p C x) :
    0 < C - barenblattLambda (Module.finrank ℝ E) p * ‖x‖ ^ 2 :=
  (barenblattProfile_pos_iff hp x).mp hx

/-- For `0 < p < 1`, `0 < μ(n, p)`, and `0 < C`, `barenblattProfile p C` is everywhere positive. -/
theorem barenblattProfile_pos_of_lt_one {p C : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hmu : 0 < barenblattMu (Module.finrank ℝ E) p) (hC : 0 < C) (x : E) :
    0 < barenblattProfile p C x := by
  rw [barenblattProfile_pos_iff hp1.ne]
  have := barenblattLambda_neg hp0 hp1 hmu; nlinarith [sq_nonneg ‖x‖]

/-- For `p ≠ 1` where `0 ≤ C - λ(n, p) * ‖x‖²`, `(M̃_p x) ^ (p - 1) = C - λ(n, p) * ‖x‖²`. -/
theorem barenblattProfile_rpow_sub_one {p C : ℝ} (hp : p ≠ 1) {x : E}
    (hx : 0 ≤ C - barenblattLambda (Module.finrank ℝ E) p * ‖x‖ ^ 2) :
    (barenblattProfile p C x) ^ (p - 1) =
      C - barenblattLambda (Module.finrank ℝ E) p * ‖x‖ ^ 2 := by
  rw [barenblattProfile_of_ne_one hp, max_eq_left hx, ← Real.rpow_mul hx,
    one_div_mul_cancel (sub_ne_zero.mpr hp), Real.rpow_one]

/-- For `1 < p`, `C - λ(n, p) * ‖x‖² ≤ (barenblattProfile p C x) ^ (p - 1)` everywhere. -/
theorem sub_barenblattLambda_le_barenblattProfile_rpow_sub_one {p C : ℝ} (hp : 1 < p) (x : E) :
    C - barenblattLambda (Module.finrank ℝ E) p * ‖x‖ ^ 2 ≤
      (barenblattProfile p C x) ^ (p - 1) := by
  by_cases hx : 0 ≤ C - barenblattLambda (Module.finrank ℝ E) p * ‖x‖ ^ 2
  · rw [barenblattProfile_rpow_sub_one hp.ne' hx]
  · have hx_lt := lt_of_not_ge hx
    rw [barenblattProfile_of_ne_one hp.ne', max_eq_right hx_lt.le,
      Real.zero_rpow (one_div_ne_zero (sub_ne_zero.mpr hp.ne')),
      Real.zero_rpow (sub_ne_zero.mpr hp.ne')]; exact hx_lt.le

private lemma continuous_barenblattQuadratic (p C : ℝ) :
    Continuous (fun y : E ↦ C - barenblattLambda (Module.finrank ℝ E) p * ‖y‖ ^ 2) :=
  continuous_const.sub (continuous_const.mul (continuous_norm.pow 2))

/-- Continuity of `barenblattProfile p C` for `1 < p`, and for `0 < p < 1` with `0 < μ`, `0 < C`. -/
theorem continuous_barenblattProfile {p C : ℝ}
    (hp : 1 < p ∨ (0 < p ∧ p < 1 ∧ 0 < barenblattMu (Module.finrank ℝ E) p ∧ 0 < C)) :
    Continuous (barenblattProfile p C : E → ℝ) := by
  have hcore := (continuous_barenblattQuadratic (E := E) p C).max (continuous_const (y := (0 : ℝ)))
  rcases hp with hp1 | ⟨hp0, hp1, hmu, hC⟩
  · rw [show (barenblattProfile p C : E → ℝ) = _ from
      funext (barenblattProfile_of_ne_one hp1.ne' C)]
    exact hcore.rpow_const fun _ ↦ Or.inr (div_nonneg zero_le_one (sub_pos.mpr hp1).le)
  · rw [show (barenblattProfile p C : E → ℝ) = _ from funext (barenblattProfile_of_ne_one hp1.ne C)]
    refine hcore.rpow_const fun x ↦ Or.inl ?_
    have hpos := pos_sub_barenblattLambda_of_barenblattProfile_pos hp1.ne
      (barenblattProfile_pos_of_lt_one hp0 hp1 hmu hC x)
    rw [max_eq_left hpos.le]; exact hpos.ne'

/-- Self-similar Barenblatt solution
`M_p(x, t) = dilateDensity (t ^ (-1 / μ)) (barenblattProfile p C) x` for `t > 0`, `μ(n, p) ≠ 0`,
guarded to `0` otherwise. -/
def barenblattSolution (p C t : ℝ) (x : E) : ℝ :=
  if t ≤ 0 ∨ barenblattMu (Module.finrank ℝ E) p = 0 then 0
  else dilateDensity (t ^ (-(1 / barenblattMu (Module.finrank ℝ E) p))) (barenblattProfile p C) x

theorem barenblattSolution_def (p C t : ℝ) (x : E) : barenblattSolution p C t x =
    if t ≤ 0 ∨ barenblattMu (Module.finrank ℝ E) p = 0 then 0
    else dilateDensity (t ^ (-(1 / barenblattMu (Module.finrank ℝ E) p)))
      (barenblattProfile p C) x := rfl

@[simp, grind =] theorem barenblattSolution_of_nonpos (p C : ℝ) {t : ℝ} (ht : t ≤ 0) (x : E) :
    barenblattSolution p C t x = 0 := by simp [barenblattSolution_def, ht]

theorem barenblattSolution_nonneg (p C t : ℝ) (x : E) : 0 ≤ barenblattSolution p C t x := by
  rw [barenblattSolution_def]; split_ifs
  · exact le_rfl
  · exact dilateDensity_nonneg _ (barenblattProfile_nonneg p C) x

theorem barenblattSolution_neg (p C t : ℝ) (x : E) :
    barenblattSolution p C t (-x) = barenblattSolution p C t x := by
  rw [barenblattSolution_def, barenblattSolution_def]; split_ifs
  · rfl
  · simp only [dilateDensity_apply, smul_neg, barenblattProfile_neg]

/-- For `0 < t` and `μ(n, p) ≠ 0`, `barenblattSolution p C t` equals the `t ^ (-1 / μ)` density
dilation of `barenblattProfile p C`. -/
theorem barenblattSolution_eq_dilateDensity {p C t : ℝ} (ht : 0 < t)
    (hmu : barenblattMu (Module.finrank ℝ E) p ≠ 0) :
    (barenblattSolution p C t : E → ℝ) =
      dilateDensity (t ^ (-(1 / barenblattMu (Module.finrank ℝ E) p)))
        (barenblattProfile p C) := funext fun x ↦ by
  rw [barenblattSolution_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_or.mpr ⟨ht.not_ge, hmu⟩)

theorem barenblattSolution_apply {p C t : ℝ} (ht : 0 < t)
    (hmu : barenblattMu (Module.finrank ℝ E) p ≠ 0) (x : E) :
    barenblattSolution p C t x =
      t ^ (-((Module.finrank ℝ E : ℝ) / barenblattMu (Module.finrank ℝ E) p)) *
        barenblattProfile p C (t ^ (-(1 / barenblattMu (Module.finrank ℝ E) p)) • x) := by
  rw [barenblattSolution_eq_dilateDensity ht hmu, dilateDensity_of_pos (Real.rpow_pos_of_pos ht _),
    ← Real.rpow_natCast (t ^ (-(1 / barenblattMu (Module.finrank ℝ E) p))), ← Real.rpow_mul ht.le]
  congr 2; ring
end BarenblattProfileBasic

section BarenblattProfileAndSolutionMeasure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]
private lemma densityFirstMoment_eq_zero_of_even {f : E → ℝ} (heven : ∀ x, f (-x) = f x) :
    densityFirstMoment f = 0 := by
  rw [densityFirstMoment_def]
  have hneg : ∫ x : E, f x • x = -(∫ x : E, f x • x) := by
    let e := LinearIsometryEquiv.neg ℝ (E := E)
    have hcomp := e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding
      (fun x : E ↦ f x • x)
    rw [show (fun x : E ↦ f (e x) • e x) = fun x ↦ -(f x • x) from funext fun x ↦ by
      change f (-x) • (-x) = _; rw [heven, smul_neg], integral_neg] at hcomp; exact hcomp.symm
  exact (smul_eq_zero.mp (show (2 : ℝ) • (∫ x : E, f x • x) = 0 by
    rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hneg)).resolve_left two_ne_zero

/-- The first moment of `barenblattProfile p C` vanishes by even symmetry. -/
theorem densityFirstMoment_barenblattProfile (p C : ℝ) :
    densityFirstMoment (barenblattProfile p C : E → ℝ) = 0 :=
  densityFirstMoment_eq_zero_of_even (barenblattProfile_neg p C)

/-- Non-vacuity witness: for every `p > 1`, there exists `C > 0` such that `barenblattProfile p C`
is a probability density with finite second moment and strictly positive integrable `p`-th power. -/
theorem exists_hasFiniteSecondMoment_barenblattProfile {p : ℝ} (hp : 1 < p) :
    ∃ C > 0, HasFiniteSecondMoment (barenblattProfile p C : E → ℝ) ∧
      Integrable (fun x : E ↦ (barenblattProfile p C x) ^ p) volume ∧
      0 < ∫ x : E, (barenblattProfile p C x) ^ p := by
  set n := Module.finrank ℝ E; set μ := barenblattMu n p; set lam := barenblattLambda n p
  have hlam := barenblattLambda_pos (n := n) hp
  have hmu : 0 < μ := by
    change 0 < barenblattMu n p
    rw [barenblattMu_def]; linarith [mul_nonneg (Nat.cast_nonneg n) (sub_pos.mpr hp).le]
  have hpos_iff (K : ℝ) (x : E) : 0 < barenblattProfile p K x ↔ ‖x‖ < Real.sqrt (K / lam) := by
    rw [barenblattProfile_pos_iff hp.ne', sub_pos, ← lt_div_iff₀' hlam,
      (Real.lt_sqrt (norm_nonneg x)).symm]
  have hcomp (K : ℝ) : HasCompactSupport (barenblattProfile p K : E → ℝ) :=
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : E) (Real.sqrt (K / lam))) fun x hx ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact ((hpos_iff K x).mp ((barenblattProfile_nonneg p K x).lt_of_ne'
          (Function.mem_support.mp hx))).le
  have hpos_int (K : ℝ) (hK : 0 < K) (r : ℝ) (hr : 0 < r) :
      0 < ∫ x : E, (barenblattProfile p K x) ^ r := by
    have hint := ((continuous_barenblattProfile (E := E) (C := K) (Or.inl hp)).rpow_const
      fun _ ↦ Or.inr hr.le).integrable_of_hasCompactSupport (μ := volume) <|
        (hcomp K).mono fun x hx h0 ↦ hx (by simp [h0, hr.ne'])
    exact (integral_pos_iff_support_of_nonneg
      (fun _ ↦ Real.rpow_nonneg (barenblattProfile_nonneg _ _ _) _) hint).mpr <| lt_of_lt_of_le
        (Metric.measure_ball_pos volume 0 (Real.sqrt_pos.mpr (div_pos hK hlam)))
        (measure_mono fun x hx ↦ (Real.rpow_pos_of_pos ((hpos_iff K x).mpr
          (by simpa [Metric.mem_ball, dist_zero_right] using hx)) _).ne')
  set m : ℝ := ∫ x : E, barenblattProfile p 1 x
  have hm_pos : 0 < m := by simpa using hpos_int 1 one_pos 1 one_pos
  set a : ℝ := m ^ (-2 / μ); have ha : 0 < a := Real.rpow_pos_of_pos hm_pos _
  set C : ℝ := a ^ (p - 1); have hC : 0 < C := Real.rpow_pos_of_pos ha _
  set s : ℝ := (Real.sqrt C)⁻¹; have hs : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr hC)
  have hb_scale (x : E) : barenblattProfile p C x =
      (a / s ^ n) * dilateDensity s (barenblattProfile p 1) x := by
    rw [dilateDensity_of_pos hs, ← mul_assoc, div_mul_cancel₀ _ (pow_pos hs n).ne',
      barenblattProfile_of_ne_one hp.ne', barenblattProfile_of_ne_one hp.ne',
      show max (C - lam * ‖x‖ ^ 2) 0 = C * max (1 - lam * ‖s • x‖ ^ 2) 0 by
        rw [mul_max_of_nonneg _ _ hC.le, mul_zero, mul_sub, mul_one, norm_smul,
          Real.norm_of_nonneg hs.le, mul_pow, inv_pow, Real.sq_sqrt hC.le]; field_simp [hC.ne'],
      Real.mul_rpow hC.le (le_max_right _ _)]
    congr 1; dsimp only [C]
    rw [← Real.rpow_mul ha.le, mul_one_div_cancel (sub_pos.mpr hp).ne', Real.rpow_one]
  have hcontC := continuous_barenblattProfile (E := E) (C := C) (Or.inl hp)
  have hmassC : ∫ x : E, barenblattProfile p C x = 1 := by
    rw [show (barenblattProfile p C : E → ℝ) = _ from funext hb_scale, integral_const_mul,
      integral_dilateDensity hs.ne', div_eq_mul_inv, inv_pow, inv_inv, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast _ n, show (C ^ (1 / (2 : ℝ))) ^ (n : ℝ) = a ^ ((n : ℝ) * (p - 1) / 2) by
        dsimp only [C]; rw [← Real.rpow_mul ha.le, ← Real.rpow_mul ha.le]; congr 1; ring,
      show a * a ^ ((n : ℝ) * (p - 1) / 2) = a ^ (μ / 2) by
        rw [← Real.rpow_one_add' ha.le (by positivity)]; congr 1; dsimp only [μ]
        rw [barenblattMu_def]; ring]
    dsimp only [a]
    rw [← Real.rpow_mul hm_pos.le, show (-2 / μ) * (μ / 2) = -1 by field_simp [hmu.ne'],
      Real.rpow_neg_one, inv_mul_cancel₀ hm_pos.ne']
  exact ⟨C, hC, ⟨⟨barenblattProfile_nonneg p C, hcontC.integrable_of_hasCompactSupport (hcomp C),
    hmassC⟩, ((continuous_norm.pow 2).mul hcontC).integrable_of_hasCompactSupport
      (hcomp C).mul_left⟩,
    (hcontC.rpow_const fun _ ↦ Or.inr (zero_lt_one.trans hp).le).integrable_of_hasCompactSupport
      ((hcomp C).mono fun x hx h0 ↦ hx (by simp [h0, (zero_lt_one.trans hp).ne'])),
    hpos_int C hC p (zero_lt_one.trans hp)⟩

/-- Mass conservation of `barenblattSolution` for `0 < t` and `μ(n, p) ≠ 0`. -/
theorem integral_barenblattSolution {p C t : ℝ} (ht : 0 < t)
    (hmu : barenblattMu (Module.finrank ℝ E) p ≠ 0) :
    ∫ x : E, barenblattSolution p C t x = ∫ x : E, barenblattProfile p C x := by
  rw [barenblattSolution_eq_dilateDensity ht hmu,
    integral_dilateDensity (Real.rpow_pos_of_pos ht _).ne']

/-- `barenblattSolution p C t` is a probability density whenever `barenblattProfile p C` is, for
`0 < t` and `μ(n, p) ≠ 0`. -/
theorem isProbabilityDensity_barenblattSolution {p C t : ℝ} (ht : 0 < t)
    (hmu : barenblattMu (Module.finrank ℝ E) p ≠ 0)
    (hM : IsProbabilityDensity (barenblattProfile p C : E → ℝ)) :
    IsProbabilityDensity (barenblattSolution p C t : E → ℝ) := by
  rw [barenblattSolution_eq_dilateDensity ht hmu]
  exact isProbabilityDensity_dilateDensity (Real.rpow_pos_of_pos ht _).ne' hM

/-- The first moment of `barenblattSolution p C t` vanishes by even symmetry. -/
theorem densityFirstMoment_barenblattSolution (p C t : ℝ) :
    densityFirstMoment (barenblattSolution p C t : E → ℝ) = 0 :=
  densityFirstMoment_eq_zero_of_even (barenblattSolution_neg p C t)

/-- Scaling of the second moment along `barenblattSolution` for `0 < t` and `μ(n, p) ≠ 0`. -/
theorem densitySecondMoment_barenblattSolution {p C t : ℝ} (ht : 0 < t)
    (hmu : barenblattMu (Module.finrank ℝ E) p ≠ 0) :
    densitySecondMoment (barenblattSolution p C t : E → ℝ) =
      t ^ (2 / barenblattMu (Module.finrank ℝ E) p) *
        densitySecondMoment (barenblattProfile p C : E → ℝ) := by
  rw [barenblattSolution_eq_dilateDensity ht hmu,
    densitySecondMoment_dilateDensity (Real.rpow_pos_of_pos ht _), ← Real.rpow_mul ht.le]
  congr 2; ring

/-- Scaling of `∫ (barenblattSolution p C t x) ^ p` for `0 < t` and `μ(n, p) ≠ 0`. -/
theorem integral_rpow_barenblattSolution {p C t : ℝ} (ht : 0 < t)
    (hmu : barenblattMu (Module.finrank ℝ E) p ≠ 0) :
    ∫ x : E, (barenblattSolution p C t x) ^ p =
      t ^ (-((Module.finrank ℝ E : ℝ) * (p - 1)) / barenblattMu (Module.finrank ℝ E) p) *
        ∫ x : E, (barenblattProfile p C x) ^ p := by
  rw [barenblattSolution_eq_dilateDensity ht hmu,
    integral_rpow_dilateDensity (Real.rpow_pos_of_pos ht _) (barenblattProfile_nonneg p C) p,
    ← Real.rpow_mul ht.le]; congr 2; ring

/-- Logarithmic time-evolution of `renyiDiffEntropy p` along `barenblattSolution` for `0 < t`,
`p ≠ 1`, `μ(n, p) ≠ 0`, and `0 < ∫ M̃_p ^ p`. -/
theorem renyiDiffEntropy_barenblattSolution {p C t : ℝ} (ht : 0 < t) (hp : p ≠ 1)
    (hmu : barenblattMu (Module.finrank ℝ E) p ≠ 0)
    (hI : 0 < ∫ x : E, (barenblattProfile p C x) ^ p) :
    renyiDiffEntropy p (barenblattSolution p C t : E → ℝ) =
      renyiDiffEntropy p (barenblattProfile p C : E → ℝ) +
        ((Module.finrank ℝ E : ℝ) / barenblattMu (Module.finrank ℝ E) p) * Real.log t := by
  rw [barenblattSolution_eq_dilateDensity ht hmu, renyiDiffEntropy_dilateDensity
    (Real.rpow_pos_of_pos ht _) hp (barenblattProfile_nonneg p C) hI, Real.log_rpow ht]; ring

/-- Time-linearity of Rényi entropy power on `barenblattSolution`. -/
theorem renyiEntropyPower_barenblattSolution {p C t : ℝ} (hdim : 0 < Module.finrank ℝ E)
    (ht : 0 < t) (hp : p ≠ 1) (hmu : barenblattMu (Module.finrank ℝ E) p ≠ 0)
    (hI : 0 < ∫ x : E, (barenblattProfile p C x) ^ p) :
    renyiEntropyPower p (barenblattSolution p C t : E → ℝ) =
      renyiEntropyPower p (barenblattProfile p C : E → ℝ) * t := by
  rw [barenblattSolution_eq_dilateDensity ht hmu, renyiEntropyPower_dilateDensity
    (Real.rpow_pos_of_pos ht _) hdim hp (barenblattProfile_nonneg p C) hI, mul_comm,
    ← Real.rpow_mul ht.le, show -(1 / barenblattMu (Module.finrank ℝ E) p) *
      -(2 + (Module.finrank ℝ E : ℝ) * (p - 1)) = 1 by
        rw [barenblattMu_def] at hmu ⊢; field_simp [hmu], Real.rpow_one]

/-- First time derivative of Rényi entropy power along `barenblattSolution`. -/
theorem hasDerivAt_renyiEntropyPower_barenblattSolution {p C t : ℝ}
    (hdim : 0 < Module.finrank ℝ E) (ht : 0 < t) (hp : p ≠ 1)
    (hmu : barenblattMu (Module.finrank ℝ E) p ≠ 0)
    (hI : 0 < ∫ x : E, (barenblattProfile p C x) ^ p) :
    HasDerivAt (fun s ↦ renyiEntropyPower p (barenblattSolution p C s : E → ℝ))
      (renyiEntropyPower p (barenblattProfile p C : E → ℝ)) t := by
  refine (((hasDerivAt_id t).const_mul _).congr_of_eventuallyEq ?_).congr_deriv (mul_one _)
  filter_upwards [lt_mem_nhds ht] with s hs
  exact renyiEntropyPower_barenblattSolution hdim hs hp hmu hI

/-- Second time derivative of Rényi entropy power along `barenblattSolution` vanishes. -/
theorem hasDerivAt_deriv_renyiEntropyPower_barenblattSolution {p C t : ℝ}
    (hdim : 0 < Module.finrank ℝ E) (ht : 0 < t) (hp : p ≠ 1)
    (hmu : barenblattMu (Module.finrank ℝ E) p ≠ 0)
    (hI : 0 < ∫ x : E, (barenblattProfile p C x) ^ p) :
    HasDerivAt (deriv (fun s ↦ renyiEntropyPower p (barenblattSolution p C s : E → ℝ))) 0 t := by
  refine (hasDerivAt_const t (renyiEntropyPower p (barenblattProfile p C : E → ℝ)))
    |>.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ht] with s hs
  exact (hasDerivAt_renyiEntropyPower_barenblattSolution hdim hs hp hmu hI).deriv
end BarenblattProfileAndSolutionMeasure
end BarenblattParametersAndSolutions

section BarenblattPressureAndCramerRao
section BarenblattFDeriv
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
private lemma hasFDerivAt_barenblattQuadratic (p C : ℝ) (x : E) :
    HasFDerivAt (fun y : E ↦ C - barenblattLambda (Module.finrank ℝ E) p * ‖y‖ ^ 2)
      ((-2 * barenblattLambda (Module.finrank ℝ E) p) • innerSL ℝ x) x := by
  have hnorm : HasFDerivAt (fun y : E ↦ ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.congr_fderiv (by rw [two_smul, ← two_smul ℝ])
  refine (((hnorm.const_mul (-barenblattLambda (Module.finrank ℝ E) p)).const_add C)
    |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by ring)).congr_fderiv ?_
  ext _; simp only [smul_apply, smul_eq_mul]; ring

/-- On `{x | 0 < barenblattProfile p C x}` (`p ≠ 1`), `(M̃_p) ^ (p - 1)` has Fréchet derivative
`(-2 * λ(n, p)) • innerSL ℝ x`. -/
theorem hasFDerivAt_barenblattProfile_rpow_sub_one {p C : ℝ} {x : E} (hp : p ≠ 1)
    (hx : 0 < barenblattProfile p C x) :
    HasFDerivAt (fun y : E ↦ (barenblattProfile p C y) ^ (p - 1))
      ((-2 * barenblattLambda (Module.finrank ℝ E) p) • innerSL ℝ x) x := by
  refine (hasFDerivAt_barenblattQuadratic p C x).congr_of_eventuallyEq ?_
  filter_upwards [(continuous_barenblattQuadratic (E := E) p C).tendsto x
    (lt_mem_nhds (pos_sub_barenblattLambda_of_barenblattProfile_pos hp hx))] with y hy
  exact barenblattProfile_rpow_sub_one hp hy.le

/-- Formula for `fderiv ℝ (fun y ↦ (barenblattProfile p C y) ^ (p - 1)) x` on
`{x | 0 < barenblattProfile p C x}` when `p ≠ 1`. -/
theorem fderiv_barenblattProfile_rpow_sub_one {p C : ℝ} {x : E} (hp : p ≠ 1)
    (hx : 0 < barenblattProfile p C x) :
    fderiv ℝ (fun y : E ↦ (barenblattProfile p C y) ^ (p - 1)) x =
      (-2 * barenblattLambda (Module.finrank ℝ E) p) • innerSL ℝ x :=
  (hasFDerivAt_barenblattProfile_rpow_sub_one hp hx).fderiv

/-- On `{x | 0 < barenblattProfile p C x}` (`p ≠ 0`, `p ≠ 1`, `μ ≠ 0`), `(M̃_p) ^ p` has Fréchet
derivative `(-(1 / μ(n, p)) * M̃_p x) • innerSL ℝ x`. -/
theorem hasFDerivAt_barenblattProfile_rpow {p C : ℝ} {x : E} (hp0 : p ≠ 0) (hp1 : p ≠ 1)
    (hmu : barenblattMu (Module.finrank ℝ E) p ≠ 0) (hx : 0 < barenblattProfile p C x) :
    HasFDerivAt (fun y : E ↦ (barenblattProfile p C y) ^ p)
      ((-(1 / barenblattMu (Module.finrank ℝ E) p) * barenblattProfile p C x) • innerSL ℝ x) x := by
  have hx' := pos_sub_barenblattLambda_of_barenblattProfile_pos hp1 hx
  have hev : (fun y : E ↦ (barenblattProfile p C y) ^ p) =ᶠ[𝓝 x]
      fun y ↦ (C - barenblattLambda (Module.finrank ℝ E) p * ‖y‖ ^ 2) ^ (p / (p - 1)) := by
    filter_upwards [(continuous_barenblattQuadratic (E := E) p C).tendsto x
      (lt_mem_nhds hx')] with y hy
    rw [barenblattProfile_of_ne_one hp1, max_eq_left hy.le, ← Real.rpow_mul hy.le,
      one_div_mul_eq_div]
  refine (((hasFDerivAt_barenblattQuadratic p C x).rpow_const (p := p / (p - 1))
    (Or.inl hx'.ne')).congr_of_eventuallyEq hev).congr_fderiv ?_
  rw [smul_smul]; congr 1; have hp1_ne : p - 1 ≠ 0 := sub_ne_zero.mpr hp1
  rw [show (C - barenblattLambda (Module.finrank ℝ E) p * ‖x‖ ^ 2) ^ (p / (p - 1) - 1) =
        barenblattProfile p C x by
      rw [show p / (p - 1) - 1 = 1 / (p - 1) by field_simp [hp1_ne]; ring,
        barenblattProfile_of_ne_one hp1, max_eq_left hx'.le],
    barenblattLambda_of_ne hmu hp0]; field_simp [hp1_ne, hp0, hmu]

/-- Formula for `fderiv ℝ (fun y ↦ (barenblattProfile p C y) ^ p) x` on
`{x | 0 < barenblattProfile p C x}` when `p ≠ 0`, `p ≠ 1`, and `μ(n, p) ≠ 0`. -/
theorem fderiv_barenblattProfile_rpow {p C : ℝ} {x : E} (hp0 : p ≠ 0) (hp1 : p ≠ 1)
    (hmu : barenblattMu (Module.finrank ℝ E) p ≠ 0) (hx : 0 < barenblattProfile p C x) :
    fderiv ℝ (fun y : E ↦ (barenblattProfile p C y) ^ p) x =
      (-(1 / barenblattMu (Module.finrank ℝ E) p) * barenblattProfile p C x) • innerSL ℝ x :=
  (hasFDerivAt_barenblattProfile_rpow hp0 hp1 hmu hx).fderiv
end BarenblattFDeriv

section BarenblattFisherMeasure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]
private lemma setIntegral_pos_barenblattProfile_const_mul {p C c : ℝ} (hp1 : p ≠ 1)
    {g : E → ℝ} (hg : ∀ x, 0 < barenblattProfile p C x →
      g x = c * (‖x‖ ^ 2 * barenblattProfile p C x)) :
    (∫ x in {x : E | 0 < barenblattProfile p C x}, g x) =
      c * densitySecondMoment (barenblattProfile p C : E → ℝ) := by
  have hmeas : Measurable (barenblattProfile p C : E → ℝ) := by
    rw [show (barenblattProfile p C : E → ℝ) = _ from funext (barenblattProfile_of_ne_one hp1 C)]
    exact ((continuous_barenblattQuadratic (E := E) p C).max
      continuous_const).measurable.pow_const _
  rw [setIntegral_congr_fun (measurableSet_lt measurable_const hmeas) hg, integral_const_mul,
    densitySecondMoment_def]
  congr 1; exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
    have h0 := le_antisymm (not_lt.mp hx) (barenblattProfile_nonneg p C x); simp [h0]

/-- Exact evaluation of `pFisherNumerator` on `barenblattProfile`:
`J_p(M̃_p) = (1 / μ²) * E(M̃_p)`. -/
theorem pFisherNumerator_barenblattProfile {p C : ℝ} (hp0 : p ≠ 0) (hp1 : p ≠ 1)
    (hmu : barenblattMu (Module.finrank ℝ E) p ≠ 0) :
    pFisherNumerator p (barenblattProfile p C : E → ℝ) =
      (1 / (barenblattMu (Module.finrank ℝ E) p) ^ 2) *
        densitySecondMoment (barenblattProfile p C : E → ℝ) := by
  rw [pFisherNumerator_def]
  exact setIntegral_pos_barenblattProfile_const_mul hp1 fun x hx ↦ by
    rw [fderiv_barenblattProfile_rpow hp0 hp1 hmu hx, norm_smul, Real.norm_eq_abs,
      innerSL_apply_norm, mul_pow, sq_abs]; field_simp [hx.ne', hmu]

/-- Exact radial derivative integral on `{x | 0 < M̃_p x}`:
`∫_{0 < M̃_p} D(M̃_p ^ p)(x)(x) = -(1 / μ) * E(M̃_p)`. -/
theorem setIntegral_fderiv_barenblattProfile_rpow_apply {p C : ℝ} (hp0 : p ≠ 0) (hp1 : p ≠ 1)
    (hmu : barenblattMu (Module.finrank ℝ E) p ≠ 0) :
    (∫ x in {x : E | 0 < barenblattProfile p C x},
        fderiv ℝ (fun y : E ↦ (barenblattProfile p C y) ^ p) x x) =
      -(1 / barenblattMu (Module.finrank ℝ E) p) *
        densitySecondMoment (barenblattProfile p C : E → ℝ) :=
  setIntegral_pos_barenblattProfile_const_mul hp1 fun x hx ↦ by
    rw [fderiv_barenblattProfile_rpow hp0 hp1 hmu hx, smul_apply,
      innerSL_apply_apply, real_inner_self_eq_norm_sq, smul_eq_mul]; ring

/-- Second moment of `barenblattProfile` under radial IBP: `E(M̃_p) = n * μ * ∫ M̃_p ^ p`. -/
theorem densitySecondMoment_barenblattProfile_eq_of_ibp {p C : ℝ} (hp0 : p ≠ 0) (hp1 : p ≠ 1)
    (hmu : barenblattMu (Module.finrank ℝ E) p ≠ 0)
    (hibp : (∫ x in {x : E | 0 < barenblattProfile p C x},
        fderiv ℝ (fun y : E ↦ (barenblattProfile p C y) ^ p) x x) =
      -(Module.finrank ℝ E : ℝ) * ∫ x : E, (barenblattProfile p C x) ^ p) :
    densitySecondMoment (barenblattProfile p C : E → ℝ) =
      (Module.finrank ℝ E : ℝ) * barenblattMu (Module.finrank ℝ E) p *
        ∫ x : E, (barenblattProfile p C x) ^ p := by
  have h1 := setIntegral_fderiv_barenblattProfile_rpow_apply (E := E) (C := C) hp0 hp1 hmu
  rw [hibp] at h1
  have h2 := congrArg (barenblattMu (Module.finrank ℝ E) p * ·) h1
  have h3 : barenblattMu (Module.finrank ℝ E) p * (-(1 / barenblattMu (Module.finrank ℝ E) p) *
      densitySecondMoment (barenblattProfile p C : E → ℝ)) =
      -densitySecondMoment (barenblattProfile p C : E → ℝ) := by field_simp [hmu]
  linarith

/-- Exact `p`-Fisher information of `barenblattProfile` under radial IBP: `I_p(M̃_p) = n / μ`. -/
theorem pFisherInfo_barenblattProfile {p C : ℝ} (hp0 : p ≠ 0) (hp1 : p ≠ 1)
    (hmu : barenblattMu (Module.finrank ℝ E) p ≠ 0)
    (hI : ∫ x : E, (barenblattProfile p C x) ^ p ≠ 0)
    (hibp : (∫ x in {x : E | 0 < barenblattProfile p C x},
        fderiv ℝ (fun y : E ↦ (barenblattProfile p C y) ^ p) x x) =
      -(Module.finrank ℝ E : ℝ) * ∫ x : E, (barenblattProfile p C x) ^ p) :
    pFisherInfo p (barenblattProfile p C : E → ℝ) =
      (Module.finrank ℝ E : ℝ) / barenblattMu (Module.finrank ℝ E) p := by
  rw [pFisherInfo_def, pFisherNumerator_barenblattProfile hp0 hp1 hmu,
    densitySecondMoment_barenblattProfile_eq_of_ibp hp0 hp1 hmu hibp]; field_simp [hmu, hI]

/-- Equality attainment in `p`-Cramér–Rao for `barenblattProfile`. -/
theorem p_cramerRao_barenblattProfile_eq {p C : ℝ} (hp0 : p ≠ 0) (hp1 : p ≠ 1)
    (hmu : barenblattMu (Module.finrank ℝ E) p ≠ 0)
    (hI : ∫ x : E, (barenblattProfile p C x) ^ p ≠ 0)
    (hibp : (∫ x in {x : E | 0 < barenblattProfile p C x},
        fderiv ℝ (fun y : E ↦ (barenblattProfile p C y) ^ p) x x) =
      -(Module.finrank ℝ E : ℝ) * ∫ x : E, (barenblattProfile p C x) ^ p) :
    densitySecondMoment (barenblattProfile p C : E → ℝ) *
        pFisherInfo p (barenblattProfile p C : E → ℝ) =
      (Module.finrank ℝ E : ℝ) ^ 2 * ∫ x : E, (barenblattProfile p C x) ^ p := by
  rw [pFisherInfo_barenblattProfile hp0 hp1 hmu hI hibp,
    densitySecondMoment_barenblattProfile_eq_of_ibp hp0 hp1 hmu hibp]; field_simp [hmu]

/-- Rényi-entropy equality attainment in `p`-Cramér–Rao for `barenblattProfile`. -/
theorem p_cramerRao_exp_renyiDiffEntropy_barenblattProfile_eq {p C : ℝ} (hp0 : p ≠ 0) (hp1 : p ≠ 1)
    (hmu : barenblattMu (Module.finrank ℝ E) p ≠ 0)
    (hI : 0 < ∫ x : E, (barenblattProfile p C x) ^ p)
    (hibp : (∫ x in {x : E | 0 < barenblattProfile p C x},
        fderiv ℝ (fun y : E ↦ (barenblattProfile p C y) ^ p) x x) =
      -(Module.finrank ℝ E : ℝ) * ∫ x : E, (barenblattProfile p C x) ^ p) :
    densitySecondMoment (barenblattProfile p C : E → ℝ) *
        pFisherInfo p (barenblattProfile p C : E → ℝ) =
      (Module.finrank ℝ E : ℝ) ^ 2 *
        Real.exp ((1 - p) * renyiDiffEntropy p (barenblattProfile p C : E → ℝ)) := by
  rw [exp_one_sub_mul_renyiDiffEntropy hp1 hI,
    p_cramerRao_barenblattProfile_eq hp0 hp1 hmu hI.ne' hibp]

/-- Scaling of `pFisherInfo` along `barenblattSolution`: `I_p(M_p(·, t)) = t⁻¹ * I_p(M̃_p)` for
`0 < t` and `μ(n, p) ≠ 0`. -/
theorem pFisherInfo_barenblattSolution {p C t : ℝ} (ht : 0 < t)
    (hmu : barenblattMu (Module.finrank ℝ E) p ≠ 0) :
    pFisherInfo p (barenblattSolution p C t : E → ℝ) =
      t⁻¹ * pFisherInfo p (barenblattProfile p C : E → ℝ) := by
  rw [barenblattSolution_eq_dilateDensity ht hmu,
    pFisherInfo_dilateDensity (Real.rpow_pos_of_pos ht _) p (barenblattProfile_nonneg p C),
    ← Real.rpow_mul ht.le, show -(1 / barenblattMu (Module.finrank ℝ E) p) *
      (2 + (Module.finrank ℝ E : ℝ) * (p - 1)) = -1 by
      rw [barenblattMu_def] at hmu ⊢; field_simp [hmu], Real.rpow_neg_one]

/-- Generalized De Bruijn identity along `barenblattSolution`:
`d/dt H_p(M_p(·, t)) = I_p(M_p(·, t))`. -/
theorem hasDerivAt_renyiDiffEntropy_barenblattSolution {p C t : ℝ} (ht : 0 < t) (hp0 : p ≠ 0)
    (hp1 : p ≠ 1) (hmu : barenblattMu (Module.finrank ℝ E) p ≠ 0)
    (hI : 0 < ∫ x : E, (barenblattProfile p C x) ^ p)
    (hibp : (∫ x in {x : E | 0 < barenblattProfile p C x},
        fderiv ℝ (fun y : E ↦ (barenblattProfile p C y) ^ p) x x) =
      -(Module.finrank ℝ E : ℝ) * ∫ x : E, (barenblattProfile p C x) ^ p) :
    HasDerivAt (fun s ↦ renyiDiffEntropy p (barenblattSolution p C s : E → ℝ))
      (pFisherInfo p (barenblattSolution p C t : E → ℝ)) t := by
  refine ((((Real.hasDerivAt_log ht.ne').const_mul _).const_add _).congr_of_eventuallyEq
    (by filter_upwards [lt_mem_nhds ht] with s hs
        exact renyiDiffEntropy_barenblattSolution hs hp1 hmu hI)).congr_deriv ?_
  rw [pFisherInfo_barenblattSolution ht hmu, pFisherInfo_barenblattProfile hp0 hp1 hmu hI.ne' hibp,
    mul_comm]

/-- Nonlinear second-moment growth along `barenblattSolution` under radial IBP:
`d/dt E(M_p(·, t)) = 2 * n * ∫ M_p(·, t) ^ p`. -/
theorem hasDerivAt_densitySecondMoment_barenblattSolution {p C t : ℝ} (ht : 0 < t) (hp0 : p ≠ 0)
    (hp1 : p ≠ 1) (hmu : barenblattMu (Module.finrank ℝ E) p ≠ 0)
    (hibp : (∫ x in {x : E | 0 < barenblattProfile p C x},
        fderiv ℝ (fun y : E ↦ (barenblattProfile p C y) ^ p) x x) =
      -(Module.finrank ℝ E : ℝ) * ∫ x : E, (barenblattProfile p C x) ^ p) :
    HasDerivAt (fun s ↦ densitySecondMoment (barenblattSolution p C s : E → ℝ))
      (2 * (Module.finrank ℝ E : ℝ) * ∫ x : E, (barenblattSolution p C t x) ^ p) t := by
  refine (((Real.hasDerivAt_rpow_const (p := 2 / barenblattMu (Module.finrank ℝ E) p)
      (Or.inl ht.ne')).mul_const _).congr_of_eventuallyEq
    (by filter_upwards [lt_mem_nhds ht] with s hs
        exact densitySecondMoment_barenblattSolution hs hmu)).congr_deriv ?_
  rw [densitySecondMoment_barenblattProfile_eq_of_ibp hp0 hp1 hmu hibp,
    integral_rpow_barenblattSolution ht hmu,
    show 2 / barenblattMu (Module.finrank ℝ E) p - 1 =
        -((Module.finrank ℝ E : ℝ) * (p - 1)) / barenblattMu (Module.finrank ℝ E) p by
      rw [barenblattMu_def] at hmu ⊢; field_simp [hmu]; ring]
  field_simp [hmu]
end BarenblattFisherMeasure

/-- Sharp `p`-Rényi isoperimetric constant `γ_{n,p}(M̃_p) = N_p(M̃_p) * I_p(M̃_p)` evaluated at a
stationary Barenblatt profile `barenblattProfile p C` on `E`. -/
def barenblattIsoperimetricConst (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (p C : ℝ) : ℝ :=
  renyiEntropyPower p (barenblattProfile p C : E → ℝ) *
    pFisherInfo p (barenblattProfile p C : E → ℝ)

theorem barenblattIsoperimetricConst_def (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (p C : ℝ) :
    barenblattIsoperimetricConst E p C =
      renyiEntropyPower p (barenblattProfile p C : E → ℝ) *
        pFisherInfo p (barenblattProfile p C : E → ℝ) := rfl

section BarenblattIsoperimetric
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]
/-- Positivity of `barenblattIsoperimetricConst E p C` when `0 < finrank ℝ E`, `p ≠ 0, 1`,
`0 < μ(n, p)`, `∫ M̃_p ^ p ≠ 0`, and radial IBP holds. -/
theorem barenblattIsoperimetricConst_pos {p C : ℝ} (hdim : 0 < Module.finrank ℝ E)
    (hp0 : p ≠ 0) (hp1 : p ≠ 1) (hmu : 0 < barenblattMu (Module.finrank ℝ E) p)
    (hI : ∫ x : E, (barenblattProfile p C x) ^ p ≠ 0)
    (hibp : (∫ x in {x : E | 0 < barenblattProfile p C x},
        fderiv ℝ (fun y : E ↦ (barenblattProfile p C y) ^ p) x x) =
      -(Module.finrank ℝ E : ℝ) * ∫ x : E, (barenblattProfile p C x) ^ p) :
    0 < barenblattIsoperimetricConst E p C := by
  rw [barenblattIsoperimetricConst_def, pFisherInfo_barenblattProfile hp0 hp1 hmu.ne' hI hibp]
  exact mul_pos (renyiEntropyPower_pos hdim p _) (div_pos (Nat.cast_pos.mpr hdim) hmu)

/-- Time-invariance of the isoperimetric product `N_p * I_p` along `barenblattSolution` for
`0 < finrank ℝ E`, `0 < t`, `p ≠ 1`, `μ(n, p) ≠ 0`, and `0 < ∫ M̃_p ^ p`. -/
theorem renyiEntropyPower_mul_pFisherInfo_barenblattSolution {p C t : ℝ}
    (hdim : 0 < Module.finrank ℝ E) (ht : 0 < t) (hp : p ≠ 1)
    (hmu : barenblattMu (Module.finrank ℝ E) p ≠ 0)
    (hI : 0 < ∫ x : E, (barenblattProfile p C x) ^ p) :
    renyiEntropyPower p (barenblattSolution p C t : E → ℝ) *
        pFisherInfo p (barenblattSolution p C t : E → ℝ) =
      barenblattIsoperimetricConst E p C := by
  rw [barenblattIsoperimetricConst_def, barenblattSolution_eq_dilateDensity ht hmu,
    renyiEntropyPower_mul_pFisherInfo_dilateDensity (Real.rpow_pos_of_pos ht _) hdim hp
      (barenblattProfile_nonneg p C) hI]
end BarenblattIsoperimetric
end BarenblattPressureAndCramerRao

section PowerConvexityAndRenyiVarianceOptimality
/-- Divided power-convexity tangent inequality (`0 < p`, `p ≠ 1`):
`(p / (p - 1)) * v ^ (p - 1) * (u - v) ≤ (u ^ p - v ^ p) / (p - 1)` for `0 ≤ u`, with `0 ≤ v`
when `1 < p` and `0 < v` when `p < 1`. -/
theorem rpow_sub_rpow_ge_tangent {p u v : ℝ} (hp0 : 0 < p) (hp1 : p ≠ 1) (hu : 0 ≤ u)
    (hv_ge : 1 < p → 0 ≤ v) (hv_lt : p < 1 → 0 < v) :
    (p / (p - 1)) * v ^ (p - 1) * (u - v) ≤ (u ^ p - v ^ p) / (p - 1) := by
  let φ (c s : ℝ) : ℝ := c * (s ^ p - p * v ^ (p - 1) * s)
  have hderiv (c s : ℝ) (hs : 0 < s) :
      HasDerivAt (φ c) (c * (p * s ^ (p - 1) - p * v ^ (p - 1))) s :=
    (((Real.hasDerivAt_rpow_const (Or.inl hs.ne') (p := p)).sub
      ((hasDerivAt_id s).const_mul (p * v ^ (p - 1)))).const_mul c).congr_deriv (by ring)
  have hcont (c : ℝ) : Continuous (φ c) :=
    continuous_const.mul ((continuous_id.rpow_const fun _ ↦ Or.inr hp0.le).sub
      (continuous_const.mul continuous_id))
  have hstep (c a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b)
      (hd : ∀ s ∈ Ioo a b, 0 ≤ c * (p * s ^ (p - 1) - p * v ^ (p - 1))) : φ c a ≤ φ c b :=
    monotoneOn_of_deriv_nonneg (convex_Icc a b) (hcont c).continuousOn
      (fun s hs ↦ by
        rw [interior_Icc] at hs
        exact (hderiv c s (lt_of_le_of_lt ha hs.1)).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [interior_Icc] at hs; rw [(hderiv c s (lt_of_le_of_lt ha hs.1)).deriv]; exact hd s hs)
      (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  rw [show (p / (p - 1)) * v ^ (p - 1) * (u - v) = (p * v ^ (p - 1) * (u - v)) / (p - 1) by ring]
  rcases lt_or_gt_of_ne hp1 with hlt | hgt
  · have hv := hv_lt hlt
    have hle : u ^ p - v ^ p ≤ p * v ^ (p - 1) * (u - v) := by
      rcases le_total v u with hvu | huv
      · have h := hstep (-1) v u hv.le hvu fun s hs ↦ by
          have := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hv hs.1.le (sub_neg.mpr hlt).le) hp0.le; linarith
        dsimp only [φ] at h; linarith
      · have h := hstep 1 u v hu huv fun s hs ↦ by
          have := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
            (lt_of_le_of_lt hu hs.1) hs.2.le (sub_neg.mpr hlt).le) hp0.le; linarith
        dsimp only [φ] at h; linarith
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonpos_right hle (inv_nonpos.mpr (sub_neg.mpr hlt).le)
  · have hv := hv_ge hgt
    have hge : p * v ^ (p - 1) * (u - v) ≤ u ^ p - v ^ p := by
      rcases le_total v u with hvu | huv
      · have h := hstep 1 v u hv hvu fun s hs ↦ by
          have := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hv hs.1.le (sub_pos.mpr hgt).le) hp0.le; linarith
        dsimp only [φ] at h; linarith
      · have h := hstep (-1) u v hu huv fun s hs ↦ by
          have := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (hu.trans hs.1.le) hs.2.le (sub_pos.mpr hgt).le) hp0.le; linarith
        dsimp only [φ] at h; linarith
    exact div_le_div_of_nonneg_right hge (sub_pos.mpr hgt).le

section RenyiVarianceOptimality
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

private lemma integral_rpow_pos_of_isProbabilityDensity {p : ℝ} (hp : 0 < p) {f : E → ℝ}
    (hf : IsProbabilityDensity f) (hint : Integrable (fun x ↦ (f x) ^ p) volume) :
    0 < ∫ x : E, (f x) ^ p := by
  refine (integral_nonneg fun x ↦ Real.rpow_nonneg (hf.nonneg x) p).lt_of_ne' fun h0 ↦ ?_
  have hf0 : f =ᵐ[volume] fun _ ↦ (0 : ℝ) := ((integral_eq_zero_iff_of_nonneg_ae
    (ae_of_all _ fun x ↦ Real.rpow_nonneg (hf.nonneg x) p) hint).mp h0).mono fun x hx ↦
    (Real.rpow_eq_zero (hf.nonneg x) hp.ne').mp hx
  linarith [hf.integral_eq_one, show ∫ x : E, f x = 0 by rw [integral_congr_ae hf0, integral_zero]]

private lemma renyiDiffEntropy_le_barenblattProfile_of_eq_secondMoment {p C : ℝ} {f : E → ℝ}
    (hdim : 0 < Module.finrank ℝ E) (hp0 : 0 < p)
    (hpc : criticalMassExponent (Module.finrank ℝ E) < p) (hp1 : p ≠ 1) (hC : 0 < C)
    (hf : HasFiniteSecondMoment f) (hM : HasFiniteSecondMoment (barenblattProfile p C : E → ℝ))
    (hfp_int : Integrable (fun x : E ↦ (f x) ^ p) volume)
    (hMp_int : Integrable (fun x : E ↦ (barenblattProfile p C x) ^ p) volume)
    (hE_eq : densitySecondMoment f = densitySecondMoment (barenblattProfile p C : E → ℝ)) :
    renyiDiffEntropy p f ≤ renyiDiffEntropy p (barenblattProfile p C : E → ℝ) := by
  set lam := barenblattLambda (Module.finrank ℝ E) p
  have hmu : 0 < barenblattMu (Module.finrank ℝ E) p := (barenblattMu_pos_iff hdim).mpr hpc
  have hpt (x : E) : (p / (p - 1)) * (C - lam * ‖x‖ ^ 2) * (f x - barenblattProfile p C x) ≤
      ((f x) ^ p - (barenblattProfile p C x) ^ p) / (p - 1) := by
    rcases lt_or_gt_of_ne hp1 with hlt | hgt
    · have hMx := barenblattProfile_pos_of_lt_one (E := E) hp0 hlt hmu hC x
      rw [← barenblattProfile_rpow_sub_one hp1
        (pos_sub_barenblattLambda_of_barenblattProfile_pos hp1 hMx).le]
      exact rpow_sub_rpow_ge_tangent hp0 hp1 (hf.1.nonneg x)
        (fun h ↦ absurd h hlt.not_gt) (fun _ ↦ hMx)
    · refine le_trans ?_ (rpow_sub_rpow_ge_tangent hp0 hp1 (hf.1.nonneg x)
        (fun _ ↦ barenblattProfile_nonneg p C x) (fun h ↦ absurd h hgt.not_gt))
      by_cases hcx : 0 ≤ C - lam * ‖x‖ ^ 2
      · rw [barenblattProfile_rpow_sub_one hp1 hcx]
      · have hcx_lt := lt_of_not_ge hcx
        rw [show barenblattProfile p C x = 0 by
            rw [barenblattProfile_of_ne_one hp1, max_eq_right hcx_lt.le,
              Real.zero_rpow (one_div_ne_zero (sub_ne_zero.mpr hp1))],
          Real.zero_rpow (sub_ne_zero.mpr hp1), sub_zero, mul_zero, zero_mul, mul_assoc]
        exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg hp0.le (sub_pos.mpr hgt).le)
          (mul_nonpos_of_nonpos_of_nonneg hcx_lt.le (hf.1.nonneg x))
  have hrew : (fun x : E ↦
      (p / (p - 1)) * (C - lam * ‖x‖ ^ 2) * (f x - barenblattProfile p C x)) =
      fun x ↦ (p / (p - 1)) * (C * (f x - barenblattProfile p C x) -
        lam * (‖x‖ ^ 2 * f x - ‖x‖ ^ 2 * barenblattProfile p C x)) := funext fun _ ↦ by ring
  have hi1 : Integrable (fun x : E ↦ C * (f x - barenblattProfile p C x)) volume :=
    (hf.1.integrable.sub hM.1.integrable).const_mul C
  have hi2 : Integrable
      (fun x : E ↦ lam * (‖x‖ ^ 2 * f x - ‖x‖ ^ 2 * barenblattProfile p C x)) volume :=
    (hf.2.sub hM.2).const_mul lam
  have hint_r : Integrable (fun x : E ↦
      ((f x) ^ p - (barenblattProfile p C x) ^ p) / (p - 1)) volume :=
    (hfp_int.sub hMp_int).div_const _
  have hint_mono := integral_mono (hrew ▸ (hi1.sub hi2).const_mul _) hint_r hpt
  rw [show ∫ x : E, (p / (p - 1)) * (C - lam * ‖x‖ ^ 2) * (f x - barenblattProfile p C x) = 0 by
      rw [hrew, integral_const_mul, integral_sub hi1 hi2, integral_const_mul, integral_const_mul,
        integral_sub hf.1.integrable hM.1.integrable, integral_sub hf.2 hM.2,
        hf.1.integral_eq_one, hM.1.integral_eq_one, ← densitySecondMoment_def,
        ← densitySecondMoment_def, hE_eq]; ring,
    integral_div, integral_sub hfp_int hMp_int] at hint_mono
  have hfp_pos := integral_rpow_pos_of_isProbabilityDensity hp0 hf.1 hfp_int
  have hMp_pos := integral_rpow_pos_of_isProbabilityDensity hp0 hM.1 hMp_int
  rw [renyiDiffEntropy_of_ne_one hp1, renyiDiffEntropy_of_ne_one hp1]
  rcases lt_or_gt_of_ne hp1 with hlt | hgt
  · have h1 := mul_le_mul_of_nonpos_right hint_mono (sub_neg.mpr hlt).le
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hp1), zero_mul] at h1
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hfp_pos (by linarith))
      (inv_nonneg.mpr (sub_pos.mpr hlt).le)
  · have h1 := mul_le_mul_of_nonneg_right hint_mono (sub_pos.mpr hgt).le
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hp1), zero_mul] at h1
    exact mul_le_mul_of_nonpos_left (Real.log_le_log hMp_pos (by linarith))
      (inv_nonpos.mpr (sub_neg.mpr hgt).le)

/-- **Unconditional sharp Rényi–variance optimality of Barenblatt profiles**: for `0 < finrank ℝ E`,
`0 < p` (`p ≠ 1`) with `criticalMassExponent (finrank ℝ E) < p`, `0 < C`, and any probability
density `f` with finite second moment and integrable `p`-th power, `Λ_{n,p}(f) ≤ Λ_{n,p}(M̃_p)`. -/
theorem renyiVarianceFunctional_le_barenblattProfile {p C : ℝ} {f : E → ℝ}
    (hdim : 0 < Module.finrank ℝ E) (hp0 : 0 < p)
    (hpc : criticalMassExponent (Module.finrank ℝ E) < p) (hp1 : p ≠ 1) (hC : 0 < C)
    (hf : HasFiniteSecondMoment f) (hM : HasFiniteSecondMoment (barenblattProfile p C : E → ℝ))
    (hfp_int : Integrable (fun x : E ↦ (f x) ^ p) volume)
    (hMp_int : Integrable (fun x : E ↦ (barenblattProfile p C x) ^ p) volume) :
    renyiVarianceFunctional p f ≤ renyiVarianceFunctional p (barenblattProfile p C : E → ℝ) := by
  have hEf := densitySecondMoment_pos hdim hf; have hEM := densitySecondMoment_pos hdim hM
  have hfp_pos := integral_rpow_pos_of_isProbabilityDensity hp0 hf.1 hfp_int
  set a := Real.sqrt (densitySecondMoment f / densitySecondMoment (barenblattProfile p C : E → ℝ))
  have ha : 0 < a := Real.sqrt_pos.mpr (div_pos hEf hEM)
  have hEa : densitySecondMoment (dilateDensity a f) =
      densitySecondMoment (barenblattProfile p C : E → ℝ) := by
    rw [densitySecondMoment_dilateDensity ha, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg ha.le, Real.rpow_natCast, Real.sq_sqrt (div_nonneg hEf.le hEM.le),
      inv_div, div_mul_cancel₀ _ hEf.ne']
  rw [← renyiVarianceFunctional_dilateDensity ha hp1 hf.1.nonneg hfp_pos hEf,
    renyiVarianceFunctional_def, renyiVarianceFunctional_def, hEa]
  exact sub_le_sub_right (renyiDiffEntropy_le_barenblattProfile_of_eq_secondMoment hdim hp0 hpc hp1
    hC (hasFiniteSecondMoment_dilateDensity ha.ne' hf) hM
    (integrable_rpow_dilateDensity ha p hf.1.nonneg hfp_int) hMp_int hEa) _

/-- **Unconditional sharp Rényi entropy-power-to-moment optimality of Barenblatt profiles**:
`N_p(f) / E(f) ^ (1 + n * (p - 1) / 2) ≤ N_p(M̃_p) / E(M̃_p) ^ (1 + n * (p - 1) / 2)`. -/
theorem renyiEntropyPower_div_secondMoment_rpow_le_barenblattProfile {p C : ℝ} {f : E → ℝ}
    (hdim : 0 < Module.finrank ℝ E) (hp0 : 0 < p)
    (hpc : criticalMassExponent (Module.finrank ℝ E) < p) (hp1 : p ≠ 1) (hC : 0 < C)
    (hf : HasFiniteSecondMoment f) (hM : HasFiniteSecondMoment (barenblattProfile p C : E → ℝ))
    (hfp_int : Integrable (fun x : E ↦ (f x) ^ p) volume)
    (hMp_int : Integrable (fun x : E ↦ (barenblattProfile p C x) ^ p) volume) :
    renyiEntropyPower p f /
        (densitySecondMoment f) ^ (1 + (Module.finrank ℝ E : ℝ) * (p - 1) / 2) ≤
      renyiEntropyPower p (barenblattProfile p C : E → ℝ) /
        (densitySecondMoment (barenblattProfile p C : E → ℝ)) ^
          (1 + (Module.finrank ℝ E : ℝ) * (p - 1) / 2) := by
  rw [renyiEntropyPower_div_secondMoment_rpow_eq_exp_renyiVarianceFunctional p hdim
      (densitySecondMoment_pos hdim hf),
    renyiEntropyPower_div_secondMoment_rpow_eq_exp_renyiVarianceFunctional p hdim
      (densitySecondMoment_pos hdim hM)]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (renyiVarianceFunctional_le_barenblattProfile hdim hp0 hpc hp1 hC hf hM hfp_int hMp_int)
    ((criticalMassExponent_lt_iff hdim).mp hpc).le)
end RenyiVarianceOptimality
end PowerConvexityAndRenyiVarianceOptimality

section SavareToscaniBochnerHessian
/-- Pointwise Savaré–Toscani Bochner–Hessian trace decomposition for `H : Matrix (Fin n) (Fin n) ℝ`
into traceless Frobenius squared norm plus `(1 / n + p - 1) * (trace H) ^ 2`. -/
theorem bochner_hessian_trace_decomp {n : ℕ} (p : ℝ) (H : Matrix (Fin n) (Fin n) ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, H i j ^ 2) + (p - 1) * (Matrix.trace H) ^ 2 =
      (∑ i : Fin n, ∑ j : Fin n,
        (H i j - (Matrix.trace H / (n : ℝ)) * (if i = j then 1 else 0)) ^ 2) +
        (1 / (n : ℝ) + p - 1) * (Matrix.trace H) ^ 2 := by
  by_cases hn : n = 0
  · subst hn; simp
  set T : ℝ := Matrix.trace H
  have hexp (i j : Fin n) :
      (H i j - (T / (n : ℝ)) * (if i = j then 1 else 0)) ^ 2 =
        H i j ^ 2 - 2 * (T / (n : ℝ)) * (if i = j then H i i else 0) +
          (T / (n : ℝ)) ^ 2 * (if i = j then (1 : ℝ) else 0) := by
    by_cases hij : i = j <;> simp [hij]; ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [show (∑ i : Fin n, ∑ j : Fin n, if i = j then H i i else 0) = T by simp [T, Matrix.trace],
    show (∑ i : Fin n, ∑ j : Fin n, if i = j then (1 : ℝ) else 0) = (n : ℝ) by simp]
  field_simp [Nat.cast_ne_zero.mpr hn]; ring

/-- For `n ≥ 1`, `0 ≤ 1 / n + p - 1` iff `sobolevThresholdExponent n ≤ p`. -/
theorem savareToscani_trace_coeff_nonneg_iff {n : ℕ} {p : ℝ} (hn : 1 ≤ n) :
    0 ≤ 1 / (n : ℝ) + p - 1 ↔ sobolevThresholdExponent n ≤ p := by
  rw [sobolevThresholdExponent_of_ne_zero (by omega),
    show 1 / (n : ℝ) + p - 1 = p - ((n : ℝ) - 1) / (n : ℝ) by
      field_simp [(Nat.cast_pos.mpr hn).ne']; ring, sub_nonneg]

/-- For `n ≥ 1` and `sobolevThresholdExponent n ≤ p`, the Bochner–Hessian quadratic form is
nonnegative for every `H : Matrix (Fin n) (Fin n) ℝ`. -/
theorem bochner_hessian_quad_nonneg {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp : sobolevThresholdExponent n ≤ p) (H : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ (∑ i : Fin n, ∑ j : Fin n, H i j ^ 2) + (p - 1) * (Matrix.trace H) ^ 2 := by
  rw [bochner_hessian_trace_decomp]
  exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (mul_nonneg ((savareToscani_trace_coeff_nonneg_iff hn).mpr hp) (sq_nonneg _))

/-- Sharpness counterexample for `n ≥ 3`: there exist `p ∈ (criticalVarianceExponent n,
sobolevThresholdExponent n)` and `H = 1` making the Bochner–Hessian quadratic form negative. -/
theorem exists_gt_criticalVarianceExponent_neg_bochner_hessian_quad {n : ℕ} (hn : 3 ≤ n) :
    ∃ (p : ℝ) (H : Matrix (Fin n) (Fin n) ℝ),
      criticalVarianceExponent n < p ∧ p < sobolevThresholdExponent n ∧
      (∑ i : Fin n, ∑ j : Fin n, H i j ^ 2) + (p - 1) * (Matrix.trace H) ^ 2 < 0 := by
  have hlt := criticalVarianceExponent_lt_sobolevThresholdExponent_of_three_le hn
  set p : ℝ := (criticalVarianceExponent n + sobolevThresholdExponent n) / 2
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_lt : p < sobolevThresholdExponent n := by dsimp only [p]; linarith
  have hneg : 1 / (n : ℝ) + p - 1 < 0 := by
    have h := hp_lt
    rwa [sobolevThresholdExponent_of_ne_zero (by omega), ← sub_neg,
      show p - ((n : ℝ) - 1) / (n : ℝ) = 1 / (n : ℝ) + p - 1 by field_simp [hn0.ne']; ring] at h
  refine ⟨p, (1 : Matrix (Fin n) (Fin n) ℝ), by dsimp only [p]; linarith, hp_lt, ?_⟩
  rw [bochner_hessian_trace_decomp]
  have htr : Matrix.trace (1 : Matrix (Fin n) (Fin n) ℝ) = (n : ℝ) := by simp
  rw [show (∑ i : Fin n, ∑ j : Fin n,
        ((1 : Matrix (Fin n) (Fin n) ℝ) i j -
          (Matrix.trace (1 : Matrix (Fin n) (Fin n) ℝ) / (n : ℝ)) *
            (if i = j then 1 else 0)) ^ 2) = 0 by
      rw [htr, div_self hn0.ne']
      exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
        by_cases hij : i = j <;> simp [Matrix.one_apply, hij], zero_add, htr]
  exact mul_neg_of_neg_of_pos hneg (sq_pos_of_pos hn0)
end SavareToscaniBochnerHessian

section DelPinoDolbeaultAndGagliardoNirenberg
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-- Del Pino–Dolbeault normalized density associated to `u : E → ℝ` and `p > 1 / 2`, guarded to
`0` when `∫ |u| ^ (2 * q) = 0`. -/
def delPinoDolbeaultDensity (p : ℝ) (u : E → ℝ) (x : E) : ℝ :=
  let q := MeasureTheory.delPinoDolbeaultQ p
  if (∫ y, |u y| ^ (2 * q)) = 0 then 0
  else (|u x| / (∫ y, |u y| ^ (2 * q)) ^ (1 / (2 * q))) ^ (2 * q)

theorem delPinoDolbeaultDensity_def (p : ℝ) (u : E → ℝ) (x : E) : delPinoDolbeaultDensity p u x =
    let q := MeasureTheory.delPinoDolbeaultQ p
    if (∫ y, |u y| ^ (2 * q)) = 0 then 0
    else (|u x| / (∫ y, |u y| ^ (2 * q)) ^ (1 / (2 * q))) ^ (2 * q) := rfl

theorem delPinoDolbeaultDensity_of_pos {p : ℝ} {u : E → ℝ}
    (hpos : 0 < ∫ y, |u y| ^ (2 * MeasureTheory.delPinoDolbeaultQ p)) (x : E) :
    delPinoDolbeaultDensity p u x =
      (|u x| / (∫ y, |u y| ^ (2 * MeasureTheory.delPinoDolbeaultQ p)) ^
        (1 / (2 * MeasureTheory.delPinoDolbeaultQ p))) ^
        (2 * MeasureTheory.delPinoDolbeaultQ p) := ite_eq_right_iff.mpr fun h ↦ absurd h hpos.ne'

theorem delPinoDolbeaultDensity_nonneg (p : ℝ) (u : E → ℝ) (x : E) :
    0 ≤ delPinoDolbeaultDensity p u x := by
  rw [delPinoDolbeaultDensity_def]; dsimp only; split_ifs
  · exact le_rfl
  · exact Real.rpow_nonneg (div_nonneg (abs_nonneg _) (Real.rpow_nonneg
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)) _

private lemma delPinoDolbeaultDensity_eq_rpow_div {p : ℝ} {u : E → ℝ} (hp : 1 / 2 < p)
    (hpos : 0 < ∫ y, |u y| ^ (2 * MeasureTheory.delPinoDolbeaultQ p)) (x : E) :
    delPinoDolbeaultDensity p u x =
      |u x| ^ (2 * MeasureTheory.delPinoDolbeaultQ p) /
        ∫ y, |u y| ^ (2 * MeasureTheory.delPinoDolbeaultQ p) := by
  have h2q := (mul_pos two_pos (MeasureTheory.delPinoDolbeaultQ_pos hp)).ne'
  rw [delPinoDolbeaultDensity_of_pos hpos, Real.div_rpow (abs_nonneg _)
    (Real.rpow_nonneg hpos.le _), ← Real.rpow_mul hpos.le, one_div_mul_cancel h2q, Real.rpow_one]

/-- `delPinoDolbeaultDensity p u` is a probability density when `1 / 2 < p` and `|u| ^ (2 * q)`
is integrable with positive integral. -/
theorem isProbabilityDensity_delPinoDolbeaultDensity {p : ℝ} {u : E → ℝ} (hp : 1 / 2 < p)
    (hint : Integrable (fun x : E ↦ |u x| ^ (2 * MeasureTheory.delPinoDolbeaultQ p)) volume)
    (hpos : 0 < ∫ x : E, |u x| ^ (2 * MeasureTheory.delPinoDolbeaultQ p)) :
    IsProbabilityDensity (delPinoDolbeaultDensity p u : E → ℝ) := by
  have hfun : (delPinoDolbeaultDensity p u : E → ℝ) = fun x ↦
      |u x| ^ (2 * MeasureTheory.delPinoDolbeaultQ p) /
        ∫ y, |u y| ^ (2 * MeasureTheory.delPinoDolbeaultQ p) :=
    funext (delPinoDolbeaultDensity_eq_rpow_div hp hpos)
  exact ⟨delPinoDolbeaultDensity_nonneg p u, hfun ▸ hint.div_const _,
    by rw [hfun, integral_div, div_self hpos.ne']⟩

/-- For `1 / 2 < p` and `0 < ∫ |u| ^ (2 * q)`, raising `delPinoDolbeaultDensity p u x` to
`p - 1 / 2` gives `|u x| / (∫ |u| ^ (2 * q)) ^ (1 / (2 * q))`. -/
theorem delPinoDolbeaultDensity_rpow_sub_half {p : ℝ} {u : E → ℝ} (hp : 1 / 2 < p)
    (hpos : 0 < ∫ y, |u y| ^ (2 * MeasureTheory.delPinoDolbeaultQ p)) (x : E) :
    (delPinoDolbeaultDensity p u x) ^ (p - 1 / 2) =
      |u x| / (∫ y, |u y| ^ (2 * MeasureTheory.delPinoDolbeaultQ p)) ^
        (1 / (2 * MeasureTheory.delPinoDolbeaultQ p)) := by
  have h2p : 2 * p - 1 ≠ 0 := by linarith
  rw [delPinoDolbeaultDensity_of_pos hpos,
    ← Real.rpow_mul (div_nonneg (abs_nonneg _) (Real.rpow_nonneg hpos.le _)),
    show 2 * MeasureTheory.delPinoDolbeaultQ p * (p - 1 / 2) = 1 by
      rw [MeasureTheory.delPinoDolbeaultQ_of_ne h2p]; field_simp [h2p], Real.rpow_one]

/-- Evaluation of the `Lᵖ`-power integral of `delPinoDolbeaultDensity p u`. -/
theorem integral_delPinoDolbeaultDensity_rpow {p : ℝ} {u : E → ℝ} (hp : 1 / 2 < p)
    (hpos : 0 < ∫ y, |u y| ^ (2 * MeasureTheory.delPinoDolbeaultQ p)) :
    ∫ x : E, (delPinoDolbeaultDensity p u x) ^ p =
      (∫ x : E, |u x| ^ (MeasureTheory.delPinoDolbeaultQ p + 1)) /
        (∫ y : E, |u y| ^ (2 * MeasureTheory.delPinoDolbeaultQ p)) ^
          ((MeasureTheory.delPinoDolbeaultQ p + 1) / (2 * MeasureTheory.delPinoDolbeaultQ p)) := by
  set q := MeasureTheory.delPinoDolbeaultQ p
  have hq : q ≠ 0 := (MeasureTheory.delPinoDolbeaultQ_pos hp).ne'
  have hp_eq : (q + 1) / (2 * q) = p :=
    MeasureTheory.add_one_div_two_mul_delPinoDolbeaultQ (by linarith)
  have h2qp : 2 * q * p = q + 1 := by rw [← hp_eq]; field_simp [hq]
  rw [show (fun x : E ↦ (delPinoDolbeaultDensity p u x) ^ p) = fun x ↦
      |u x| ^ (q + 1) / (∫ y : E, |u y| ^ (2 * q)) ^ ((q + 1) / (2 * q)) from funext fun x ↦ by
        rw [delPinoDolbeaultDensity_eq_rpow_div hp hpos,
          Real.div_rpow (Real.rpow_nonneg (abs_nonneg _) _) hpos.le,
          ← Real.rpow_mul (abs_nonneg _), h2qp, hp_eq], integral_div]

/-- Exact transformation of `pFisherNumerator` under the Del Pino–Dolbeault density transform for
nonnegative differentiable `u`. -/
theorem pFisherNumerator_delPinoDolbeaultDensity {p : ℝ} {u : E → ℝ} (hp : 1 / 2 < p)
    (hu : ∀ x, 0 ≤ u x) (hdiff : Differentiable ℝ u)
    (hpos : 0 < ∫ y, |u y| ^ (2 * MeasureTheory.delPinoDolbeaultQ p)) :
    pFisherNumerator p (delPinoDolbeaultDensity p u : E → ℝ) =
      4 * p ^ 2 * (MeasureTheory.delPinoDolbeaultQ p) ^ 2 * (∫ x : E, ‖fderiv ℝ u x‖ ^ 2) *
        (∫ y : E, |u y| ^ (2 * MeasureTheory.delPinoDolbeaultQ p)) ^
          (-1 / MeasureTheory.delPinoDolbeaultQ p) := by
  set q := MeasureTheory.delPinoDolbeaultQ p; set I : ℝ := ∫ y : E, |u y| ^ (2 * q)
  have h2p : 2 * p - 1 ≠ 0 := by linarith
  have hq_pos : 0 < q := MeasureTheory.delPinoDolbeaultQ_pos hp
  have hp_eq : (q + 1) / (2 * q) = p := MeasureTheory.add_one_div_two_mul_delPinoDolbeaultQ h2p
  have h2qp : 2 * q * p = q + 1 := by rw [← hp_eq]; field_simp [hq_pos.ne']
  have hfun_p : (fun y : E ↦ (delPinoDolbeaultDensity p u y) ^ p) =
      fun y ↦ I ^ (-p) * (u y) ^ (q + 1) := funext fun y ↦ by
    rw [delPinoDolbeaultDensity_eq_rpow_div hp hpos, abs_of_nonneg (hu y),
      Real.div_rpow (Real.rpow_nonneg (hu y) _) hpos.le, ← Real.rpow_mul (hu y), h2qp,
      div_eq_mul_inv, ← Real.rpow_neg hpos.le, mul_comm]
  have hset : {x : E | 0 < delPinoDolbeaultDensity p u x} = {x : E | 0 < u x} := by
    ext x
    rw [mem_ofPred_eq, mem_ofPred_eq, delPinoDolbeaultDensity_eq_rpow_div hp hpos,
      abs_of_nonneg (hu x), div_pos_iff_of_pos_right hpos]
    exact ⟨fun h ↦ (hu x).lt_of_ne' fun h0 ↦ by
      rw [h0, Real.zero_rpow (mul_pos two_pos hq_pos).ne'] at h; exact lt_irrefl 0 h,
      fun h ↦ Real.rpow_pos_of_pos h _⟩
  have hpt (x : E) (hx : 0 < u x) :
      ‖fderiv ℝ (fun y ↦ (delPinoDolbeaultDensity p u y) ^ p) x‖ ^ 2 /
          delPinoDolbeaultDensity p u x =
        4 * p ^ 2 * q ^ 2 * I ^ (-1 / q) * ‖fderiv ℝ u x‖ ^ 2 := by
    have hd := ((hdiff x).hasFDerivAt.rpow_const (p := q + 1) (Or.inl hx.ne')).const_mul (I ^ (-p))
    rw [hfun_p, hd.fderiv, smul_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      delPinoDolbeaultDensity_eq_rpow_div hp hpos, abs_of_nonneg (hu x)]
    have hupow : ((u x) ^ (q + 1 - 1)) ^ 2 = (u x) ^ (2 * q) := by
      rw [show q + 1 - 1 = q by ring, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hx.le]
      congr 1; push_cast; ring
    have hIpow : (I ^ (-p)) ^ 2 * I = I ^ (-1 / q) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hpos.le, ← Real.rpow_add_one hpos.ne']
      congr 1; rw [show -p * ↑(2 : ℕ) + 1 = -1 / q by
        rw [show q = 1 / (2 * p - 1) from MeasureTheory.delPinoDolbeaultQ_of_ne h2p]
        push_cast; field_simp [h2p]; ring]
    have hu2q_ne : (u x) ^ (2 * q) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
    calc (I ^ (-p) * ((q + 1) * (u x) ^ (q + 1 - 1))) ^ 2 * ‖fderiv ℝ u x‖ ^ 2 /
          ((u x) ^ (2 * q) / I)
        = (q + 1) ^ 2 * ((I ^ (-p)) ^ 2 * I) *
            (((u x) ^ (q + 1 - 1)) ^ 2 / (u x) ^ (2 * q)) * ‖fderiv ℝ u x‖ ^ 2 := by
          field_simp [hpos.ne', hu2q_ne]
      _ = 4 * p ^ 2 * q ^ 2 * I ^ (-1 / q) * ‖fderiv ℝ u x‖ ^ 2 := by
          rw [hIpow, hupow, div_self hu2q_ne, mul_one, ← h2qp]; ring
  have hfderiv_zero (x : E) (hx : x ∉ {y : E | 0 < u y}) : ‖fderiv ℝ u x‖ ^ 2 = 0 := by
    have hux := le_antisymm (not_lt.mp hx) (hu x)
    have hf0 : fderiv ℝ u x = 0 := by
      ext v
      have hmin : IsLocalMin (fun t : ℝ ↦ u (x + t • v)) 0 :=
        Eventually.of_forall fun _ ↦ by dsimp only; rw [zero_smul, add_zero, hux]; exact hu _
      have h0 : x + (0 : ℝ) • v = x := by simp
      have hdg := (HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) (f := fun t : ℝ ↦ x + t • v)
        (h0 ▸ (hdiff x).hasFDerivAt) (by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x)).congr_deriv (by rw [h0])
      rw [← hdg.deriv]; exact hmin.deriv_eq_zero
    simp [hf0]
  rw [pFisherNumerator_def, hset,
    setIntegral_congr_fun (measurableSet_lt measurable_const hdiff.continuous.measurable) hpt,
    integral_const_mul, setIntegral_eq_integral_of_forall_compl_eq_zero hfderiv_zero]; ring

/-- Sharp Del Pino–Dolbeault Gagliardo–Nirenberg constant `(4 * p² * q(p)² / γ) ^ (θ / 2)`. -/
def delPinoDolbeaultGNConst (n : ℕ) (p γ : ℝ) : ℝ :=
  let q := MeasureTheory.delPinoDolbeaultQ p
  let θ := if p < 1 then MeasureTheory.delPinoDolbeaultThetaSub n q
    else MeasureTheory.delPinoDolbeaultThetaSuper n q
  (4 * p ^ 2 * q ^ 2 / γ) ^ (θ / 2)

theorem delPinoDolbeaultGNConst_def (n : ℕ) (p γ : ℝ) : delPinoDolbeaultGNConst n p γ =
    let q := MeasureTheory.delPinoDolbeaultQ p
    let θ := if p < 1 then MeasureTheory.delPinoDolbeaultThetaSub n q
      else MeasureTheory.delPinoDolbeaultThetaSuper n q
    (4 * p ^ 2 * q ^ 2 / γ) ^ (θ / 2) := rfl

theorem delPinoDolbeaultGNConst_of_lt_one {n : ℕ} {p : ℝ} (hp : p < 1) (γ : ℝ) :
    delPinoDolbeaultGNConst n p γ =
      (4 * p ^ 2 * (MeasureTheory.delPinoDolbeaultQ p) ^ 2 / γ) ^
        (MeasureTheory.delPinoDolbeaultThetaSub n (MeasureTheory.delPinoDolbeaultQ p) / 2) := by
  rw [delPinoDolbeaultGNConst_def]; dsimp only; rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h]

theorem delPinoDolbeaultGNConst_of_one_le {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (γ : ℝ) :
    delPinoDolbeaultGNConst n p γ =
      (4 * p ^ 2 * (MeasureTheory.delPinoDolbeaultQ p) ^ 2 / γ) ^
        (MeasureTheory.delPinoDolbeaultThetaSuper n (MeasureTheory.delPinoDolbeaultQ p) / 2) := by
  rw [delPinoDolbeaultGNConst_def]; dsimp only; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp.not_gt]

@[simp, grind =] theorem delPinoDolbeaultGNConst_one (n : ℕ) (γ : ℝ) :
    delPinoDolbeaultGNConst n 1 γ = 1 := by rw [delPinoDolbeaultGNConst_of_one_le le_rfl]; simp

private lemma delPinoDolbeault_integral_eq_scalars {p : ℝ} {u : E → ℝ} (hp : 1 / 2 < p)
    (hu : ∀ x, 0 ≤ u x) (hdiff : Differentiable ℝ u)
    (hA : 0 < ∫ x : E, |u x| ^ (MeasureTheory.delPinoDolbeaultQ p + 1))
    (hB : 0 < ∫ x : E, |u x| ^ (2 * MeasureTheory.delPinoDolbeaultQ p)) :
    let q := MeasureTheory.delPinoDolbeaultQ p
    let A := (∫ x : E, |u x| ^ (q + 1)) ^ (1 / (q + 1))
    let B := (∫ x : E, |u x| ^ (2 * q)) ^ (1 / (2 * q))
    let G := (∫ x : E, ‖fderiv ℝ u x‖ ^ 2) ^ (1 / (2 : ℝ))
    0 < A ∧ 0 < B ∧ 0 ≤ G ∧
      ∫ x : E, (delPinoDolbeaultDensity p u x) ^ p = (A / B) ^ (q + 1) ∧
      pFisherNumerator p (delPinoDolbeaultDensity p u : E → ℝ) =
        4 * p ^ 2 * q ^ 2 * G ^ 2 / B ^ 2 := by
  intro q A B G; have hq : 0 < q := MeasureTheory.delPinoDolbeaultQ_pos hp
  have hA_pos : 0 < A := Real.rpow_pos_of_pos hA _
  have hB_pos : 0 < B := Real.rpow_pos_of_pos hB _
  have hA_pow : A ^ (q + 1) = ∫ x : E, |u x| ^ (q + 1) := by
    dsimp only [A]; rw [← Real.rpow_mul hA.le, one_div_mul_cancel (by linarith), Real.rpow_one]
  have hB_pow : B ^ (2 * q) = ∫ x : E, |u x| ^ (2 * q) := by
    dsimp only [B]; rw [← Real.rpow_mul hB.le, one_div_mul_cancel (by linarith), Real.rpow_one]
  refine ⟨hA_pos, hB_pos, Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _, ?_, ?_⟩
  · rw [integral_delPinoDolbeaultDensity_rpow hp hB, ← hA_pow,
      show (∫ x : E, |u x| ^ (2 * q)) ^ ((q + 1) / (2 * q)) = B ^ (q + 1) by
        rw [← hB_pow, ← Real.rpow_mul hB_pos.le]; congr 1; field_simp [hq.ne'],
      Real.div_rpow hA_pos.le hB_pos.le]
  · rw [pFisherNumerator_delPinoDolbeaultDensity hp hu hdiff hB,
      show (∫ x : E, |u x| ^ (2 * q)) ^ (-1 / q) = (B ^ 2)⁻¹ by
        rw [← hB_pow, ← Real.rpow_mul hB_pos.le,
          show 2 * q * (-1 / q) = -((2 : ℕ) : ℝ) by push_cast; field_simp [hq.ne'],
          Real.rpow_neg hB_pos.le, Real.rpow_natCast], ← div_eq_mul_inv,
      show G ^ 2 = ∫ x : E, ‖fderiv ℝ u x‖ ^ 2 by
        dsimp only [G]
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
        push_cast; norm_num]

/-- Equivalence between the functional `p`-isoperimetric inequality and the subcritical Del
Pino–Dolbeault Gagliardo–Nirenberg inequality (`0 < finrank ℝ E`, `1/2 < p`,
`sobolevThresholdExponent (finrank ℝ E) ≤ p < 1`). -/
theorem pFisherNumerator_delPinoDolbeault_iff_gagliardoNirenberg_sub {p γ : ℝ} {u : E → ℝ}
    (hdim : 0 < Module.finrank ℝ E) (hp_half : 1 / 2 < p)
    (hp_low : sobolevThresholdExponent (Module.finrank ℝ E) ≤ p) (hp_high : p < 1)
    (hu : ∀ x, 0 ≤ u x) (hdiff : Differentiable ℝ u)
    (hA : 0 < ∫ x : E, |u x| ^ (MeasureTheory.delPinoDolbeaultQ p + 1))
    (hB : 0 < ∫ x : E, |u x| ^ (2 * MeasureTheory.delPinoDolbeaultQ p)) (hγ : 0 < γ) :
    let q := MeasureTheory.delPinoDolbeaultQ p
    let θ := MeasureTheory.delPinoDolbeaultThetaSub (Module.finrank ℝ E) q
    let f := delPinoDolbeaultDensity p u
    γ * (∫ x : E, (f x) ^ p) ^
        ((2 + 2 * (Module.finrank ℝ E : ℝ) * (p - 1)) /
          ((Module.finrank ℝ E : ℝ) * (p - 1))) ≤
      pFisherNumerator p f ↔
      (∫ x : E, |u x| ^ (2 * q)) ^ (1 / (2 * q)) ≤
        delPinoDolbeaultGNConst (Module.finrank ℝ E) p γ *
          ((∫ x : E, ‖fderiv ℝ u x‖ ^ 2) ^ (1 / (2 : ℝ))) ^ θ *
          ((∫ x : E, |u x| ^ (q + 1)) ^ (1 / (q + 1))) ^ (1 - θ) := by
  intro q θ f; set n := Module.finrank ℝ E
  obtain ⟨hA_pos, hB_pos, hG_nn, hIf, hJf⟩ :=
    delPinoDolbeault_integral_eq_scalars hp_half hu hdiff hA hB
  have h2p : 0 < 2 * p - 1 := by linarith
  have hq_def : q = 1 / (2 * p - 1) := MeasureTheory.delPinoDolbeaultQ_of_ne h2p.ne'
  have hq1 : 1 < q := by rw [hq_def, one_lt_div h2p]; linarith
  have hqn : 2 < n → q ≤ (n : ℝ) / ((n : ℝ) - 2) := fun hn2 ↦ by
    have hsob := hp_low
    rw [sobolevThresholdExponent_of_ne_zero hdim.ne', div_le_iff₀ (Nat.cast_pos.mpr hdim)] at hsob
    rw [hq_def, div_le_div_iff₀ h2p (sub_pos.mpr (by exact_mod_cast hn2)), one_mul]; linarith
  have hp_val : (q + 1) / (2 * q) = p :=
    MeasureTheory.add_one_div_two_mul_delPinoDolbeaultQ h2p.ne'
  have hequiv := MeasureTheory.delPinoDolbeaultSub_ineq_iff hdim hq1 hqn hA_pos hB_pos hG_nn
    (by positivity : 0 ≤ 4 * p ^ 2 * q ^ 2) hγ
  dsimp only at hequiv; rw [hp_val] at hequiv
  rw [delPinoDolbeaultGNConst_of_lt_one hp_high, hIf, hJf, hequiv]
  set A := (∫ x : E, |u x| ^ (q + 1)) ^ (1 / (q + 1))
  set B := (∫ x : E, |u x| ^ (2 * q)) ^ (1 / (2 * q))
  have hBA : 0 ≤ B / A := div_nonneg hB_pos.le hA_pos.le
  rw [show (A / B) ^ (q + 1) = (B / A) ^ (-(q + 1)) by
      rw [Real.rpow_neg hBA, ← Real.inv_rpow hBA, inv_div], ← Real.rpow_mul hBA,
    show -(q + 1) * ((2 + 2 * (n : ℝ) * (p - 1)) / ((n : ℝ) * (p - 1))) =
        4 * q * (q + 1) / ((n : ℝ) * (q - 1)) * (1 - (n : ℝ) * (1 - p)) by
      have h1 : 1 - p = (q - 1) / (2 * q) := by
        rw [← hp_val]; field_simp [(zero_lt_one.trans hq1).ne']; ring
      have h2 : p - 1 = -(q - 1) / (2 * q) := by rw [neg_div, ← h1]; ring
      rw [h1, h2]
      field_simp [Nat.cast_ne_zero.mpr hdim.ne', (zero_lt_one.trans hq1).ne',
        (sub_pos.mpr hq1).ne']; ring, ← Real.rpow_mul hBA]

/-- Equivalence between the functional `p`-isoperimetric inequality and the supercritical Del
Pino–Dolbeault Gagliardo–Nirenberg inequality (`0 < finrank ℝ E`, `1 < p`). -/
theorem pFisherNumerator_delPinoDolbeault_iff_gagliardoNirenberg_super {p γ : ℝ} {u : E → ℝ}
    (hdim : 0 < Module.finrank ℝ E) (hp : 1 < p) (hu : ∀ x, 0 ≤ u x) (hdiff : Differentiable ℝ u)
    (hA : 0 < ∫ x : E, |u x| ^ (MeasureTheory.delPinoDolbeaultQ p + 1))
    (hB : 0 < ∫ x : E, |u x| ^ (2 * MeasureTheory.delPinoDolbeaultQ p)) (hγ : 0 < γ) :
    let q := MeasureTheory.delPinoDolbeaultQ p
    let θ := MeasureTheory.delPinoDolbeaultThetaSuper (Module.finrank ℝ E) q
    let f := delPinoDolbeaultDensity p u
    γ * (∫ x : E, (f x) ^ p) ^
        ((2 + 2 * (Module.finrank ℝ E : ℝ) * (p - 1)) /
          ((Module.finrank ℝ E : ℝ) * (p - 1))) ≤
      pFisherNumerator p f ↔
      (∫ x : E, |u x| ^ (q + 1)) ^ (1 / (q + 1)) ≤
        delPinoDolbeaultGNConst (Module.finrank ℝ E) p γ *
          ((∫ x : E, ‖fderiv ℝ u x‖ ^ 2) ^ (1 / (2 : ℝ))) ^ θ *
          ((∫ x : E, |u x| ^ (2 * q)) ^ (1 / (2 * q))) ^ (1 - θ) := by
  intro q θ f; set n := Module.finrank ℝ E
  obtain ⟨hA_pos, hB_pos, hG_nn, hIf, hJf⟩ :=
    delPinoDolbeault_integral_eq_scalars (by linarith) hu hdiff hA hB
  set A := (∫ x : E, |u x| ^ (q + 1)) ^ (1 / (q + 1))
  set B := (∫ x : E, |u x| ^ (2 * q)) ^ (1 / (2 * q))
  set G := (∫ x : E, ‖fderiv ℝ u x‖ ^ 2) ^ (1 / (2 : ℝ))
  have h2p : 0 < 2 * p - 1 := by linarith
  have hq0 : 0 < q := MeasureTheory.delPinoDolbeaultQ_pos (by linarith)
  have hq1 : q < 1 := by
    change MeasureTheory.delPinoDolbeaultQ p < 1
    rw [MeasureTheory.delPinoDolbeaultQ_of_ne h2p.ne', div_lt_one h2p]; linarith
  have hθ0 : 0 < θ := MeasureTheory.delPinoDolbeaultThetaSuper_pos hdim hq0 hq1
  have hden : (n : ℝ) - q * ((n : ℝ) - 2) ≠ 0 := by
    have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hdim; nlinarith
  have hp_val : (q + 1) / (2 * q) = p :=
    MeasureTheory.add_one_div_two_mul_delPinoDolbeaultQ h2p.ne'
  have hexp : (q + 1) * ((2 + 2 * (n : ℝ) * (p - 1)) / ((n : ℝ) * (p - 1))) = 2 / θ := by
    rw [show θ = (n : ℝ) * (1 - q) / ((q + 1) * ((n : ℝ) - q * ((n : ℝ) - 2))) from
        MeasureTheory.delPinoDolbeaultThetaSuper_of_ne (by linarith) hden,
      show p - 1 = (1 - q) / (2 * q) by rw [← hp_val]; field_simp [hq0.ne']; ring]
    field_simp [Nat.cast_ne_zero.mpr hdim.ne', hq0.ne', (sub_pos.mpr hq1).ne', hden]; ring
  have hAB : 0 < A / B := div_pos hA_pos hB_pos
  rw [delPinoDolbeaultGNConst_of_one_le hp.le, hIf, hJf, ← Real.rpow_mul hAB.le, hexp,
    MeasureTheory.le_const_div_rpow_iff_mul_div_rpow_le hB_pos hA_pos hG_nn
      (by positivity : 0 ≤ 4 * p ^ 2 * q ^ 2) hγ hθ0,
    show (A / B) ^ (2 / θ) = (A / B) ^ (2 * (1 - θ) / θ) * (A / B) ^ 2 by
      rw [← Real.rpow_two (A / B), ← Real.rpow_add hAB]; congr 1; field_simp [hθ0.ne']; ring,
    show γ * ((A / B) ^ (2 * (1 - θ) / θ) * (A / B) ^ 2) =
      (γ * (A / B) ^ (2 * (1 - θ) / θ)) * (A / B) ^ 2 by ring,
    show 4 * p ^ 2 * q ^ 2 * G ^ 2 / B ^ 2 =
      (4 * p ^ 2 * q ^ 2 * G ^ 2 / A ^ 2) * (A / B) ^ 2 by field_simp [hA_pos.ne', hB_pos.ne'],
    mul_le_mul_iff_left₀ (sq_pos_of_pos hAB)]
end DelPinoDolbeaultAndGagliardoNirenberg

end InformationTheory
end
