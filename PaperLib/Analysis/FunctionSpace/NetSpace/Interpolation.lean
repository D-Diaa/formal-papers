module

public import PaperLib.Analysis.FunctionSpace.NetSpace.Basic
public import PaperLib.Analysis.Interpolation.Reiteration

/-!
# Extended Peetre $K$-Functionals, Quasilinear Interpolation, and General Net Embeddings

This module develops the real interpolation machinery for extended quasi-norms and net spaces:

- `PaperLib.MeasureTheory.eKFunctional` and `PaperLib.MeasureTheory.eRealInterpNorm`: the extended
  Peetre $K$-functional and real interpolation extended functional $(N_0, N_1)_{\theta, q}$ on
  arbitrary real vector spaces, together with compatibility with
  `TauCeti.CompatibleCouple.kMethodENorm` for `PaperLib.MeasureTheory.netCouple`.
- `PaperLib.MeasureTheory.eNetNorm_le_const_mul_eRealInterpNorm`: Nursultanov's general net-space
  embedding $(N_{p_0, q_0}(M), N_{p_1, q_1}(M))_{\theta, q} \hookrightarrow N_{p, q}(M)$ for an
  arbitrary net $M$, $0 < p_0, p_1 \le \infty$ ($1 / p_0 \ne 1 / p_1$),
  $0 < q_0, q_1, q \le \infty$, and $0 < \theta < 1$.
- `PaperLib.MeasureTheory.eRealInterpNorm_linear_le`,
  `PaperLib.MeasureTheory.eRealInterpNorm_quasilinear_le`, and
  `PaperLib.MeasureTheory.eRealInterpNorm_eNetFullNorm_quasilinear_le`: linear and quasilinear
  operator interpolation for extended quasi-norms and net spaces.

## Main definitions

- `PaperLib.MeasureTheory.eKFunctional`, `PaperLib.MeasureTheory.eRealInterpNorm`,
  `PaperLib.MeasureTheory.eNetFullNorm`

## Main results

- `PaperLib.MeasureTheory.eRealInterpNorm_eNetFullNorm_eq_kMethodENorm`
- `PaperLib.MeasureTheory.eNetNorm_le_const_mul_eRealInterpNorm`
- `PaperLib.MeasureTheory.eRealInterpNorm_quasilinear_le`

## References

- E. D. Nursultanov, *Net spaces and inequalities of Hardy–Littlewood type*, Sb. Math. 189 (1998),
  no. 3, 399–419, DOI: `10.1070/sm1998v189n03abeh000309`.
- E. Nursultanov and S. Tikhonov, *Net spaces and boundedness of integral operators*, J. Geom.
  Anal. 21 (2011), no. 4, 950–981, DOI: `10.1007/s12220-010-9175-7`.
- J. Bergh and J. Löfström, *Interpolation Spaces*, Springer, Berlin, 1976.
- C. Bennett and R. Sharpley, *Interpolation of Operators*, Elsevier, 1988,
  DOI: `10.1016/s0079-8169(08)x6053-2`.
-/

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace PaperLib.MeasureTheory

public section

private theorem eLpNorm_ennreal_const_mul {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    (c : ℝ≥0∞) {f : α → ℝ≥0∞} (hf : AEStronglyMeasurable f μ) (q : ℝ≥0∞) :
    eLpNorm (fun t ↦ c * f t) q μ = c * eLpNorm f q μ := by
  have hmul : AEStronglyMeasurable (fun t ↦ c * f t) μ :=
    (hf.aemeasurable.const_mul c).aestronglyMeasurable
  rcases eq_or_ne q 0 with rfl | hq0
  · rw [eLpNorm_exponent_zero hmul, eLpNorm_exponent_zero hf, mul_zero]
  rcases eq_or_ne q ∞ with rfl | hq_top
  · rw [eLpNorm_exponent_top hmul, eLpNorm_exponent_top hf, eLpNormEssSup, eLpNormEssSup]
    simp only [eNorm_eq_self]
    exact ENNReal.essSup_const_mul
  · have hr : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hmul,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hf]
    simp only [eNorm_eq_self, ENNReal.mul_rpow_of_nonneg _ _ hr.le]
    rw [lintegral_const_mul'' _ (hf.aemeasurable.pow_const _),
      ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.2 hr).le,
      ← ENNReal.rpow_mul, mul_one_div_cancel hr.ne', ENNReal.rpow_one]

/-! ### 1. Extended Peetre $K$-Functional and Real Interpolation Functional -/

section ExtendedKFunctional

variable {E : Type*}

/-- Extended Peetre $K$-functional
`K(t, x; N₀, N₁) = inf { N₀(x₀) + t N₁(x₁) : x₀ + x₁ = x } ∈ [0, ∞]`. -/
@[expose] noncomputable def eKFunctional [Add E] (N₀ N₁ : E → ℝ≥0∞) (t : ℝ) (x : E) : ℝ≥0∞ :=
  ⨅ (x₀ : E) (x₁ : E) (_ : x₀ + x₁ = x), N₀ x₀ + ENNReal.ofReal t * N₁ x₁

theorem eKFunctional_def [Add E] (N₀ N₁ : E → ℝ≥0∞) (t : ℝ) (x : E) :
    eKFunctional N₀ N₁ t x =
      ⨅ (x₀ : E) (x₁ : E) (_ : x₀ + x₁ = x), N₀ x₀ + ENNReal.ofReal t * N₁ x₁ :=
  rfl

/-- Real interpolation extended functional
`‖x‖_{(N₀, N₁)_{θ, q}} = ‖t ↦ t ^ (-θ) K(t, x; N₀, N₁)‖_{L^q(dt / t)}`. -/
@[expose] noncomputable def eRealInterpNorm [Add E] (N₀ N₁ : E → ℝ≥0∞) (θ : ℝ) (q : ℝ≥0∞)
    (x : E) : ℝ≥0∞ :=
  eLpNorm (fun t : ℝ ↦ ENNReal.ofReal (t ^ (-θ)) * eKFunctional N₀ N₁ t x)
    q TauCeti.multHaar

theorem eRealInterpNorm_def [Add E] (N₀ N₁ : E → ℝ≥0∞) (θ : ℝ) (q : ℝ≥0∞) (x : E) :
    eRealInterpNorm N₀ N₁ θ q x =
      eLpNorm (fun t : ℝ ↦ ENNReal.ofReal (t ^ (-θ)) * eKFunctional N₀ N₁ t x)
        q TauCeti.multHaar :=
  rfl

theorem eKFunctional_le [Add E] {N₀ N₁ : E → ℝ≥0∞} {t : ℝ} {x x₀ x₁ : E}
    (h : x₀ + x₁ = x) :
    eKFunctional N₀ N₁ t x ≤ N₀ x₀ + ENNReal.ofReal t * N₁ x₁ :=
  iInf₂_le_of_le x₀ x₁ (iInf_le_of_le h le_rfl)

theorem le_eKFunctional_iff [Add E] {N₀ N₁ : E → ℝ≥0∞} {t : ℝ} {x : E} {r : ℝ≥0∞} :
    r ≤ eKFunctional N₀ N₁ t x ↔
      ∀ x₀ x₁, x₀ + x₁ = x → r ≤ N₀ x₀ + ENNReal.ofReal t * N₁ x₁ := by
  simp only [eKFunctional, le_iInf_iff]

theorem eKFunctional_lt_iff [Add E] {N₀ N₁ : E → ℝ≥0∞} {t : ℝ} {x : E} {r : ℝ≥0∞} :
    eKFunctional N₀ N₁ t x < r ↔
      ∃ x₀ x₁, x₀ + x₁ = x ∧ N₀ x₀ + ENNReal.ofReal t * N₁ x₁ < r := by
  simp only [eKFunctional, iInf_lt_iff, exists_prop]

theorem eKFunctional_mono_right [Add E] (N₀ N₁ : E → ℝ≥0∞) (x : E) :
    Monotone (fun t : ℝ ↦ eKFunctional N₀ N₁ t x) := fun _ _ hst ↦
  le_eKFunctional_iff.2 fun _ _ h ↦ (eKFunctional_le h).trans (by gcongr)

@[fun_prop]
theorem measurable_eKFunctional [Add E] (N₀ N₁ : E → ℝ≥0∞) (x : E) :
    Measurable (fun t : ℝ ↦ eKFunctional N₀ N₁ t x) :=
  (eKFunctional_mono_right N₀ N₁ x).measurable

theorem eKFunctional_mono [Add E] {N₀ N₁ M₀ M₁ : E → ℝ≥0∞}
    (h₀ : ∀ x, N₀ x ≤ M₀ x) (h₁ : ∀ x, N₁ x ≤ M₁ x) (t : ℝ) (x : E) :
    eKFunctional N₀ N₁ t x ≤ eKFunctional M₀ M₁ t x :=
  le_eKFunctional_iff.2 fun x₀ x₁ h ↦
    (eKFunctional_le h).trans (add_le_add (h₀ x₀) (mul_le_mul_of_nonneg_left (h₁ x₁) zero_le))

theorem eRealInterpNorm_mono [Add E] {N₀ N₁ M₀ M₁ : E → ℝ≥0∞}
    (h₀ : ∀ x, N₀ x ≤ M₀ x) (h₁ : ∀ x, N₁ x ≤ M₁ x) (θ : ℝ) (q : ℝ≥0∞) (x : E) :
    eRealInterpNorm N₀ N₁ θ q x ≤ eRealInterpNorm M₀ M₁ θ q x := by
  refine eLpNorm_mono_eNorm
    ((ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).mul
      (measurable_eKFunctional N₀ N₁ x)).aestronglyMeasurable
    fun t ↦ ?_
  simp only [eNorm_eq_self]
  gcongr
  exact eKFunctional_mono h₀ h₁ t x

theorem eKFunctional_mul_le_mul [Add E] (N₀ N₁ : E → ℝ≥0∞) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (x : E) :
    ENNReal.ofReal s * eKFunctional N₀ N₁ t x ≤ ENNReal.ofReal t * eKFunctional N₀ N₁ s x := by
  rcases eq_or_lt_of_le (hs.trans hst) with rfl | ht
  · have hs0 : s = 0 := le_antisymm hst hs
    simp [hs0]
  · rw [mul_comm (ENNReal.ofReal t),
      ← ENNReal.div_le_iff (ENNReal.ofReal_pos.2 ht).ne' ENNReal.ofReal_ne_top]
    refine le_eKFunctional_iff.2 fun x₀ x₁ h ↦ ?_
    rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.2 ht).ne' ENNReal.ofReal_ne_top,
      mul_comm _ (ENNReal.ofReal t)]
    calc ENNReal.ofReal s * eKFunctional N₀ N₁ t x
        ≤ ENNReal.ofReal s * (N₀ x₀ + ENNReal.ofReal t * N₁ x₁) :=
          mul_le_mul_of_nonneg_left (eKFunctional_le h) zero_le
      _ = ENNReal.ofReal s * N₀ x₀ + ENNReal.ofReal t * (ENNReal.ofReal s * N₁ x₁) := by ring
      _ ≤ ENNReal.ofReal t * N₀ x₀ + ENNReal.ofReal t * (ENNReal.ofReal s * N₁ x₁) := by
          gcongr
      _ = ENNReal.ofReal t * (N₀ x₀ + ENNReal.ofReal s * N₁ x₁) := by ring

@[simp]
theorem eKFunctional_zero [AddZeroClass E] {N₀ N₁ : E → ℝ≥0∞}
    (h₀ : N₀ 0 = 0) (h₁ : N₁ 0 = 0) (t : ℝ) :
    eKFunctional N₀ N₁ t (0 : E) = 0 :=
  le_antisymm ((eKFunctional_le (add_zero (0 : E))).trans_eq (by simp [h₀, h₁])) zero_le

@[simp]
theorem eRealInterpNorm_zero [AddZeroClass E] {N₀ N₁ : E → ℝ≥0∞}
    (h₀ : N₀ 0 = 0) (h₁ : N₁ 0 = 0) (θ : ℝ) (q : ℝ≥0∞) :
    eRealInterpNorm N₀ N₁ θ q (0 : E) = 0 := by
  simp [eRealInterpNorm, eKFunctional_zero h₀ h₁]

theorem eKFunctional_fst_le [AddZeroClass E] {N₀ N₁ : E → ℝ≥0∞} (h₁ : N₁ 0 = 0)
    (t : ℝ) (x : E) :
    eKFunctional N₀ N₁ t x ≤ N₀ x :=
  (eKFunctional_le (add_zero x)).trans_eq (by simp [h₁])

theorem eKFunctional_snd_le [AddZeroClass E] {N₀ N₁ : E → ℝ≥0∞} (h₀ : N₀ 0 = 0)
    (t : ℝ) (x : E) :
    eKFunctional N₀ N₁ t x ≤ ENNReal.ofReal t * N₁ x :=
  (eKFunctional_le (zero_add x)).trans_eq (by simp [h₀])

theorem eKFunctional_smul [AddCommGroup E] [Module ℝ E] {N₀ N₁ : E → ℝ≥0∞}
    (h₀_zero : N₀ 0 = 0) (h₁_zero : N₁ 0 = 0)
    (h₀_smul : ∀ (c : ℝ) (x : E), N₀ (c • x) = ‖c‖ₑ * N₀ x)
    (h₁_smul : ∀ (c : ℝ) (x : E), N₁ (c • x) = ‖c‖ₑ * N₁ x)
    (c : ℝ) (t : ℝ) (x : E) :
    eKFunctional N₀ N₁ t (c • x) = ‖c‖ₑ * eKFunctional N₀ N₁ t x := by
  by_cases hc : c = 0
  · subst hc
    simp [zero_smul, eKFunctional_zero h₀_zero h₁_zero]
  · have hc_ne0 : ‖c‖ₑ ≠ 0 := by simp [hc]
    have hc_ne_top : ‖c‖ₑ ≠ ∞ := eNorm_ne_top
    have hcinv : ‖c⁻¹‖ₑ = ‖c‖ₑ⁻¹ := by
      simp [Real.eNorm_eq_ofReal_abs, abs_inv, ENNReal.ofReal_inv_of_pos (abs_pos.2 hc)]
    refine le_antisymm ?_ ?_
    · rw [mul_comm ‖c‖ₑ, ← ENNReal.div_le_iff hc_ne0 hc_ne_top]
      refine le_eKFunctional_iff.2 fun x₀ x₁ h ↦ ?_
      rw [ENNReal.div_le_iff hc_ne0 hc_ne_top, mul_comm _ ‖c‖ₑ]
      have hsmul : c • x₀ + c • x₁ = c • x := by rw [← smul_add, h]
      exact (eKFunctional_le (N₀ := N₀) (N₁ := N₁) hsmul).trans_eq <| by
        rw [h₀_smul, h₁_smul, mul_left_comm (ENNReal.ofReal t), ← mul_add]
    · refine le_eKFunctional_iff.2 fun y₀ y₁ h ↦ ?_
      rw [ENNReal.mul_le_iff_le_inv hc_ne0 hc_ne_top]
      have hinv : c⁻¹ • y₀ + c⁻¹ • y₁ = x := by
        rw [← smul_add, h, inv_smul_smul₀ hc]
      refine (eKFunctional_le (N₀ := N₀) (N₁ := N₁) hinv).trans_eq ?_
      rw [h₀_smul, h₁_smul, hcinv, mul_left_comm (ENNReal.ofReal t), ← mul_add]

theorem eRealInterpNorm_smul [AddCommGroup E] [Module ℝ E] {N₀ N₁ : E → ℝ≥0∞}
    (h₀_zero : N₀ 0 = 0) (h₁_zero : N₁ 0 = 0)
    (h₀_smul : ∀ (c : ℝ) (x : E), N₀ (c • x) = ‖c‖ₑ * N₀ x)
    (h₁_smul : ∀ (c : ℝ) (x : E), N₁ (c • x) = ‖c‖ₑ * N₁ x)
    (c : ℝ) (θ : ℝ) (q : ℝ≥0∞) (x : E) :
    eRealInterpNorm N₀ N₁ θ q (c • x) = ‖c‖ₑ * eRealInterpNorm N₀ N₁ θ q x := by
  set F : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (t ^ (-θ)) * eKFunctional N₀ N₁ t x
  have hmeas_F : Measurable F :=
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).mul
      (measurable_eKFunctional N₀ N₁ x)
  have hmeas : AEStronglyMeasurable F TauCeti.multHaar := hmeas_F.aestronglyMeasurable
  have heq : (fun t : ℝ ↦ ENNReal.ofReal (t ^ (-θ)) * eKFunctional N₀ N₁ t (c • x)) =
      fun t : ℝ ↦ ‖c‖ₑ * F t := by
    ext t
    rw [eKFunctional_smul h₀_zero h₁_zero h₀_smul h₁_smul]
    dsimp only [F]
    ring
  rw [eRealInterpNorm, heq, eRealInterpNorm, eLpNorm_ennreal_const_mul ‖c‖ₑ hmeas q]

/-- Quasi-triangle constant `max(1, 2 ^ (1 / q - 1))` for `L^q` (`0 < q ≤ ∞`). -/
@[expose] noncomputable def netQuasiConst (q : ℝ≥0∞) : ℝ :=
  if 1 ≤ q then 1 else (2 : ℝ) ^ (1 / q.toReal - 1)

theorem one_le_netQuasiConst {q : ℝ≥0∞} (hq : q ≠ 0) : 1 ≤ netQuasiConst q := by
  by_cases hq1 : 1 ≤ q
  · simp [netQuasiConst, hq1]
  · have hq_top : q ≠ ∞ := (le_of_not_ge hq1 |>.trans_lt ENNReal.one_lt_top).ne
    have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq hq_top
    have hq_le : q.toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (le_of_not_ge hq1)
    have hexp : 0 ≤ 1 / q.toReal - 1 := sub_nonneg.2 (one_le_one_div hq_pos hq_le)
    simp only [netQuasiConst, hq1, ↓reduceIte]
    exact Real.one_le_rpow one_le_two hexp

/-- Quasi-triangle inequality for `eLpNorm` on `ℝ≥0∞`-valued functions for any `0 < q ≤ ∞`. -/
theorem eLpNorm_add_quasi_le {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    {F G : α → ℝ≥0∞} (hF : AEStronglyMeasurable F μ) (hG : AEStronglyMeasurable G μ)
    {q : ℝ≥0∞} (hq : q ≠ 0) :
    eLpNorm (F + G) q μ ≤ ENNReal.ofReal (netQuasiConst q) * (eLpNorm F q μ + eLpNorm G q μ) := by
  rcases le_total 1 q with hq1 | hq1
  · simp only [netQuasiConst, hq1, ↓reduceIte, ENNReal.ofReal_one, one_mul]
    exact eLpNorm_add_le hq1
  · rcases eq_or_lt_of_le hq1 with rfl | hq_lt
    · simp only [netQuasiConst, le_rfl, ↓reduceIte, ENNReal.ofReal_one, one_mul]
      exact eLpNorm_add_le le_rfl
    · have hnot : ¬ (1 ≤ q) := hq_lt.not_ge
      simp only [netQuasiConst, hnot, ↓reduceIte]
      have hq_top : q ≠ ∞ := (hq_lt.trans ENNReal.one_lt_top).ne
      have hr : 0 < q.toReal := ENNReal.toReal_pos hq hq_top
      have hr_le : q.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hq1
      have hsum_meas : AEStronglyMeasurable (F + G) μ := hF.add hG
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq hq_top hsum_meas,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hq hq_top hF,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hq hq_top hG]
      simp only [eNorm_eq_self, Pi.add_apply]
      have hint_le : ∫⁻ t, (F t + G t) ^ q.toReal ∂μ ≤
          ∫⁻ t, F t ^ q.toReal ∂μ + ∫⁻ t, G t ^ q.toReal ∂μ := by
        rw [← lintegral_add_left' (hF.aemeasurable.pow_const _)]
        exact lintegral_mono fun t ↦ ENNReal.rpow_add_le_add_rpow _ _ hr.le hr_le
      have hrpow := ENNReal.rpow_le_rpow hint_le (one_div_pos.2 hr).le
      have hAB := ENNReal.rpow_add_le_mul_rpow_add_rpow
        (∫⁻ t, F t ^ q.toReal ∂μ) (∫⁻ t, G t ^ q.toReal ∂μ) (one_le_one_div hr hr_le)
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ENNReal.ofReal_rpow_of_pos zero_lt_two] at hAB
      exact hrpow.trans hAB

theorem eKFunctional_quasi_add_le [AddCommMonoid E] {N₀ N₁ : E → ℝ≥0∞} {κ : ℝ}
    (h₀_add : ∀ x y : E, N₀ (x + y) ≤ ENNReal.ofReal κ * (N₀ x + N₀ y))
    (h₁_add : ∀ x y : E, N₁ (x + y) ≤ ENNReal.ofReal κ * (N₁ x + N₁ y))
    (t : ℝ) (x y : E) :
    eKFunctional N₀ N₁ t (x + y) ≤
      ENNReal.ofReal κ * (eKFunctional N₀ N₁ t x + eKFunctional N₀ N₁ t y) := by
  rcases le_or_gt κ 0 with hκ | hκ
  · have hκ0 : ENNReal.ofReal κ = 0 := ENNReal.ofReal_of_nonpos hκ
    have hN₀_0 : N₀ (x + y) = 0 := by simpa [hκ0] using h₀_add (x + y) 0
    have hN₁_0 : N₁ 0 = 0 := by simpa [hκ0] using h₁_add 0 0
    exact (eKFunctional_le (add_zero (x + y))).trans_eq (by simp [hN₀_0, hN₁_0, hκ0])
  · have hκ_ne0 : ENNReal.ofReal κ ≠ 0 := (ENNReal.ofReal_pos.2 hκ).ne'
    have hκ_netop : ENNReal.ofReal κ ≠ ∞ := ENNReal.ofReal_ne_top
    rw [mul_comm (ENNReal.ofReal κ), ← ENNReal.div_le_iff hκ_ne0 hκ_netop]
    refine ENNReal.le_of_forall_pos_le_add fun ε hε hfin ↦ ?_
    obtain ⟨hfin_x, hfin_y⟩ := ENNReal.add_lt_top.1 hfin
    have hε2 : (0 : ℝ≥0∞) < ε / 2 := ENNReal.half_pos (ENNReal.coe_pos.2 hε).ne'
    obtain ⟨x₀, x₁, hx, hlt_x⟩ :=
      eKFunctional_lt_iff.1 (ENNReal.lt_add_right hfin_x.ne hε2.ne')
    obtain ⟨y₀, y₁, hy, hlt_y⟩ :=
      eKFunctional_lt_iff.1 (ENNReal.lt_add_right hfin_y.ne hε2.ne')
    have hsum : (x₀ + y₀) + (x₁ + y₁) = x + y := by
      rw [← hx, ← hy]
      abel
    rw [ENNReal.div_le_iff hκ_ne0 hκ_netop, mul_comm _ (ENNReal.ofReal κ)]
    calc eKFunctional N₀ N₁ t (x + y)
        ≤ N₀ (x₀ + y₀) + ENNReal.ofReal t * N₁ (x₁ + y₁) := eKFunctional_le hsum
      _ ≤ ENNReal.ofReal κ * (N₀ x₀ + N₀ y₀) +
            ENNReal.ofReal t * (ENNReal.ofReal κ * (N₁ x₁ + N₁ y₁)) :=
          add_le_add (h₀_add x₀ y₀) (mul_le_mul_of_nonneg_left (h₁_add x₁ y₁) zero_le)
      _ = ENNReal.ofReal κ * ((N₀ x₀ + ENNReal.ofReal t * N₁ x₁) +
            (N₀ y₀ + ENNReal.ofReal t * N₁ y₁)) := by ring
      _ ≤ ENNReal.ofReal κ * ((eKFunctional N₀ N₁ t x + ε / 2) +
            (eKFunctional N₀ N₁ t y + ε / 2)) := by
          gcongr
      _ = ENNReal.ofReal κ * (eKFunctional N₀ N₁ t x + eKFunctional N₀ N₁ t y + ε) := by
          rw [add_add_add_comm, ENNReal.add_halves]

theorem eRealInterpNorm_quasi_add_le [AddCommMonoid E] {N₀ N₁ : E → ℝ≥0∞} {κ : ℝ}
    (hκ : 0 ≤ κ)
    (h₀_add : ∀ x y : E, N₀ (x + y) ≤ ENNReal.ofReal κ * (N₀ x + N₀ y))
    (h₁_add : ∀ x y : E, N₁ (x + y) ≤ ENNReal.ofReal κ * (N₁ x + N₁ y))
    (θ : ℝ) {q : ℝ≥0∞} (hq : q ≠ 0) (x y : E) :
    eRealInterpNorm N₀ N₁ θ q (x + y) ≤
      ENNReal.ofReal (κ * netQuasiConst q) *
        (eRealInterpNorm N₀ N₁ θ q x + eRealInterpNorm N₀ N₁ θ q y) := by
  have hmeas_xy : AEStronglyMeasurable
      (fun t : ℝ ↦ ENNReal.ofReal (t ^ (-θ)) * eKFunctional N₀ N₁ t (x + y)) TauCeti.multHaar :=
    ((ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).mul
      (measurable_eKFunctional N₀ N₁ (x + y))).aestronglyMeasurable
  have hmeas_x : AEStronglyMeasurable
      (fun t : ℝ ↦ ENNReal.ofReal (t ^ (-θ)) * eKFunctional N₀ N₁ t x) TauCeti.multHaar :=
    ((ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).mul
      (measurable_eKFunctional N₀ N₁ x)).aestronglyMeasurable
  have hmeas_y : AEStronglyMeasurable
      (fun t : ℝ ↦ ENNReal.ofReal (t ^ (-θ)) * eKFunctional N₀ N₁ t y) TauCeti.multHaar :=
    ((ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).mul
      (measurable_eKFunctional N₀ N₁ y)).aestronglyMeasurable
  have hmono : eRealInterpNorm N₀ N₁ θ q (x + y) ≤
      ENNReal.ofReal κ * eLpNorm
        ((fun t : ℝ ↦ ENNReal.ofReal (t ^ (-θ)) * eKFunctional N₀ N₁ t x) +
          fun t : ℝ ↦ ENNReal.ofReal (t ^ (-θ)) * eKFunctional N₀ N₁ t y)
        q TauCeti.multHaar := by
    rw [← eLpNorm_ennreal_const_mul (ENNReal.ofReal κ) (hmeas_x.add hmeas_y) q]
    refine eLpNorm_mono_eNorm hmeas_xy fun t ↦ ?_
    simp only [eNorm_eq_self, Pi.add_apply]
    calc ENNReal.ofReal (t ^ (-θ)) * eKFunctional N₀ N₁ t (x + y)
        ≤ ENNReal.ofReal (t ^ (-θ)) *
            (ENNReal.ofReal κ * (eKFunctional N₀ N₁ t x + eKFunctional N₀ N₁ t y)) :=
          mul_le_mul_of_nonneg_left (eKFunctional_quasi_add_le h₀_add h₁_add t x y) zero_le
      _ = ENNReal.ofReal κ * (ENNReal.ofReal (t ^ (-θ)) * eKFunctional N₀ N₁ t x +
            ENNReal.ofReal (t ^ (-θ)) * eKFunctional N₀ N₁ t y) := by ring
  refine hmono.trans
    ((mul_le_mul_of_nonneg_left (eLpNorm_add_quasi_le hmeas_x hmeas_y hq) zero_le).trans_eq ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul hκ]
  rfl

/-- Pointwise dominance `r ^ (-θ) K(r, x) ≤ ((1 - θ) σ) ^ (1 / σ) ‖x‖_{(N₀, N₁)_{θ, σ}}` for
`θ ∈ (0, 1)` and `0 < σ < ∞`. -/
theorem rpow_neg_mul_eKFunctional_le_const_mul_eRealInterpNorm [AddZeroClass E]
    (N₀ N₁ : E → ℝ≥0∞) {θ : ℝ} (hθ : θ ∈ Ioo 0 1) {σ : ℝ} (hσ : 0 < σ)
    {r : ℝ} (hr : 0 < r) (x : E) :
    ENNReal.ofReal (r ^ (-θ)) * eKFunctional N₀ N₁ r x ≤
      ENNReal.ofReal (((1 - θ) * σ) ^ (1 / σ)) *
        eRealInterpNorm N₀ N₁ θ (ENNReal.ofReal σ) x := by
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ.2
  have hpow_pos : 0 < (1 - θ) * σ := mul_pos h1θ hσ
  have hσ_ne0 : ENNReal.ofReal σ ≠ 0 := (ENNReal.ofReal_pos.2 hσ).ne'
  have hσ_netop : ENNReal.ofReal σ ≠ ∞ := ENNReal.ofReal_ne_top
  have hσ_eq : (ENNReal.ofReal σ).toReal = σ := ENNReal.toReal_ofReal hσ.le
  set F : ℝ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal (s ^ (-θ)) * eKFunctional N₀ N₁ s x
  have hmeas : AEStronglyMeasurable F TauCeti.multHaar :=
    ((ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).mul
      (measurable_eKFunctional N₀ N₁ x)).aestronglyMeasurable
  rw [eRealInterpNorm, eLpNorm_eq_lintegral_rpow_eNorm_toReal hσ_ne0 hσ_netop hmeas, hσ_eq]
  simp only [eNorm_eq_self]
  have hint_s : ∫⁻ s in Ioo (0 : ℝ) r, ENNReal.ofReal (s ^ ((1 - θ) * σ - 1)) ∂volume =
      ENNReal.ofReal (((1 - θ) * σ)⁻¹ * r ^ ((1 - θ) * σ)) := by
    have hderiv : ∀ s ∈ Ioo (0 : ℝ) r, HasDerivAt
        (fun u : ℝ ↦ ((1 - θ) * σ)⁻¹ * u ^ ((1 - θ) * σ)) (s ^ ((1 - θ) * σ - 1)) s := by
      intro s hs
      have h1 := (Real.hasDerivAt_rpow_const (p := (1 - θ) * σ) (Or.inl hs.1.ne')).const_mul
        ((1 - θ) * σ)⁻¹
      convert h1 using 1
      field_simp
    have hcont : ContinuousOn (fun u : ℝ ↦ ((1 - θ) * σ)⁻¹ * u ^ ((1 - θ) * σ)) (Icc 0 r) :=
      continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hpow_pos.le)
    have ht0 : Tendsto (fun u : ℝ ↦ ((1 - θ) * σ)⁻¹ * u ^ ((1 - θ) * σ))
        (𝓝[>] 0) (𝓝 (((1 - θ) * σ)⁻¹ * (0 : ℝ) ^ ((1 - θ) * σ))) :=
      (hcont 0 (left_mem_Icc.2 hr.le)).mono_left
        (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT hr) Ioo_subset_Icc_self))
    have htr : Tendsto (fun u : ℝ ↦ ((1 - θ) * σ)⁻¹ * u ^ ((1 - θ) * σ))
        (𝓝[<] r) (𝓝 (((1 - θ) * σ)⁻¹ * r ^ ((1 - θ) * σ))) :=
      (hcont r (right_mem_Icc.2 hr.le)).mono_left
        (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT hr) Ioo_subset_Icc_self))
    have hint_on : IntervalIntegrable (fun s : ℝ ↦ s ^ ((1 - θ) * σ - 1)) volume 0 r :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have hint_val : ∫ s in (0 : ℝ)..r, s ^ ((1 - θ) * σ - 1) =
        ((1 - θ) * σ)⁻¹ * r ^ ((1 - θ) * σ) - ((1 - θ) * σ)⁻¹ * (0 : ℝ) ^ ((1 - θ) * σ) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hr hderiv hint_on ht0 htr
    rw [Real.zero_rpow hpow_pos.ne', mul_zero, sub_zero] at hint_val
    have hint_ioo : IntegrableOn (fun s : ℝ ↦ s ^ ((1 - θ) * σ - 1)) (Ioo 0 r) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hr.le).1 hint_on
    rw [← ofReal_integral_eq_lintegral_ofReal hint_ioo
        ((ae_restrict_iff' measurableSet_Ioo).2
          (Eventually.of_forall fun s (hs : s ∈ Ioo (0 : ℝ) r) ↦
            Real.rpow_nonneg hs.1.le _)),
      ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hr.le, hint_val]
  have hdiv_rpow : ∀ u : ℝ, 0 < u →
      (eKFunctional N₀ N₁ u x / ENNReal.ofReal u) ^ σ =
        ENNReal.ofReal (u ^ (-σ)) * eKFunctional N₀ N₁ u x ^ σ := by
    intro u hu
    rw [div_eq_mul_inv, ENNReal.mul_rpow_of_nonneg _ _ hσ.le,
      ← ENNReal.ofReal_inv_of_pos hu, ENNReal.ofReal_rpow_of_pos (inv_pos.2 hu),
      Real.inv_rpow hu.le, ← Real.rpow_neg hu.le, mul_comm]
  have hmono : (ENNReal.ofReal (r ^ (-θ)) * eKFunctional N₀ N₁ r x) ^ σ *
        ENNReal.ofReal ((1 - θ) * σ)⁻¹ ≤
      ∫⁻ s, F s ^ σ ∂TauCeti.multHaar := by
    calc (ENNReal.ofReal (r ^ (-θ)) * eKFunctional N₀ N₁ r x) ^ σ *
          ENNReal.ofReal ((1 - θ) * σ)⁻¹
        = (eKFunctional N₀ N₁ r x / ENNReal.ofReal r) ^ σ *
            ENNReal.ofReal (((1 - θ) * σ)⁻¹ * r ^ ((1 - θ) * σ)) := by
          rw [hdiv_rpow r hr, ENNReal.mul_rpow_of_nonneg _ _ hσ.le,
            ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hr _), ← Real.rpow_mul hr.le,
            ENNReal.ofReal_mul (inv_nonneg.2 hpow_pos.le)]
          have hr_eq : ENNReal.ofReal (r ^ (-θ * σ)) * eKFunctional N₀ N₁ r x ^ σ *
              ENNReal.ofReal ((1 - θ) * σ)⁻¹ =
              eKFunctional N₀ N₁ r x ^ σ *
                ENNReal.ofReal (r ^ (-θ * σ) * ((1 - θ) * σ)⁻¹) := by
            rw [ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
            ring
          have hl_eq : ENNReal.ofReal (r ^ (-σ)) * eKFunctional N₀ N₁ r x ^ σ *
              (ENNReal.ofReal ((1 - θ) * σ)⁻¹ * ENNReal.ofReal (r ^ ((1 - θ) * σ))) =
              eKFunctional N₀ N₁ r x ^ σ *
                ENNReal.ofReal (r ^ (-σ) * r ^ ((1 - θ) * σ) * ((1 - θ) * σ)⁻¹) := by
            rw [ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hr.le _)
                  (Real.rpow_nonneg hr.le _)),
              ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
            ring
          rw [hr_eq, hl_eq, ← Real.rpow_add hr]
          ring_nf
      _ = ∫⁻ s in Ioo (0 : ℝ) r,
            (eKFunctional N₀ N₁ r x / ENNReal.ofReal r) ^ σ *
              ENNReal.ofReal (s ^ ((1 - θ) * σ - 1)) ∂volume := by
          rw [← hint_s, lintegral_const_mul _ (by fun_prop)]
      _ ≤ ∫⁻ s in Ioo (0 : ℝ) r, F s ^ σ * ENNReal.ofReal s⁻¹ ∂volume := by
          refine setLIntegral_mono_ae (by fun_prop) (Eventually.of_forall fun s hs ↦ ?_)
          have hs0 : 0 < s := hs.1
          have hKs : eKFunctional N₀ N₁ r x / ENNReal.ofReal r ≤
              eKFunctional N₀ N₁ s x / ENNReal.ofReal s := by
            rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.2 hr).ne' ENNReal.ofReal_ne_top,
              div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv,
              ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hs0).ne')
                (Or.inl ENNReal.ofReal_ne_top),
              mul_comm (eKFunctional N₀ N₁ r x), mul_comm (eKFunctional N₀ N₁ s x)]
            exact eKFunctional_mul_le_mul N₀ N₁ hs0.le hs.2.le x
          have hpow_le : (eKFunctional N₀ N₁ r x / ENNReal.ofReal r) ^ σ ≤
              (eKFunctional N₀ N₁ s x / ENNReal.ofReal s) ^ σ :=
            ENNReal.rpow_le_rpow hKs hσ.le
          have hrw : (eKFunctional N₀ N₁ s x / ENNReal.ofReal s) ^ σ *
                ENNReal.ofReal (s ^ ((1 - θ) * σ - 1)) =
              F s ^ σ * ENNReal.ofReal s⁻¹ := by
            dsimp only [F]
            rw [hdiv_rpow s hs0, ENNReal.mul_rpow_of_nonneg _ _ hσ.le,
              ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hs0 _), ← Real.rpow_mul hs0.le]
            have hl_eq : ENNReal.ofReal (s ^ (-σ)) * eKFunctional N₀ N₁ s x ^ σ *
                ENNReal.ofReal (s ^ ((1 - θ) * σ - 1)) =
                eKFunctional N₀ N₁ s x ^ σ *
                  ENNReal.ofReal (s ^ (-σ) * s ^ ((1 - θ) * σ - 1)) := by
              rw [ENNReal.ofReal_mul (Real.rpow_nonneg hs0.le _)]
              ring
            have hr_eq : ENNReal.ofReal (s ^ (-θ * σ)) * eKFunctional N₀ N₁ s x ^ σ *
                ENNReal.ofReal s⁻¹ =
                eKFunctional N₀ N₁ s x ^ σ * ENNReal.ofReal (s ^ (-θ * σ) * s⁻¹) := by
              rw [ENNReal.ofReal_mul (Real.rpow_nonneg hs0.le _)]
              ring
            rw [hl_eq, hr_eq, ← Real.rpow_add hs0, ← Real.rpow_neg_one s, ← Real.rpow_add hs0]
            ring_nf
          exact (mul_le_mul_of_nonneg_right hpow_le zero_le).trans_eq hrw
      _ ≤ ∫⁻ s in Ioi (0 : ℝ), F s ^ σ * ENNReal.ofReal s⁻¹ ∂volume :=
          lintegral_mono_set Ioo_subset_Ioi_self
      _ = ∫⁻ s, F s ^ σ ∂TauCeti.multHaar := by
          symm
          have hmeas_ioi : AEMeasurable (fun s ↦ F s ^ σ) (volume.restrict (Ioi 0)) :=
            (((ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).mul
              (measurable_eKFunctional N₀ N₁ x)).pow_const σ).aemeasurable
          rw [TauCeti.multHaar_def,
            lintegral_withDensity_eq_lintegral_mul₀ measurable_inv.ennreal_ofReal.aemeasurable
              hmeas_ioi]
          refine setLIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
          simp only [Pi.mul_apply, mul_comm]
  have hrpow := ENNReal.rpow_le_rpow hmono (one_div_pos.2 hσ).le
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.2 hσ).le,
    ← ENNReal.rpow_mul, mul_one_div_cancel hσ.ne', ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_pos (inv_pos.2 hpow_pos)] at hrpow
  have hmul := mul_le_mul_of_nonneg_left hrpow
    (zero_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal (((1 - θ) * σ) ^ (1 / σ)))
  have hcancel : ENNReal.ofReal (((1 - θ) * σ) ^ (1 / σ)) *
      ENNReal.ofReal (((1 - θ) * σ)⁻¹ ^ (1 / σ)) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hpow_pos.le _),
      ← Real.mul_rpow hpow_pos.le (inv_nonneg.2 hpow_pos.le),
      mul_inv_cancel₀ hpow_pos.ne', Real.one_rpow, ENNReal.ofReal_one]
  rw [mul_assoc (ENNReal.ofReal (r ^ (-θ))), mul_left_comm _ (ENNReal.ofReal (r ^ (-θ))),
    mul_left_comm _ (eKFunctional N₀ N₁ r x), hcancel, mul_one] at hmul
  exact hmul

/-- Exponent monotonicity `(N₀, N₁)_{θ, σ} ↪ (N₀, N₁)_{θ, q}` for `θ ∈ (0, 1)` and
`0 < σ ≤ q ≤ ∞`. -/
theorem eRealInterpNorm_le_const_mul_eRealInterpNorm_of_le [AddZeroClass E]
    (N₀ N₁ : E → ℝ≥0∞) {θ : ℝ} (hθ : θ ∈ Ioo 0 1) {σ : ℝ} (hσ : 0 < σ)
    {q : ℝ≥0∞} (hσq : ENNReal.ofReal σ ≤ q) (x : E) :
    eRealInterpNorm N₀ N₁ θ q x ≤
      ENNReal.ofReal (((1 - θ) * σ) ^ (1 / σ * (1 - σ / q.toReal))) *
        eRealInterpNorm N₀ N₁ θ (ENNReal.ofReal σ) x := by
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ.2
  have hpow_pos : 0 < (1 - θ) * σ := mul_pos h1θ hσ
  by_cases hq_top : q = ∞
  · subst hq_top
    simp only [ENNReal.toReal_top, div_zero, sub_zero, mul_one]
    set F : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (t ^ (-θ)) * eKFunctional N₀ N₁ t x
    have hmeas : AEStronglyMeasurable F TauCeti.multHaar :=
      ((ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).mul
        (measurable_eKFunctional N₀ N₁ x)).aestronglyMeasurable
    rw [eRealInterpNorm, eLpNorm_exponent_top hmeas, eLpNormEssSup]
    simp only [eNorm_eq_self]
    refine essSup_le_of_ae_le _ ?_
    filter_upwards [TauCeti.ae_pos_multHaar] with t ht
    exact rpow_neg_mul_eKFunctional_le_const_mul_eRealInterpNorm N₀ N₁ hθ hσ ht x
  · have hq0 : q ≠ 0 := (lt_of_lt_of_le (ENNReal.ofReal_pos.2 hσ) hσq).ne'
    have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
    have hσ_eq : (ENNReal.ofReal σ).toReal = σ := ENNReal.toReal_ofReal hσ.le
    have hσq_real : σ ≤ q.toReal := by
      simpa [hσ_eq] using ENNReal.toReal_mono hq_top hσq
    have hdiff : 0 ≤ q.toReal - σ := sub_nonneg.2 hσq_real
    set F : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (t ^ (-θ)) * eKFunctional N₀ N₁ t x
    set Nσ := eRealInterpNorm N₀ N₁ θ (ENNReal.ofReal σ) x
    set Cσ : ℝ := ((1 - θ) * σ) ^ (1 / σ)
    have hCσ_pos : 0 < Cσ := Real.rpow_pos_of_pos hpow_pos _
    have hmeas : AEStronglyMeasurable F TauCeti.multHaar :=
      ((ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).mul
        (measurable_eKFunctional N₀ N₁ x)).aestronglyMeasurable
    have hint : ∫⁻ t, F t ^ q.toReal ∂TauCeti.multHaar ≤
        (ENNReal.ofReal Cσ * Nσ) ^ (q.toReal - σ) *
          ∫⁻ t, F t ^ σ ∂TauCeti.multHaar := by
      rw [← lintegral_const_mul'' _ (hmeas.aemeasurable.pow_const _)]
      refine lintegral_mono_ae ?_
      filter_upwards [TauCeti.ae_pos_multHaar] with t ht
      have hsplit : F t ^ q.toReal = F t ^ (q.toReal - σ) * F t ^ σ := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ hdiff hσ.le, sub_add_cancel]
      rw [hsplit]
      gcongr
      exact rpow_neg_mul_eKFunctional_le_const_mul_eRealInterpNorm N₀ N₁ hθ hσ ht x
    have hrpow := ENNReal.rpow_le_rpow hint (one_div_pos.2 hq_pos).le
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.2 hq_pos).le, ← ENNReal.rpow_mul,
      ENNReal.mul_rpow_of_nonneg _ _ (mul_nonneg hdiff (one_div_pos.2 hq_pos).le)] at hrpow
    have h_int_σ : (∫⁻ t, F t ^ σ ∂TauCeti.multHaar) ^ (1 / q.toReal) = Nσ ^ (σ / q.toReal) := by
      have h1 : Nσ = (∫⁻ t, F t ^ σ ∂TauCeti.multHaar) ^ (1 / σ) := by
        dsimp only [Nσ]
        rw [eRealInterpNorm,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hσ).ne'
            ENNReal.ofReal_ne_top hmeas, hσ_eq]
        simp only [eNorm_eq_self]
      have hexp : (1 / σ) * (σ / q.toReal) = 1 / q.toReal := by field_simp
      rw [h1, ← ENNReal.rpow_mul, hexp]
    rw [h_int_σ, mul_assoc (ENNReal.ofReal Cσ ^ _),
      ← ENNReal.rpow_add_of_nonneg _ _ (mul_nonneg hdiff
        (one_div_pos.2 hq_pos).le) (div_nonneg hσ.le hq_pos.le)] at hrpow
    have hexp1 : (q.toReal - σ) * (1 / q.toReal) + σ / q.toReal = 1 := by
      field_simp; ring
    have hexp2 : (q.toReal - σ) * (1 / q.toReal) = 1 - σ / q.toReal := by
      field_simp
    rw [hexp1, ENNReal.rpow_one, hexp2, ENNReal.ofReal_rpow_of_pos hCσ_pos,
      ← Real.rpow_mul hpow_pos.le] at hrpow
    have hnorm_q : eRealInterpNorm N₀ N₁ θ q x =
        (∫⁻ t, F t ^ q.toReal ∂TauCeti.multHaar) ^ (1 / q.toReal) := by
      rw [eRealInterpNorm, eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hmeas]
      simp only [eNorm_eq_self]
    rwa [← hnorm_q] at hrpow

end ExtendedKFunctional

/-! ### 2. Compatibility with `TauCeti.CompatibleCouple` -/

section NetCoupleCompat

variable {n : ℕ}

/-- Extended functional on all functions `ℝⁿ → ℝ` coinciding with `eNetNorm f M p q` on
`M`-integrable functions and `∞` outside `IsNetIntegrable · M`. -/
@[expose] noncomputable def eNetFullNorm (f : (Fin n → ℝ) → ℝ) (M : Set (Set (Fin n → ℝ)))
    (p q : ℝ≥0∞) : ℝ≥0∞ :=
  @ite _ (IsNetIntegrable f M) (Classical.propDecidable _) (eNetNorm f M p q) ∞

theorem eNetFullNorm_def (f : (Fin n → ℝ) → ℝ) (M : Set (Set (Fin n → ℝ)))
    (p q : ℝ≥0∞) :
    eNetFullNorm f M p q =
      @ite _ (IsNetIntegrable f M) (Classical.propDecidable _) (eNetNorm f M p q) ∞ :=
  rfl

@[simp]
theorem eNetFullNorm_eq_of_isNetIntegrable {f : (Fin n → ℝ) → ℝ}
    {M : Set (Set (Fin n → ℝ))} (hf : IsNetIntegrable f M) (p q : ℝ≥0∞) :
    eNetFullNorm f M p q = eNetNorm f M p q := by
  rw [eNetFullNorm_def]
  split_ifs
  rfl

@[simp]
theorem eNetFullNorm_eq_top_of_not_isNetIntegrable {f : (Fin n → ℝ) → ℝ}
    {M : Set (Set (Fin n → ℝ))} (hf : ¬ IsNetIntegrable f M) (p q : ℝ≥0∞) :
    eNetFullNorm f M p q = ∞ := by
  rw [eNetFullNorm_def]
  split_ifs
  rfl

@[simp]
theorem eNetFullNorm_zero (M : Set (Set (Fin n → ℝ))) (p q : ℝ≥0∞) :
    eNetFullNorm (0 : (Fin n → ℝ) → ℝ) M p q = 0 := by
  rw [eNetFullNorm_eq_of_isNetIntegrable (isNetIntegrable_zero M), eNetNorm_zero]

theorem eNetFullNorm_congr_ae {f g : (Fin n → ℝ) → ℝ} (hfg : f =ᵐ[volume] g)
    (M : Set (Set (Fin n → ℝ))) (p q : ℝ≥0∞) :
    eNetFullNorm f M p q = eNetFullNorm g M p q := by
  by_cases hf : IsNetIntegrable f M
  · have hg := isNetIntegrable_congr_ae hfg hf
    rw [eNetFullNorm_eq_of_isNetIntegrable hf, eNetFullNorm_eq_of_isNetIntegrable hg,
      eNetNorm_congr_ae hfg]
  · have hg : ¬ IsNetIntegrable g M := fun h ↦ hf (isNetIntegrable_congr_ae hfg.symm h)
    simp [hf, hg]

theorem memNetSpace_iff_eNetFullNorm_lt_top (f : (Fin n → ℝ) → ℝ)
    (M : Set (Set (Fin n → ℝ))) (p q : ℝ≥0∞) :
    MemNetSpace f M p q ↔ eNetFullNorm f M p q < ∞ := by
  by_cases hf : IsNetIntegrable f M
  · simp [memNetSpace_def, hf]
  · simp [memNetSpace_def, hf]

theorem eNetFullNorm_smul (c : ℝ) (f : (Fin n → ℝ) → ℝ) (M : Set (Set (Fin n → ℝ)))
    (p q : ℝ≥0∞) :
    eNetFullNorm (c • f) M p q = ‖c‖ₑ * eNetFullNorm f M p q := by
  by_cases hc : c = 0
  · subst hc
    simp [zero_smul]
  · have hiff : IsNetIntegrable (c • f) M ↔ IsNetIntegrable f M :=
      ⟨fun h ↦ by
        simpa [inv_smul_smul₀ hc] using isNetIntegrable_smul c⁻¹ h,
        isNetIntegrable_smul c⟩
    by_cases hf : IsNetIntegrable f M
    · rw [eNetFullNorm_eq_of_isNetIntegrable (hiff.2 hf), eNetFullNorm_eq_of_isNetIntegrable hf,
        eNetNorm_smul]
    · have hcf : ¬ IsNetIntegrable (c • f) M := fun h ↦ hf (hiff.1 h)
      have hc_ne0 : ‖c‖ₑ ≠ 0 := by simp [hc]
      simp [hf, hcf, ENNReal.mul_top hc_ne0]

theorem eNetFullNorm_quasi_add_le (f g : (Fin n → ℝ) → ℝ) (M : Set (Set (Fin n → ℝ)))
    (p : ℝ≥0∞) {q : ℝ≥0∞} (hq : q ≠ 0) :
    eNetFullNorm (f + g) M p q ≤
      ENNReal.ofReal (netQuasiConst q) * (eNetFullNorm f M p q + eNetFullNorm g M p q) := by
  have hκ_pos : 0 < ENNReal.ofReal (netQuasiConst q) :=
    ENNReal.ofReal_pos.2 (zero_lt_one.trans_le (one_le_netQuasiConst hq))
  by_cases hf : IsNetIntegrable f M
  · by_cases hg : IsNetIntegrable g M
    · rw [eNetFullNorm_eq_of_isNetIntegrable (isNetIntegrable_add hf hg),
        eNetFullNorm_eq_of_isNetIntegrable hf, eNetFullNorm_eq_of_isNetIntegrable hg]
      have hq_add := eNetNorm_quasi_add_le hf hg p hq
      rcases le_total 1 q with hq1 | hq1
      · simpa [netQuasiConst, hq1] using hq_add
      · rcases eq_or_lt_of_le hq1 with rfl | hlt
        · simpa [netQuasiConst] using hq_add
        · simpa [netQuasiConst, hlt.not_ge] using hq_add
    · simp [hg, ENNReal.mul_top hκ_pos.ne']
  · simp [hf, ENNReal.mul_top hκ_pos.ne']

theorem eNetFullNorm_mono_of_abs_le {f g : (Fin n → ℝ) → ℝ} {M : Set (Set (Fin n → ℝ))}
    {p q : ℝ≥0∞} (hf_meas : AEStronglyMeasurable f volume) (hg : eNetFullNorm g M p q < ∞)
    (hle : ∀ᵐ x ∂volume, |f x| ≤ g x) :
    eNetFullNorm f M p q ≤ eNetFullNorm g M p q := by
  have hg_int : IsNetIntegrable g M := (memNetSpace_iff_eNetFullNorm_lt_top g M p q).2 hg |>.1
  have hf_int : IsNetIntegrable f M := by
    refine ⟨hf_meas, fun e he ↦ ?_⟩
    exact (hg_int.2 e he).mono' hf_meas.restrict (ae_restrict_of_ae (hle.mono fun x hx ↦ by
      simpa [Real.norm_eq_abs] using hx))
  rw [eNetFullNorm_eq_of_isNetIntegrable hf_int, eNetFullNorm_eq_of_isNetIntegrable hg_int]
  refine eLpNorm_mono_eNorm
    ((ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).mul
      (measurable_netMean f M)).aestronglyMeasurable
    fun t ↦ ?_
  simp only [eNorm_eq_self]
  gcongr
  exact netMean_mono_of_abs_le hf_int hg_int hle t

/-- Compatibility of `eKFunctional` on `eNetFullNorm` with `TauCeti.CompatibleCouple.kFunctional`
for `netCouple`. -/
theorem eKFunctional_eNetFullNorm_eq_kFunctional {M : Set (Set (Fin n → ℝ))}
    (hlo : dyadicCubeNet n ⊆ M) {p₀ q₀ p₁ q₁ : ℝ≥0∞}
    (hp₀ : p₀ ≠ 0) (hq₀ : 1 ≤ q₀) (hp₁ : p₁ ≠ 0) (hq₁ : 1 ≤ q₁)
    {t : ℝ} (ht : 0 < t) :
    let _ := NetSpace.normedAddCommGroup hlo hp₀ hq₀
    let _ := NetSpace.normedSpace hlo hp₀ hq₀
    let _ := NetSpace.normedAddCommGroup hlo hp₁ hq₁
    let _ := NetSpace.normedSpace hlo hp₁ hq₁
    let _ := NetAmbient.continuousAdd hlo
    ∀ u : (netCouple n M hlo p₀ q₀ p₁ q₁ hp₀ hq₀ hp₁ hq₁).SumSpace,
    eKFunctional (fun g ↦ eNetFullNorm g M p₀ q₀) (fun g ↦ eNetFullNorm g M p₁ q₁) t
      ((netCouple n M hlo p₀ q₀ p₁ q₁ hp₀ hq₀ hp₁ hq₁).sumSpaceEmbed u).toAEEqFun =
      ENNReal.ofReal
        ((netCouple n M hlo p₀ q₀ p₁ q₁ hp₀ hq₀ hp₁ hq₁).kFunctional t u) := by
  intro _ _ _ _ _ u
  set g : (Fin n → ℝ) → ℝ :=
    ⇑((netCouple n M hlo p₀ q₀ p₁ q₁ hp₀ hq₀ hp₁ hq₁).sumSpaceEmbed u).toAEEqFun
  refine le_antisymm ?_ ?_
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨x₀, x₁, hu_eq, hlt⟩ :=
      (TauCeti.CompatibleCouple.kFunctional_lt_iff ht.le).1
        (lt_add_of_pos_right
          ((netCouple n M hlo p₀ q₀ p₁ q₁ hp₀ hq₀ hp₁ hq₁).kFunctional t u) hε)
    set g₀ : (Fin n → ℝ) → ℝ := ⇑x₀.toAmbient.toAEEqFun
    set g₁ : (Fin n → ℝ) → ℝ := g - g₀
    have hsum : g₀ + g₁ = g := add_sub_cancel _ _
    have hae_sum : g =ᵐ[volume] x₀.toAmbient.toAEEqFun + x₁.toAmbient.toAEEqFun := by
      have hemb :
          (netCouple n M hlo p₀ q₀ p₁ q₁ hp₀ hq₀ hp₁ hq₁).sumSpaceEmbed u =
            x₀.toAmbient + x₁.toAmbient := by
        rw [← hu_eq, map_add, TauCeti.CompatibleCouple.sumSpaceEmbed_fstToSum,
          TauCeti.CompatibleCouple.sumSpaceEmbed_sndToSum]
        rfl
      change
        (((netCouple n M hlo p₀ q₀ p₁ q₁ hp₀ hq₀ hp₁ hq₁).sumSpaceEmbed u).toAEEqFun :
          (Fin n → ℝ) → ℝ) =ᵐ[volume] _
      rw [hemb, NetAmbient.toAEEqFun_add]
      exact AEEqFun.coeFn_add _ _
    have hae_g₁ : g₁ =ᵐ[volume] x₁.toAmbient.toAEEqFun := by
      filter_upwards [hae_sum] with y hy
      change g y - g₀ y = x₁.toAmbient.toAEEqFun y
      rw [hy, Pi.add_apply, add_sub_cancel_left]
    have hN₀ : eNetFullNorm g₀ M p₀ q₀ = ENNReal.ofReal ‖x₀‖ := by
      rw [show ‖x₀‖ = x₀.normVal from rfl, ← NetSpace.eNorm_eq_ofReal_normVal x₀]
      exact eNetFullNorm_eq_of_isNetIntegrable x₀.toAmbient.isNetIntegrable p₀ q₀
    have hN₁ : eNetFullNorm g₁ M p₁ q₁ = ENNReal.ofReal ‖x₁‖ := by
      rw [show ‖x₁‖ = x₁.normVal from rfl, ← NetSpace.eNorm_eq_ofReal_normVal x₁,
        eNetFullNorm_congr_ae hae_g₁]
      exact eNetFullNorm_eq_of_isNetIntegrable x₁.toAmbient.isNetIntegrable p₁ q₁
    refine (eKFunctional_le hsum).trans ?_
    rw [hN₀, hN₁, ← ENNReal.ofReal_mul ht.le,
      ← ENNReal.ofReal_add (norm_nonneg x₀) (mul_nonneg ht.le (norm_nonneg x₁)),
      ← ENNReal.ofReal_coe_nnreal]
    have hadd_eq :
        ENNReal.ofReal
            ((netCouple n M hlo p₀ q₀ p₁ q₁ hp₀ hq₀ hp₁ hq₁).kFunctional t u) +
          ENNReal.ofReal (ε : ℝ) =
        ENNReal.ofReal
            ((netCouple n M hlo p₀ q₀ p₁ q₁ hp₀ hq₀ hp₁ hq₁).kFunctional t u + ε) :=
      (ENNReal.ofReal_add (TauCeti.CompatibleCouple.kFunctional_nonneg ht.le) ε.2).symm
    rw [hadd_eq]
    exact ENNReal.ofReal_le_ofReal hlt.le
  · refine le_eKFunctional_iff.2 fun g₀ g₁ hsum ↦ ?_
    by_cases h0 : eNetFullNorm g₀ M p₀ q₀ = ∞
    · simp [h0]
    by_cases h1 : eNetFullNorm g₁ M p₁ q₁ = ∞
    · have ht_ne0 : ENNReal.ofReal t ≠ 0 := (ENNReal.ofReal_pos.2 ht).ne'
      simp [h1, ENNReal.mul_top ht_ne0]
    have hg₀ : MemNetSpace g₀ M p₀ q₀ := (memNetSpace_iff_eNetFullNorm_lt_top g₀ M p₀ q₀).2
      (lt_top_iff_ne_top.2 h0)
    have hg₁ : MemNetSpace g₁ M p₁ q₁ := (memNetSpace_iff_eNetFullNorm_lt_top g₁ M p₁ q₁).2
      (lt_top_iff_ne_top.2 h1)
    set x₀ := NetSpace.ofFun g₀ hg₀
    set x₁ := NetSpace.ofFun g₁ hg₁
    have hdecomp :
        (netCouple n M hlo p₀ q₀ p₁ q₁ hp₀ hq₀ hp₁ hq₁).fstToSum x₀ +
          (netCouple n M hlo p₀ q₀ p₁ q₁ hp₀ hq₀ hp₁ hq₁).sndToSum x₁ = u := by
      refine TauCeti.CompatibleCouple.sumSpaceEmbed_injective _ (NetAmbient.ext (AEEqFun.ext ?_))
      have hemb :
          (netCouple n M hlo p₀ q₀ p₁ q₁ hp₀ hq₀ hp₁ hq₁).sumSpaceEmbed
            ((netCouple n M hlo p₀ q₀ p₁ q₁ hp₀ hq₀ hp₁ hq₁).fstToSum x₀ +
              (netCouple n M hlo p₀ q₀ p₁ q₁ hp₀ hq₀ hp₁ hq₁).sndToSum x₁) =
            x₀.toAmbient + x₁.toAmbient := by
        rw [map_add, TauCeti.CompatibleCouple.sumSpaceEmbed_fstToSum,
          TauCeti.CompatibleCouple.sumSpaceEmbed_sndToSum]
        rfl
      rw [hemb, NetAmbient.toAEEqFun_add]
      filter_upwards [AEEqFun.coeFn_add x₀.toAmbient.toAEEqFun x₁.toAmbient.toAEEqFun,
        NetAmbient.coeFn_ofFun g₀ hg₀.1, NetAmbient.coeFn_ofFun g₁ hg₁.1] with y hy hy₀ hy₁
      change (x₀.toAmbient.toAEEqFun + x₁.toAmbient.toAEEqFun) y = g y
      rw [hy, Pi.add_apply]
      dsimp only [x₀, x₁]
      rw [NetSpace.toAmbient_ofFun, NetSpace.toAmbient_ofFun, hy₀, hy₁, ← hsum, Pi.add_apply]
    have hN₀ : ENNReal.ofReal ‖x₀‖ = eNetFullNorm g₀ M p₀ q₀ := by
      rw [show ‖x₀‖ = x₀.normVal from rfl, ← NetSpace.eNorm_eq_ofReal_normVal x₀,
        NetSpace.eNorm_def]
      dsimp only [x₀]
      rw [NetSpace.toAmbient_ofFun, eNetNorm_congr_ae (NetAmbient.coeFn_ofFun g₀ hg₀.1),
        eNetFullNorm_eq_of_isNetIntegrable hg₀.1]
    have hN₁ : ENNReal.ofReal ‖x₁‖ = eNetFullNorm g₁ M p₁ q₁ := by
      rw [show ‖x₁‖ = x₁.normVal from rfl, ← NetSpace.eNorm_eq_ofReal_normVal x₁,
        NetSpace.eNorm_def]
      dsimp only [x₁]
      rw [NetSpace.toAmbient_ofFun, eNetNorm_congr_ae (NetAmbient.coeFn_ofFun g₁ hg₁.1),
        eNetFullNorm_eq_of_isNetIntegrable hg₁.1]
    rw [← hN₀, ← hN₁, ← ENNReal.ofReal_mul ht.le,
      ← ENNReal.ofReal_add (norm_nonneg x₀) (mul_nonneg ht.le (norm_nonneg x₁))]
    exact ENNReal.ofReal_le_ofReal (TauCeti.CompatibleCouple.kFunctional_le ht.le hdecomp)

/-- Compatibility of `eRealInterpNorm` on `eNetFullNorm` with
`TauCeti.CompatibleCouple.kMethodENorm` for `netCouple`. -/
theorem eRealInterpNorm_eNetFullNorm_eq_kMethodENorm {M : Set (Set (Fin n → ℝ))}
    (hlo : dyadicCubeNet n ⊆ M) {p₀ q₀ p₁ q₁ : ℝ≥0∞}
    (hp₀ : p₀ ≠ 0) (hq₀ : 1 ≤ q₀) (hp₁ : p₁ ≠ 0) (hq₁ : 1 ≤ q₁)
    (θ : ℝ) (q : ℝ≥0∞) :
    let _ := NetSpace.normedAddCommGroup hlo hp₀ hq₀
    let _ := NetSpace.normedSpace hlo hp₀ hq₀
    let _ := NetSpace.normedAddCommGroup hlo hp₁ hq₁
    let _ := NetSpace.normedSpace hlo hp₁ hq₁
    let _ := NetAmbient.continuousAdd hlo
    ∀ u : (netCouple n M hlo p₀ q₀ p₁ q₁ hp₀ hq₀ hp₁ hq₁).SumSpace,
    eRealInterpNorm (fun g ↦ eNetFullNorm g M p₀ q₀) (fun g ↦ eNetFullNorm g M p₁ q₁) θ q
      ((netCouple n M hlo p₀ q₀ p₁ q₁ hp₀ hq₀ hp₁ hq₁).sumSpaceEmbed u).toAEEqFun =
      (netCouple n M hlo p₀ q₀ p₁ q₁ hp₀ hq₀ hp₁ hq₁).kMethodENorm θ q u := by
  intro _ _ _ _ _ u
  rw [eRealInterpNorm_def, TauCeti.CompatibleCouple.kMethodENorm_def]
  have hmeas_L : AEStronglyMeasurable
      (fun t : ℝ ↦ ENNReal.ofReal (t ^ (-θ)) *
        eKFunctional (fun g ↦ eNetFullNorm g M p₀ q₀) (fun g ↦ eNetFullNorm g M p₁ q₁) t
          ((netCouple n M hlo p₀ q₀ p₁ q₁ hp₀ hq₀ hp₁ hq₁).sumSpaceEmbed u).toAEEqFun)
      TauCeti.multHaar :=
    ((ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).mul
      (measurable_eKFunctional _ _ _)).aestronglyMeasurable
  have hmeas_R : AEStronglyMeasurable
      (fun t : ℝ ↦ t ^ (-θ) *
        (netCouple n M hlo p₀ q₀ p₁ q₁ hp₀ hq₀ hp₁ hq₁).kFunctional t u)
      TauCeti.multHaar :=
    TauCeti.CompatibleCouple.aestronglyMeasurable_rpow_neg_mul_kFunctional θ u
  refine eLpNorm_congr_eNorm_ae hmeas_L hmeas_R ?_
  filter_upwards [TauCeti.ae_pos_multHaar] with t ht
  rw [eKFunctional_eNetFullNorm_eq_kFunctional hlo hp₀ hq₀ hp₁ hq₁ ht u,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), eNorm_eq_self,
    Real.eNorm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _)
      (TauCeti.CompatibleCouple.kFunctional_nonneg ht.le))]

end NetCoupleCompat

/-! ### 3. General Net-Space Real Interpolation Embedding (`[N1]`) -/

section GeneralNetEmbedding

variable {n : ℕ}

/-- Pointwise average constant `C_{p, q}` unified over `0 < p < ∞` and `p = ∞` (`0 < q ≤ ∞`). -/
@[expose] noncomputable def netEndpointConst (p q : ℝ≥0∞) : ℝ :=
  if p = ∞ then (Real.log 2) ^ (-(1 / q.toReal)) else netPointConst p.toReal q

theorem netEndpointConst_pos {p : ℝ≥0∞} (hp : p ≠ 0) {q : ℝ≥0∞} (hq : q ≠ 0) :
    0 < netEndpointConst p q := by
  by_cases hp_top : p = ∞
  · simp only [netEndpointConst, hp_top, ↓reduceIte]
    exact Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _
  · simp only [netEndpointConst, hp_top, ↓reduceIte]
    exact netPointConst_pos (ENNReal.toReal_pos hp hp_top) hq

theorem rpow_mul_netMean_le_const_mul_eNetNorm (f : (Fin n → ℝ) → ℝ) (M : Set (Set (Fin n → ℝ)))
    {p : ℝ≥0∞} (hp : p ≠ 0) {q : ℝ≥0∞} (hq : q ≠ 0) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (t ^ (1 / p.toReal)) * netMean f M t ≤
      ENNReal.ofReal (netEndpointConst p q) * eNetNorm f M p q := by
  by_cases hp_top : p = ∞
  · subst hp_top
    simp only [netEndpointConst, ↓reduceIte, ENNReal.toReal_top, div_zero, Real.rpow_zero,
      ENNReal.ofReal_one, one_mul]
    simpa using NetSpace.netMean_le_of_eNetNorm f M ∞ hq ht
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp hp_top
    simp only [netEndpointConst, hp_top, ↓reduceIte]
    simpa [ENNReal.ofReal_toReal hp_top] using
      netMean_le_const_mul_eNetNorm f M hp_pos hq ht

/-- Constant in Nursultanov's general net-space real interpolation embedding. -/
@[expose] noncomputable def netGenEmbedConst (p₀ p₁ q₀ q₁ q : ℝ≥0∞) : ℝ :=
  max (netEndpointConst p₀ q₀) (netEndpointConst p₁ q₁) *
    |1 / p₀.toReal - 1 / p₁.toReal| ^ (-q.toReal⁻¹)

theorem netGenEmbedConst_pos {p₀ p₁ : ℝ≥0∞} (hp₀ : p₀ ≠ 0)
    (hpne : 1 / p₀.toReal ≠ 1 / p₁.toReal) {q₀ q₁ q : ℝ≥0∞} (hq₀ : q₀ ≠ 0) :
    0 < netGenEmbedConst p₀ p₁ q₀ q₁ q :=
  mul_pos (lt_max_of_lt_left (netEndpointConst_pos hp₀ hq₀))
    (Real.rpow_pos_of_pos (abs_pos.2 (sub_ne_zero.2 hpne)) _)

/-- **General net-space real interpolation embedding** (`Nursultanov 1998, Theorem 1`):
for any net `M`, `0 < p₀, p₁ ≤ ∞` with `1 / p₀ ≠ 1 / p₁`, `0 < q₀, q₁, q ≤ ∞`, and `θ ∈ (0, 1)`
with `1 / p = (1 - θ) / p₀ + θ / p₁`,
`‖f‖_{N_{p, q}(M)} ≤ C ‖f‖_{(N_{p₀, q₀}(M), N_{p₁, q₁}(M))_{θ, q}}`. -/
theorem eNetNorm_le_const_mul_eRealInterpNorm (f : (Fin n → ℝ) → ℝ) (M : Set (Set (Fin n → ℝ)))
    {p₀ p₁ : ℝ≥0∞} (hp₀ : p₀ ≠ 0) (hp₁ : p₁ ≠ 0) (hpne : 1 / p₀.toReal ≠ 1 / p₁.toReal)
    {q₀ q₁ q : ℝ≥0∞} (hq₀ : q₀ ≠ 0) (hq₁ : q₁ ≠ 0) (hq : q ≠ 0)
    {θ : ℝ} (_hθ : θ ∈ Ioo 0 1) {p : ℝ≥0∞}
    (hp : 1 / p.toReal = (1 - θ) / p₀.toReal + θ / p₁.toReal) :
    eNetNorm f M p q ≤
      ENNReal.ofReal (netGenEmbedConst p₀ p₁ q₀ q₁ q) *
        eRealInterpNorm (fun g ↦ eNetFullNorm g M p₀ q₀)
          (fun g ↦ eNetFullNorm g M p₁ q₁) θ q f := by
  classical
  set α : ℝ := 1 / p₀.toReal - 1 / p₁.toReal
  have hα : α ≠ 0 := sub_ne_zero.2 hpne
  set K_end : ℝ := max (netEndpointConst p₀ q₀) (netEndpointConst p₁ q₁)
  have hK_pos : 0 < K_end := lt_max_of_lt_left (netEndpointConst_pos hp₀ hq₀)
  set N₀ : ((Fin n → ℝ) → ℝ) → ℝ≥0∞ := fun g ↦ eNetFullNorm g M p₀ q₀
  set N₁ : ((Fin n → ℝ) → ℝ) → ℝ≥0∞ := fun g ↦ eNetFullNorm g M p₁ q₁
  have hpt : ∀ t > 0, ENNReal.ofReal (t ^ (1 / p.toReal)) * netMean f M t ≤
      ENNReal.ofReal K_end *
        (ENNReal.ofReal ((t ^ α) ^ (-θ)) * eKFunctional N₀ N₁ (t ^ α) f) := by
    intro t ht
    have hta : 0 < t ^ α := Real.rpow_pos_of_pos ht α
    have hc_ne0 : ENNReal.ofReal K_end * ENNReal.ofReal ((t ^ α) ^ (-θ)) ≠ 0 := by positivity
    have hc_netop : ENNReal.ofReal K_end * ENNReal.ofReal ((t ^ α) ^ (-θ)) ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    rw [← mul_assoc, eKFunctional_def, ENNReal.mul_iInf_of_ne hc_ne0 hc_netop]
    refine le_iInf fun f₀ ↦ ?_
    rw [ENNReal.mul_iInf_of_ne hc_ne0 hc_netop]
    refine le_iInf fun f₁ ↦ ?_
    rw [ENNReal.mul_iInf_of_ne hc_ne0 hc_netop]
    refine le_iInf fun hsum ↦ ?_
    by_cases hf₀ : IsNetIntegrable f₀ M
    · by_cases hf₁ : IsNetIntegrable f₁ M
      · have hmean_sum : netMean f M t ≤ netMean f₀ M t + netMean f₁ M t := by
          rw [← hsum]
          exact netMean_add_le hf₀ hf₁ t
        have hb₀ : netMean f₀ M t ≤
            ENNReal.ofReal K_end * ENNReal.ofReal (t ^ (-(1 / p₀.toReal))) *
              eNetNorm f₀ M p₀ q₀ := by
          have h1 := rpow_mul_netMean_le_const_mul_eNetNorm f₀ M hp₀ hq₀ ht
          have h2 := mul_le_mul_of_nonneg_left h1
            (zero_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal (t ^ (-(1 / p₀.toReal))))
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _),
            ← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul,
            mul_left_comm, ← mul_assoc] at h2
          exact h2.trans (by gcongr; exact le_max_left _ _)
        have hb₁ : netMean f₁ M t ≤
            ENNReal.ofReal K_end * ENNReal.ofReal (t ^ (-(1 / p₁.toReal))) *
              eNetNorm f₁ M p₁ q₁ := by
          have h1 := rpow_mul_netMean_le_const_mul_eNetNorm f₁ M hp₁ hq₁ ht
          have h2 := mul_le_mul_of_nonneg_left h1
            (zero_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal (t ^ (-(1 / p₁.toReal))))
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _),
            ← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul,
            mul_left_comm, ← mul_assoc] at h2
          exact h2.trans (by gcongr; exact le_max_right _ _)
        have hexp0 : t ^ (1 / p.toReal) * t ^ (-(1 / p₀.toReal)) = (t ^ α) ^ (-θ) := by
          rw [← Real.rpow_add ht, ← Real.rpow_mul ht.le]
          congr 1
          have hid : 1 / p.toReal - 1 / p₀.toReal = -θ * (1 / p₀.toReal - 1 / p₁.toReal) := by
            rw [hp]; ring
          linarith
        have hexp1 : t ^ (1 / p.toReal) * t ^ (-(1 / p₁.toReal)) =
            (t ^ α) ^ (-θ) * t ^ α := by
          rw [← Real.rpow_add ht, ← Real.rpow_mul ht.le, ← Real.rpow_add ht]
          congr 1
          have hid : 1 / p.toReal - 1 / p₁.toReal =
              (1 - θ) * (1 / p₀.toReal - 1 / p₁.toReal) := by
            rw [hp]; ring
          linarith
        calc ENNReal.ofReal (t ^ (1 / p.toReal)) * netMean f M t
            ≤ ENNReal.ofReal (t ^ (1 / p.toReal)) * (netMean f₀ M t + netMean f₁ M t) :=
              mul_le_mul_of_nonneg_left hmean_sum zero_le
          _ = ENNReal.ofReal (t ^ (1 / p.toReal)) * netMean f₀ M t +
                ENNReal.ofReal (t ^ (1 / p.toReal)) * netMean f₁ M t := mul_add _ _ _
          _ ≤ ENNReal.ofReal (t ^ (1 / p.toReal)) *
                (ENNReal.ofReal K_end * ENNReal.ofReal (t ^ (-(1 / p₀.toReal))) *
                  eNetNorm f₀ M p₀ q₀) +
              ENNReal.ofReal (t ^ (1 / p.toReal)) *
                (ENNReal.ofReal K_end * ENNReal.ofReal (t ^ (-(1 / p₁.toReal))) *
                  eNetNorm f₁ M p₁ q₁) :=
              add_le_add (mul_le_mul_of_nonneg_left hb₀ zero_le)
                (mul_le_mul_of_nonneg_left hb₁ zero_le)
          _ = ENNReal.ofReal K_end * ENNReal.ofReal ((t ^ α) ^ (-θ)) *
                (N₀ f₀ + ENNReal.ofReal (t ^ α) * N₁ f₁) := by
              have hN₀_eq : N₀ f₀ = eNetNorm f₀ M p₀ q₀ :=
                eNetFullNorm_eq_of_isNetIntegrable hf₀ _ _
              have hN₁_eq : N₁ f₁ = eNetNorm f₁ M p₁ q₁ :=
                eNetFullNorm_eq_of_isNetIntegrable hf₁ _ _
              rw [hN₀_eq, hN₁_eq]
              have h0' : ENNReal.ofReal (t ^ (1 / p.toReal)) *
                  (ENNReal.ofReal K_end * ENNReal.ofReal (t ^ (-(1 / p₀.toReal))) *
                    eNetNorm f₀ M p₀ q₀) =
                  ENNReal.ofReal K_end * ENNReal.ofReal ((t ^ α) ^ (-θ)) *
                    eNetNorm f₀ M p₀ q₀ := by
                rw [← mul_assoc, ← mul_assoc,
                  mul_right_comm (ENNReal.ofReal (t ^ (1 / p.toReal))) (ENNReal.ofReal K_end),
                  ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), hexp0]
                ring
              have h1' : ENNReal.ofReal (t ^ (1 / p.toReal)) *
                  (ENNReal.ofReal K_end * ENNReal.ofReal (t ^ (-(1 / p₁.toReal))) *
                    eNetNorm f₁ M p₁ q₁) =
                  ENNReal.ofReal K_end * ENNReal.ofReal ((t ^ α) ^ (-θ)) *
                    (ENNReal.ofReal (t ^ α) * eNetNorm f₁ M p₁ q₁) := by
                rw [← mul_assoc, ← mul_assoc,
                  mul_right_comm (ENNReal.ofReal (t ^ (1 / p.toReal))) (ENNReal.ofReal K_end),
                  ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), hexp1,
                  ENNReal.ofReal_mul (Real.rpow_nonneg hta.le _)]
                ring
              rw [h0', h1', ← mul_add]
      · have hf₁_top : N₁ f₁ = ∞ := by simp [N₁, eNetFullNorm, hf₁]
        have hmul_ne0 : ENNReal.ofReal K_end * ENNReal.ofReal ((t ^ α) ^ (-θ)) *
            ENNReal.ofReal (t ^ α) ≠ 0 := by positivity
        rw [hf₁_top, mul_add, ← mul_assoc, ENNReal.mul_top hmul_ne0, add_top]
        exact le_top
    · have hf₀_top : N₀ f₀ = ∞ := by simp [N₀, eNetFullNorm, hf₀]
      rw [hf₀_top, mul_add, ENNReal.mul_top hc_ne0, top_add]
      exact le_top
  have hmeas_F : AEStronglyMeasurable
      (fun t : ℝ ↦ ENNReal.ofReal (t ^ (1 / p.toReal)) * netMean f M t) TauCeti.multHaar :=
    ((ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).mul
      (measurable_netMean f M)).aestronglyMeasurable
  have hmeas_G : AEStronglyMeasurable
      (fun s : ℝ ↦ ENNReal.ofReal (s ^ (-θ)) * eKFunctional N₀ N₁ s f) TauCeti.multHaar :=
    ((ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).mul
      (measurable_eKFunctional N₀ N₁ f)).aestronglyMeasurable
  have hmeas_comp : AEStronglyMeasurable
      (fun t : ℝ ↦ ENNReal.ofReal ((t ^ α) ^ (-θ)) * eKFunctional N₀ N₁ (t ^ α) f)
      TauCeti.multHaar :=
    ((ENNReal.measurable_ofReal.comp ((measurable_id.pow_const _).pow_const _)).mul
      ((measurable_eKFunctional N₀ N₁ f).comp (measurable_id.pow_const _))).aestronglyMeasurable
  have hle_eLp : eNetNorm f M p q ≤
      eLpNorm (fun t : ℝ ↦ ENNReal.ofReal K_end *
        (ENNReal.ofReal ((t ^ α) ^ (-θ)) * eKFunctional N₀ N₁ (t ^ α) f)) q TauCeti.multHaar := by
    rw [eNetNorm_def]
    refine eLpNorm_mono_eNorm_ae hmeas_F ?_
    filter_upwards [TauCeti.ae_pos_multHaar] with t ht
    simpa only [eNorm_eq_self] using hpt t ht
  refine hle_eLp.trans ?_
  rw [eLpNorm_ennreal_const_mul (ENNReal.ofReal K_end) hmeas_comp q,
    TauCeti.eLpNorm_rpow_multHaar hα hq hmeas_G, ← eRealInterpNorm_def, ← mul_assoc,
    ← ENNReal.ofReal_mul hK_pos.le]
  rfl

end GeneralNetEmbedding

/-! ### 4. Linear and Quasilinear Operator Interpolation (`prop:net-quasi-reiteration(2)`) -/

section QuasilinearInterpolation

private theorem eRealInterpNorm_dilation_comp {E : Type*} [Add E]
    (N₀ N₁ : E → ℝ≥0∞) {c : ℝ} (hc : 0 < c) (θ : ℝ) (q : ℝ≥0∞) (x : E) :
    eLpNorm (fun t : ℝ ↦ ENNReal.ofReal (t ^ (-θ)) * eKFunctional N₀ N₁ (t * c) x)
      q TauCeti.multHaar =
      ENNReal.ofReal (c ^ θ) * eRealInterpNorm N₀ N₁ θ q x := by
  have hmeas_G : AEStronglyMeasurable
      (fun u : ℝ ↦ ENNReal.ofReal (u ^ (-θ)) * eKFunctional N₀ N₁ u x) TauCeti.multHaar :=
    ((ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).mul
      (measurable_eKFunctional N₀ N₁ x)).aestronglyMeasurable
  have hmeas_comp : AEStronglyMeasurable
      ((fun u : ℝ ↦ ENNReal.ofReal (u ^ (-θ)) * eKFunctional N₀ N₁ u x) ∘ (c * ·))
      TauCeti.multHaar :=
    (by rw [TauCeti.map_multHaar_mul_left hc]; exact hmeas_G :
      AEStronglyMeasurable _ (Measure.map (c * ·) TauCeti.multHaar)).comp_measurable
      (measurable_const_mul c)
  have hmp : MeasurePreserving (c * ·) TauCeti.multHaar TauCeti.multHaar :=
    ⟨measurable_const_mul c, TauCeti.map_multHaar_mul_left hc⟩
  have hcongr : (fun t : ℝ ↦ ENNReal.ofReal (t ^ (-θ)) * eKFunctional N₀ N₁ (t * c) x) =ᵐ[
      TauCeti.multHaar]
      fun t : ℝ ↦ ENNReal.ofReal (c ^ θ) *
        ((fun u : ℝ ↦ ENNReal.ofReal (u ^ (-θ)) * eKFunctional N₀ N₁ u x) ∘ (c * ·)) t := by
    filter_upwards [TauCeti.ae_pos_multHaar] with t ht
    simp only [Function.comp_apply]
    rw [mul_comm t c, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hc.le _),
      Real.mul_rpow hc.le ht.le, Real.rpow_neg hc.le, ← mul_assoc,
      mul_inv_cancel₀ (Real.rpow_pos_of_pos hc θ).ne', one_mul]
  rw [eLpNorm_congr_ae hcongr, eLpNorm_ennreal_const_mul (ENNReal.ofReal (c ^ θ)) hmeas_comp q,
    eLpNorm_comp_measurePreserving hmeas_G hmp, eRealInterpNorm_def]

/-- **Linear operator interpolation** for extended quasi-norms:
if `T : E → F` is additive and `Mᵢ (T x) ≤ Fᵢ Nᵢ x` (`i = 0, 1`, `0 < F₀, F₁`), then
`‖T x‖_{(M₀, M₁)_{θ, τ}} ≤ F₀^{1 - θ} F₁^θ ‖x‖_{(N₀, N₁)_{θ, τ}}`. -/
theorem eRealInterpNorm_linear_le {E F : Type*} [Add E] [Add F]
    {N₀ N₁ : E → ℝ≥0∞} {M₀ M₁ : F → ℝ≥0∞} (T : E → F)
    (hT_add : ∀ x₀ x₁ : E, T (x₀ + x₁) = T x₀ + T x₁)
    {F₀ F₁ : ℝ} (hF₀ : 0 < F₀) (hF₁ : 0 < F₁)
    (hb₀ : ∀ x : E, M₀ (T x) ≤ ENNReal.ofReal F₀ * N₀ x)
    (hb₁ : ∀ x : E, M₁ (T x) ≤ ENNReal.ofReal F₁ * N₁ x)
    (θ : ℝ) (τ : ℝ≥0∞) (x : E) :
    eRealInterpNorm M₀ M₁ θ τ (T x) ≤
      ENNReal.ofReal (F₀ ^ (1 - θ) * F₁ ^ θ) * eRealInterpNorm N₀ N₁ θ τ x := by
  set c : ℝ := F₁ / F₀
  have hc : 0 < c := div_pos hF₁ hF₀
  have hF₀_ne0 : ENNReal.ofReal F₀ ≠ 0 := (ENNReal.ofReal_pos.2 hF₀).ne'
  have hF₀_netop : ENNReal.ofReal F₀ ≠ ∞ := ENNReal.ofReal_ne_top
  have hmeas_L : AEStronglyMeasurable
      (fun t : ℝ ↦ ENNReal.ofReal (t ^ (-θ)) * eKFunctional M₀ M₁ t (T x)) TauCeti.multHaar :=
    ((ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).mul
      (measurable_eKFunctional M₀ M₁ (T x))).aestronglyMeasurable
  have hmeas_R : AEStronglyMeasurable
      (fun t : ℝ ↦ ENNReal.ofReal (t ^ (-θ)) * eKFunctional N₀ N₁ (t * c) x) TauCeti.multHaar :=
    ((ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).mul
      ((measurable_eKFunctional N₀ N₁ x).comp (measurable_mul_const c))).aestronglyMeasurable
  have hpt : ∀ t > 0, ENNReal.ofReal (t ^ (-θ)) * eKFunctional M₀ M₁ t (T x) ≤
      ENNReal.ofReal F₀ * (ENNReal.ofReal (t ^ (-θ)) * eKFunctional N₀ N₁ (t * c) x) := by
    intro t ht
    rw [mul_left_comm (ENNReal.ofReal F₀)]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    rw [eKFunctional_def N₀ N₁, ENNReal.mul_iInf_of_ne hF₀_ne0 hF₀_netop]
    refine le_iInf fun x₀ ↦ ?_
    rw [ENNReal.mul_iInf_of_ne hF₀_ne0 hF₀_netop]
    refine le_iInf fun x₁ ↦ ?_
    rw [ENNReal.mul_iInf_of_ne hF₀_ne0 hF₀_netop]
    refine le_iInf fun hsum ↦ ?_
    have hTsum : T x₀ + T x₁ = T x := by rw [← hT_add, hsum]
    refine (eKFunctional_le hTsum).trans ?_
    have hF1_eq : ENNReal.ofReal t * ENNReal.ofReal F₁ =
        ENNReal.ofReal F₀ * ENNReal.ofReal (t * c) := by
      rw [← ENNReal.ofReal_mul ht.le, ← ENNReal.ofReal_mul hF₀.le,
        show t * F₁ = F₀ * (t * c) by dsimp only [c]; field_simp]
    calc M₀ (T x₀) + ENNReal.ofReal t * M₁ (T x₁)
        ≤ ENNReal.ofReal F₀ * N₀ x₀ + ENNReal.ofReal t * (ENNReal.ofReal F₁ * N₁ x₁) :=
          add_le_add (hb₀ x₀) (mul_le_mul_of_nonneg_left (hb₁ x₁) zero_le)
      _ = ENNReal.ofReal F₀ * (N₀ x₀ + ENNReal.ofReal (t * c) * N₁ x₁) := by
          rw [← mul_assoc, hF1_eq, mul_add, mul_assoc]
  calc eRealInterpNorm M₀ M₁ θ τ (T x)
      ≤ eLpNorm (fun t : ℝ ↦ ENNReal.ofReal F₀ *
          (ENNReal.ofReal (t ^ (-θ)) * eKFunctional N₀ N₁ (t * c) x)) τ TauCeti.multHaar := by
        refine eLpNorm_mono_eNorm_ae hmeas_L ?_
        filter_upwards [TauCeti.ae_pos_multHaar] with t ht
        simpa only [eNorm_eq_self] using hpt t ht
    _ = ENNReal.ofReal (F₀ ^ (1 - θ) * F₁ ^ θ) * eRealInterpNorm N₀ N₁ θ τ x := by
        rw [eLpNorm_ennreal_const_mul (ENNReal.ofReal F₀) hmeas_R τ,
          eRealInterpNorm_dilation_comp N₀ N₁ hc θ τ x, ← mul_assoc, ← ENNReal.ofReal_mul hF₀.le]
        congr 2
        dsimp only [c]
        rw [Real.div_rpow hF₁.le hF₀.le, div_eq_mul_inv, ← Real.rpow_neg hF₀.le]
        nth_rw 1 [← Real.rpow_one F₀]
        rw [mul_left_comm, ← Real.rpow_add hF₀, sub_eq_add_neg, mul_comm]

/-- **Quasilinear operator interpolation** (`prop:net-quasi-reiteration(2)`):
if `T : E → (Ω → ℝ)` satisfies `|T(x₀ + x₁)(ω)| ≤ κ (|T x₀(ω)| + |T x₁(ω)|)` a.e. and
`Mᵢ (T x) ≤ Fᵢ Nᵢ x` (`i = 0, 1`, `0 < F₀, F₁`) for monotone scale-homogeneous functionals
`M₀, M₁`, then
`‖T x‖_{(M₀, M₁)_{θ, τ}} ≤ κ F₀^{1 - θ} F₁^θ ‖x‖_{(N₀, N₁)_{θ, τ}}`. -/
theorem eRealInterpNorm_quasilinear_le {E Ω : Type*} [Add E] [MeasurableSpace Ω] {μ : Measure Ω}
    {N₀ N₁ : E → ℝ≥0∞} {M₀ M₁ : (Ω → ℝ) → ℝ≥0∞} (T : E → (Ω → ℝ))
    {κ F₀ F₁ : ℝ} (hκ : 0 < κ) (hF₀ : 0 < F₀) (hF₁ : 0 < F₁)
    (hM₀_smul : ∀ (c : ℝ) (u : Ω → ℝ), 0 ≤ c → M₀ (c • u) = ENNReal.ofReal c * M₀ u)
    (hM₁_smul : ∀ (c : ℝ) (u : Ω → ℝ), 0 ≤ c → M₁ (c • u) = ENNReal.ofReal c * M₁ u)
    (hM₀_mono : ∀ u v : Ω → ℝ, AEStronglyMeasurable u μ → M₀ v < ∞ →
      (∀ᵐ ω ∂μ, |u ω| ≤ v ω) → M₀ u ≤ M₀ v)
    (hM₁_mono : ∀ u v : Ω → ℝ, AEStronglyMeasurable u μ → M₁ v < ∞ →
      (∀ᵐ ω ∂μ, |u ω| ≤ v ω) → M₁ u ≤ M₁ v)
    (hT_meas₀ : ∀ x₀ : E, N₀ x₀ < ∞ → AEStronglyMeasurable (T x₀) μ)
    (hT_meas₁ : ∀ x₁ : E, N₁ x₁ < ∞ → AEStronglyMeasurable (T x₁) μ)
    (hT_quasi : ∀ x₀ x₁ : E, N₀ x₀ < ∞ → N₁ x₁ < ∞ →
      ∀ᵐ ω ∂μ, |T (x₀ + x₁) ω| ≤ κ * (|T x₀ ω| + |T x₁ ω|))
    (hb₀ : ∀ x₀ : E, N₀ x₀ < ∞ → M₀ (fun ω ↦ |T x₀ ω|) ≤ ENNReal.ofReal F₀ * N₀ x₀)
    (hb₁ : ∀ x₁ : E, N₁ x₁ < ∞ → M₁ (fun ω ↦ |T x₁ ω|) ≤ ENNReal.ofReal F₁ * N₁ x₁)
    (θ : ℝ) {τ : ℝ≥0∞} (hτ : τ ≠ 0) (x : E) (hTx_meas : AEStronglyMeasurable (T x) μ) :
    eRealInterpNorm M₀ M₁ θ τ (T x) ≤
      ENNReal.ofReal (κ * (F₀ ^ (1 - θ) * F₁ ^ θ)) * eRealInterpNorm N₀ N₁ θ τ x := by
  have hconst_pos : 0 < κ * (F₀ ^ (1 - θ) * F₁ ^ θ) := by positivity
  by_cases hfin : ∃ x₀ x₁, x₀ + x₁ = x ∧ N₀ x₀ < ∞ ∧ N₁ x₁ < ∞
  · set c : ℝ := F₁ / F₀
    have hc : 0 < c := div_pos hF₁ hF₀
    have hκF₀_pos : 0 < κ * F₀ := mul_pos hκ hF₀
    have hκF₀_ne0 : ENNReal.ofReal (κ * F₀) ≠ 0 := (ENNReal.ofReal_pos.2 hκF₀_pos).ne'
    have hκF₀_netop : ENNReal.ofReal (κ * F₀) ≠ ∞ := ENNReal.ofReal_ne_top
    have hmeas_L : AEStronglyMeasurable
        (fun t : ℝ ↦ ENNReal.ofReal (t ^ (-θ)) * eKFunctional M₀ M₁ t (T x)) TauCeti.multHaar :=
      ((ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).mul
        (measurable_eKFunctional M₀ M₁ (T x))).aestronglyMeasurable
    have hmeas_R : AEStronglyMeasurable
        (fun t : ℝ ↦ ENNReal.ofReal (t ^ (-θ)) * eKFunctional N₀ N₁ (t * c) x) TauCeti.multHaar :=
      ((ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).mul
        ((measurable_eKFunctional N₀ N₁ x).comp (measurable_mul_const c))).aestronglyMeasurable
    have hpt : ∀ t > 0, ENNReal.ofReal (t ^ (-θ)) * eKFunctional M₀ M₁ t (T x) ≤
        ENNReal.ofReal (κ * F₀) *
          (ENNReal.ofReal (t ^ (-θ)) * eKFunctional N₀ N₁ (t * c) x) := by
      intro t ht
      rw [mul_left_comm (ENNReal.ofReal (κ * F₀))]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      rw [eKFunctional_def N₀ N₁, ENNReal.mul_iInf_of_ne hκF₀_ne0 hκF₀_netop]
      refine le_iInf fun x₀ ↦ ?_
      rw [ENNReal.mul_iInf_of_ne hκF₀_ne0 hκF₀_netop]
      refine le_iInf fun x₁ ↦ ?_
      rw [ENNReal.mul_iInf_of_ne hκF₀_ne0 hκF₀_netop]
      refine le_iInf fun hsum ↦ ?_
      by_cases hx₀ : N₀ x₀ = ∞
      · simp [hx₀, ENNReal.mul_top hκF₀_ne0]
      by_cases hx₁ : N₁ x₁ = ∞
      · have hmul_ne0 : ENNReal.ofReal (κ * F₀) * ENNReal.ofReal (t * c) ≠ 0 := by positivity
        simp [hx₁, mul_add, ← mul_assoc, ENNReal.mul_top hmul_ne0]
      have hx₀_lt : N₀ x₀ < ∞ := lt_top_iff_ne_top.2 hx₀
      have hx₁_lt : N₁ x₁ < ∞ := lt_top_iff_ne_top.2 hx₁
      have hm₀ : AEStronglyMeasurable (T x₀) μ := hT_meas₀ x₀ hx₀_lt
      have hm₁ : AEStronglyMeasurable (T x₁) μ := hT_meas₁ x₁ hx₁_lt
      set s : Ω → ℝ := fun ω ↦ |T x₀ ω| + |T x₁ ω|
      set y₀ : Ω → ℝ := fun ω ↦ (|T x₀ ω| / s ω) * T x ω
      set y₁ : Ω → ℝ := T x - y₀
      have hy_sum : y₀ + y₁ = T x := add_sub_cancel _ _
      have hs_meas : AEMeasurable s μ :=
        (continuous_abs.measurable.comp_aemeasurable hm₀.aemeasurable).add
          (continuous_abs.measurable.comp_aemeasurable hm₁.aemeasurable)
      have hy₀_meas : AEStronglyMeasurable y₀ μ :=
        (((continuous_abs.measurable.comp_aemeasurable hm₀.aemeasurable).div hs_meas).mul
          hTx_meas.aemeasurable).aestronglyMeasurable
      have hy₁_meas : AEStronglyMeasurable y₁ μ := hTx_meas.sub hy₀_meas
      have hquasi_ae : ∀ᵐ ω ∂μ, |T x ω| ≤ κ * s ω := by
        simpa [s, hsum] using hT_quasi x₀ x₁ hx₀_lt hx₁_lt
      have hy₀_abs : ∀ᵐ ω ∂μ, |y₀ ω| ≤ (κ • fun ω ↦ |T x₀ ω|) ω := by
        filter_upwards [hquasi_ae] with ω hω
        simp only [y₀, Pi.smul_apply, smul_eq_mul]
        by_cases hs0 : s ω = 0
        · simp only [hs0, div_zero, zero_mul, abs_zero]
          exact mul_nonneg hκ.le (abs_nonneg _)
        · have hs_pos : 0 < s ω :=
            lt_of_le_of_ne (add_nonneg (abs_nonneg _) (abs_nonneg _)) (Ne.symm hs0)
          have hdiv_le : |T x ω| / s ω ≤ κ := (div_le_iff₀ hs_pos).2 hω
          rw [abs_mul, abs_div, abs_of_nonneg (abs_nonneg _), abs_of_pos hs_pos,
            div_mul_comm, mul_comm (|T x ω| / s ω)]
          exact (mul_le_mul_of_nonneg_left hdiv_le (abs_nonneg _)).trans_eq (mul_comm _ κ)
      have hy₁_abs : ∀ᵐ ω ∂μ, |y₁ ω| ≤ (κ • fun ω ↦ |T x₁ ω|) ω := by
        filter_upwards [hquasi_ae] with ω hω
        simp only [y₁, y₀, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hs0 : s ω = 0
        · have h0b : |T x₁ ω| = 0 := by
            linarith [abs_nonneg (T x₀ ω), abs_nonneg (T x₁ ω)]
          have hTx0 : T x ω = 0 := by
            have hle0 : |T x ω| ≤ 0 := by simpa [hs0] using hω
            exact abs_nonpos_iff.1 hle0
          simp [hs0, h0b, hTx0]
        · have hs_pos : 0 < s ω :=
            lt_of_le_of_ne (add_nonneg (abs_nonneg _) (abs_nonneg _)) (Ne.symm hs0)
          have hs0' : |T x₀ ω| + |T x₁ ω| ≠ 0 := hs0
          have hid : T x ω - (|T x₀ ω| / s ω) * T x ω = (|T x₁ ω| / s ω) * T x ω := by
            dsimp only [s]
            field_simp [hs0']
            ring
          have hdiv_le : |T x ω| / s ω ≤ κ := (div_le_iff₀ hs_pos).2 hω
          rw [hid, abs_mul, abs_div, abs_of_nonneg (abs_nonneg _), abs_of_pos hs_pos,
            div_mul_comm, mul_comm (|T x ω| / s ω)]
          exact (mul_le_mul_of_nonneg_left hdiv_le (abs_nonneg _)).trans_eq (mul_comm _ κ)
      have hM₀_fin : M₀ (κ • fun ω ↦ |T x₀ ω|) < ∞ := by
        rw [hM₀_smul κ _ hκ.le]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          ((hb₀ x₀ hx₀_lt).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hx₀_lt))
      have hM₁_fin : M₁ (κ • fun ω ↦ |T x₁ ω|) < ∞ := by
        rw [hM₁_smul κ _ hκ.le]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          ((hb₁ x₁ hx₁_lt).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hx₁_lt))
      have hM₀_y₀ : M₀ y₀ ≤ ENNReal.ofReal (κ * F₀) * N₀ x₀ := by
        refine (hM₀_mono y₀ (κ • fun ω ↦ |T x₀ ω|) hy₀_meas hM₀_fin hy₀_abs).trans ?_
        rw [hM₀_smul κ _ hκ.le]
        refine (mul_le_mul_of_nonneg_left (hb₀ x₀ hx₀_lt) zero_le).trans_eq ?_
        rw [← mul_assoc, ← ENNReal.ofReal_mul hκ.le]
      have hM₁_y₁ : ENNReal.ofReal t * M₁ y₁ ≤
          ENNReal.ofReal (κ * F₀) * (ENNReal.ofReal (t * c) * N₁ x₁) := by
        have h1 : M₁ y₁ ≤ ENNReal.ofReal (κ * F₁) * N₁ x₁ := by
          refine (hM₁_mono y₁ (κ • fun ω ↦ |T x₁ ω|) hy₁_meas hM₁_fin hy₁_abs).trans ?_
          rw [hM₁_smul κ _ hκ.le]
          refine (mul_le_mul_of_nonneg_left (hb₁ x₁ hx₁_lt) zero_le).trans_eq ?_
          rw [← mul_assoc, ← ENNReal.ofReal_mul hκ.le]
        have hF1_eq : ENNReal.ofReal t * ENNReal.ofReal (κ * F₁) =
            ENNReal.ofReal (κ * F₀) * ENNReal.ofReal (t * c) := by
          rw [← ENNReal.ofReal_mul ht.le, ← ENNReal.ofReal_mul hκF₀_pos.le,
            show t * (κ * F₁) = κ * F₀ * (t * c) by dsimp only [c]; field_simp]
        calc ENNReal.ofReal t * M₁ y₁
            ≤ ENNReal.ofReal t * (ENNReal.ofReal (κ * F₁) * N₁ x₁) :=
              mul_le_mul_of_nonneg_left h1 zero_le
          _ = ENNReal.ofReal (κ * F₀) * (ENNReal.ofReal (t * c) * N₁ x₁) := by
              rw [← mul_assoc, hF1_eq, mul_assoc]
      exact (eKFunctional_le hy_sum).trans
        ((add_le_add hM₀_y₀ hM₁_y₁).trans_eq (mul_add _ _ _).symm)
    calc eRealInterpNorm M₀ M₁ θ τ (T x)
        ≤ eLpNorm (fun t : ℝ ↦ ENNReal.ofReal (κ * F₀) *
            (ENNReal.ofReal (t ^ (-θ)) * eKFunctional N₀ N₁ (t * c) x)) τ TauCeti.multHaar := by
          refine eLpNorm_mono_eNorm_ae hmeas_L ?_
          filter_upwards [TauCeti.ae_pos_multHaar] with t ht
          simpa only [eNorm_eq_self] using hpt t ht
      _ = ENNReal.ofReal (κ * (F₀ ^ (1 - θ) * F₁ ^ θ)) * eRealInterpNorm N₀ N₁ θ τ x := by
          rw [eLpNorm_ennreal_const_mul (ENNReal.ofReal (κ * F₀)) hmeas_R τ,
            eRealInterpNorm_dilation_comp N₀ N₁ hc θ τ x, ← mul_assoc,
            ← ENNReal.ofReal_mul hκF₀_pos.le]
          congr 2
          dsimp only [c]
          rw [Real.div_rpow hF₁.le hF₀.le, div_eq_mul_inv, ← Real.rpow_neg hF₀.le,
            mul_assoc κ F₀ _, mul_left_comm F₀ (F₁ ^ θ) (F₀ ^ (-θ))]
          nth_rw 1 [← Real.rpow_one F₀]
          rw [← Real.rpow_add hF₀, sub_eq_add_neg, mul_comm (F₁ ^ θ)]
  · push Not at hfin
    have hK_top : ∀ t > 0, eKFunctional N₀ N₁ t x = ∞ := by
      intro t ht
      refine eq_top_iff.2 (le_eKFunctional_iff.2 fun x₀ x₁ hsum ↦ ?_)
      by_cases h0 : N₀ x₀ = ∞
      · simp [h0]
      · have h0_lt : N₀ x₀ < ∞ := lt_top_iff_ne_top.2 h0
        have h1_top : N₁ x₁ = ∞ := eq_top_iff.2 (hfin x₀ x₁ hsum h0_lt)
        have ht_ne0 : ENNReal.ofReal t ≠ 0 := (ENNReal.ofReal_pos.2 ht).ne'
        simp [h1_top, ENNReal.mul_top ht_ne0]
    have hRHS_top : eRealInterpNorm N₀ N₁ θ τ x = ∞ := by
      have hcongr : (fun t : ℝ ↦ ENNReal.ofReal (t ^ (-θ)) * eKFunctional N₀ N₁ t x) =ᵐ[
          TauCeti.multHaar] fun _ : ℝ ↦ ∞ := by
        filter_upwards [TauCeti.ae_pos_multHaar] with t ht
        have hpow_ne0 : ENNReal.ofReal (t ^ (-θ)) ≠ 0 :=
          (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos ht _)).ne'
        rw [hK_top t ht, ENNReal.mul_top hpow_ne0]
      rw [eRealInterpNorm_def, eLpNorm_congr_ae hcongr]
      have hne0 : TauCeti.multHaar (univ : Set ℝ) ≠ 0 := by
        intro h0
        have h1 : TauCeti.multHaar (Icc 1 (Real.exp 1)) = 0 :=
          measure_mono_null (subset_univ _) h0
        simp at h1
      have hμ : TauCeti.multHaar ≠ 0 := fun h ↦ by simp [h] at hne0
      by_cases hτ_top : τ = ∞
      · subst hτ_top
        rw [eLpNorm_exponent_top aestronglyMeasurable_const, eLpNormEssSup, essSup_const _ hμ]
        rfl
      · have hτ_pos : 0 < τ.toReal := ENNReal.toReal_pos hτ hτ_top
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hτ hτ_top aestronglyMeasurable_const]
        change (∫⁻ _ : ℝ, (⊤ : ℝ≥0∞) ^ τ.toReal ∂TauCeti.multHaar) ^ (1 / τ.toReal) = ∞
        rw [ENNReal.top_rpow_of_pos hτ_pos, lintegral_const, ENNReal.top_mul hne0,
          ENNReal.top_rpow_of_pos (one_div_pos.2 hτ_pos)]
    have hc_ne0 : ENNReal.ofReal (κ * (F₀ ^ (1 - θ) * F₁ ^ θ)) ≠ 0 :=
      (ENNReal.ofReal_pos.2 hconst_pos).ne'
    rw [hRHS_top, ENNReal.mul_top hc_ne0]
    exact le_top

/-- Quasilinear operator interpolation specialized to `eNetFullNorm` on net spaces. -/
theorem eRealInterpNorm_eNetFullNorm_quasilinear_le {n : ℕ}
    {M M' : Set (Set (Fin n → ℝ))} (T : ((Fin n → ℝ) → ℝ) → ((Fin n → ℝ) → ℝ))
    {p₀ p₁ q₀ q₁ σ : ℝ≥0∞} {κ F₀ F₁ : ℝ} (hκ : 0 < κ) (hF₀ : 0 < F₀) (hF₁ : 0 < F₁)
    (hT_meas₀ : ∀ g₀, MemNetSpace g₀ M p₀ σ → AEStronglyMeasurable (T g₀) volume)
    (hT_meas₁ : ∀ g₁, MemNetSpace g₁ M p₁ σ → AEStronglyMeasurable (T g₁) volume)
    (hT_quasi : ∀ g₀ g₁, MemNetSpace g₀ M p₀ σ → MemNetSpace g₁ M p₁ σ →
      ∀ᵐ x ∂volume, |T (g₀ + g₁) x| ≤ κ * (|T g₀ x| + |T g₁ x|))
    (hb₀ : ∀ g₀, MemNetSpace g₀ M p₀ σ →
      eNetFullNorm (fun x ↦ |T g₀ x|) M' q₀ ∞ ≤ ENNReal.ofReal F₀ * eNetNorm g₀ M p₀ σ)
    (hb₁ : ∀ g₁, MemNetSpace g₁ M p₁ σ →
      eNetFullNorm (fun x ↦ |T g₁ x|) M' q₁ ∞ ≤ ENNReal.ofReal F₁ * eNetNorm g₁ M p₁ σ)
    (θ : ℝ) {τ : ℝ≥0∞} (hτ : τ ≠ 0) (f : (Fin n → ℝ) → ℝ)
    (hTf_meas : AEStronglyMeasurable (T f) volume) :
    eRealInterpNorm (fun u ↦ eNetFullNorm u M' q₀ ∞) (fun u ↦ eNetFullNorm u M' q₁ ∞)
        θ τ (T f) ≤
      ENNReal.ofReal (κ * (F₀ ^ (1 - θ) * F₁ ^ θ)) *
        eRealInterpNorm (fun g ↦ eNetFullNorm g M p₀ σ) (fun g ↦ eNetFullNorm g M p₁ σ)
          θ τ f := by
  refine eRealInterpNorm_quasilinear_le T hκ hF₀ hF₁
    (fun c u hc ↦ by simpa [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hc] using
      eNetFullNorm_smul c u M' q₀ ∞)
    (fun c u hc ↦ by simpa [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hc] using
      eNetFullNorm_smul c u M' q₁ ∞)
    (fun u v hu hv hle ↦ eNetFullNorm_mono_of_abs_le hu hv hle)
    (fun u v hu hv hle ↦ eNetFullNorm_mono_of_abs_le hu hv hle)
    (fun g₀ hg₀ ↦ hT_meas₀ g₀ ((memNetSpace_iff_eNetFullNorm_lt_top g₀ M p₀ σ).2 hg₀))
    (fun g₁ hg₁ ↦ hT_meas₁ g₁ ((memNetSpace_iff_eNetFullNorm_lt_top g₁ M p₁ σ).2 hg₁))
    (fun g₀ g₁ hg₀ hg₁ ↦ hT_quasi g₀ g₁
      ((memNetSpace_iff_eNetFullNorm_lt_top g₀ M p₀ σ).2 hg₀)
      ((memNetSpace_iff_eNetFullNorm_lt_top g₁ M p₁ σ).2 hg₁))
    (fun g₀ hg₀ ↦ by
      have hm := (memNetSpace_iff_eNetFullNorm_lt_top g₀ M p₀ σ).2 hg₀
      rw [eNetFullNorm_eq_of_isNetIntegrable hm.1]
      exact hb₀ g₀ hm)
    (fun g₁ hg₁ ↦ by
      have hm := (memNetSpace_iff_eNetFullNorm_lt_top g₁ M p₁ σ).2 hg₁
      rw [eNetFullNorm_eq_of_isNetIntegrable hm.1]
      exact hb₁ g₁ hm)
    θ hτ f hTf_meas

end QuasilinearInterpolation

end

end PaperLib.MeasureTheory

