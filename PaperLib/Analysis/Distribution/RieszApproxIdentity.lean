module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-!
# One-Sided Riesz Approximate Identity and Distributional Derivative Pairings

Gel'fand–Shilov one-sided Riesz approximate-identity kernel on `(0, ∞)`,
`g_ε(t) = t ^ (ε - 1) / Γ(ε)` (`ε > 0`, `t > 0`), its admissible test-function classes,
distributional pairings modeling `δ_+(t)` and `(-1)^m (d^m / dt^m) δ_+(t)`, pointwise iterated
derivatives, exact Laplace and damped-power evaluations, bridges from compactly supported smooth
functions and `𝓢(ℝ, ℝ)`, and non-vacuity / sharpness witnesses.

## Main declarations

* `Distribution.rieszPosKernel`, `Distribution.setIntegral_Ioc_rieszPosKernel`,
  `Distribution.tendsto_setIntegral_Ioc_rieszPosKernel`,
  `Distribution.integral_rieszPosKernel_mul_exp`
* `Distribution.IsRieszTestFun`, `Distribution.IsRieszDerivTestFun`,
  `Distribution.rieszPair`, `Distribution.rieszDerivPair`
* `Distribution.integrableOn_rieszPosKernel_mul`, `Distribution.tendsto_rieszPair_nhdsGT_zero`,
  `Distribution.tendsto_rieszDerivPair_nhdsGT_zero`, `Distribution.rieszPair_add_one_deriv`
* `Distribution.iteratedDeriv_rieszPosKernel`,
  `Distribution.neg_one_pow_mul_iteratedDeriv_rieszPosKernel`,
  `Distribution.tendsto_sub_mul_factorial_div_iteratedDeriv_rieszPosKernel`
* `Distribution.isRieszTestFun_pow_mul_exp`, `Distribution.isRieszDerivTestFun_pow_mul_exp`,
  `Distribution.iteratedDeriv_pow_mul_exp_zero`,
  `Distribution.iteratedDeriv_pow_mul_exp_zero_eq_Gamma`,
  `Distribution.tendsto_rieszDerivPair_pow_mul_exp`,
  `Distribution.integral_iteratedDeriv_rieszPosKernel_mul_pow_exp`,
  `Distribution.tendsto_integral_iteratedDeriv_rieszPosKernel_mul_pow_exp`,
  `Distribution.tendsto_rieszDerivPair_factorial_two_mul_exp`,
  `Distribution.tendsto_limUnder_rieszDerivPair_factorial_two_mul_exp`,
  `Distribution.tendsto_rieszDerivPair_factorial_two_flat_exp`
* `Distribution.isRieszTestFun_of_continuous_hasCompactSupport`,
  `Distribution.isRieszDerivTestFun_of_contDiff_hasCompactSupport`,
  `Distribution.isRieszTestFun_schwartzMap`, `Distribution.isRieszDerivTestFun_schwartzMap`
* `Distribution.isRieszTestFun_exp_neg`, `Distribution.rieszPair_exp_neg`,
  `Distribution.not_isRieszTestFun_const_one`, `Distribution.not_integrableOn_rieszPosKernel_Ioi`,
  `Distribution.not_isRieszDerivTestFun_pow`
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff SchwartzMap

namespace Distribution

/-! ### Private Gamma and calculus helpers -/

private theorem tendsto_Gamma_add_one_nhdsGT_zero :
    Tendsto (fun ε : ℝ ↦ Real.Gamma (ε + 1)) (𝓝[>] 0) (𝓝 1) := by
  have hcont : ContinuousAt Real.Gamma 1 :=
    (Real.differentiableAt_Gamma fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt
  have h1c : Continuous (fun ε : ℝ ↦ ε + 1) := continuous_id.add continuous_const
  have h1 : Tendsto (fun ε : ℝ ↦ ε + 1) (𝓝 (0 : ℝ)) (𝓝 1) := by
    simpa only [zero_add] using h1c.tendsto (0 : ℝ)
  exact (by simpa only [Function.comp_def, Real.Gamma_one] using hcont.tendsto.comp h1 :
    Tendsto (fun ε : ℝ ↦ Real.Gamma (ε + 1)) (𝓝 (0 : ℝ)) (𝓝 1)).mono_left nhdsWithin_le_nhds

private theorem tendsto_inv_Gamma_nhdsGT_zero :
    Tendsto (fun ε : ℝ ↦ (Real.Gamma ε)⁻¹) (𝓝[>] 0) (𝓝 0) := by
  have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hdiv : Tendsto (fun ε : ℝ ↦ ε * (Real.Gamma (ε + 1))⁻¹) (𝓝[>] 0) (𝓝 0) := by
    simpa only [inv_one, mul_one] using
      hid.mul (tendsto_Gamma_add_one_nhdsGT_zero.inv₀ one_ne_zero)
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [Real.Gamma_add_one hε.ne']
  field_simp [hε.ne', (Real.Gamma_pos_of_pos hε).ne']

private theorem integrableOn_rpow_mul_exp {s η : ℝ} (hs : 0 < s) (hη : 0 < η) :
    IntegrableOn (fun t : ℝ ↦ t ^ (s - 1) * Real.exp (-η * t)) (Ioi 0) := by
  have hcomp : IntegrableOn (fun t : ℝ ↦ Real.exp (-(η * t)) * (η * t) ^ (s - 1)) (Ioi 0) := by
    rw [integrableOn_Ioi_comp_mul_left_iff (fun x ↦ Real.exp (-x) * x ^ (s - 1)) 0 hη, mul_zero]
    exact Real.GammaIntegral_convergent hs
  refine IntegrableOn.congr_fun (hcomp.const_mul (η ^ (s - 1))⁻¹) (fun t (ht : 0 < t) ↦ ?_)
    measurableSet_Ioi
  rw [Real.mul_rpow hη.le ht.le, neg_mul]
  field_simp [(Real.rpow_pos_of_pos hη (s - 1)).ne']

private theorem Gamma_ne_zero_of_forall_ne_sub {m : ℕ} {ε : ℝ}
    (hε : ∀ n : ℕ, ε ≠ (m : ℝ) - (n : ℝ)) : Real.Gamma (ε - (m : ℝ)) ≠ 0 :=
  Real.Gamma_ne_zero fun n hn ↦ hε n (by linarith)

private theorem forall_ne_sub_of_mem_Ioo (m : ℕ) {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    ∀ n : ℕ, ε ≠ (m : ℝ) - (n : ℝ) := fun n hn ↦ by
  have hmn : n < m := by exact_mod_cast (sub_pos.mp (hn ▸ hε.1))
  have hle : ((n : ℕ) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hmn
  linarith [hε.2]

private theorem Gamma_eq_neg_one_pow_mul_prod_mul_Gamma_sub (m : ℕ) {ε : ℝ}
    (hε : ∀ n : ℕ, ε ≠ (m : ℝ) - (n : ℝ)) :
    Real.Gamma ε =
      (-1 : ℝ) ^ m * (∏ j ∈ Finset.range m, ((j + 1 : ℝ) - ε)) * Real.Gamma (ε - (m : ℝ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hprev : ∀ n : ℕ, ε ≠ (m : ℝ) - (n : ℝ) := fun n hn ↦ hε (n + 1) (by push_cast; linarith)
    have hstep : ε - ((m + 1 : ℕ) : ℝ) ≠ 0 := fun hz ↦ hε 0 (by push_cast at hz ⊢; linarith)
    rw [ih hprev, pow_succ, Finset.prod_range_succ,
      show ε - (m : ℝ) = (ε - ((m + 1 : ℕ) : ℝ)) + 1 by push_cast; ring,
      Real.Gamma_add_one hstep]
    push_cast; ring

private theorem tendsto_prod_range_sub (m : ℕ) :
    Tendsto (fun ε : ℝ ↦ ∏ j ∈ Finset.range m, ((j + 1 : ℝ) - ε))
      (𝓝[>] 0) (𝓝 (m.factorial : ℝ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hc : Continuous (fun ε : ℝ ↦ ((m : ℝ) + 1) - ε) := continuous_const.sub continuous_id
    have hlast : Tendsto (fun ε : ℝ ↦ ((m : ℝ) + 1) - ε) (𝓝[>] 0) (𝓝 ((m : ℝ) + 1)) := by
      simpa only [sub_zero] using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    have hmul : Tendsto (fun ε : ℝ ↦ (∏ j ∈ Finset.range m, ((j + 1 : ℝ) - ε)) *
        (((m : ℝ) + 1) - ε)) (𝓝[>] 0) (𝓝 (((m + 1).factorial : ℝ))) := by
      simpa only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        mul_comm ((m : ℝ) + 1)] using ih.mul hlast
    exact hmul.congr fun ε ↦ by rw [Finset.prod_range_succ]

private theorem iteratedDeriv_exp_neg_mul (r : ℕ) (η t : ℝ) :
    iteratedDeriv r (fun x : ℝ ↦ Real.exp (-η * x)) t = (-η) ^ r * Real.exp (-η * t) := by
  induction r generalizing t with
  | zero => simp
  | succ r ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv r (fun x : ℝ ↦ Real.exp (-η * x)) =
      fun x : ℝ ↦ (-η) ^ r * Real.exp (-η * x) from funext ih]
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-η * x)) (Real.exp (-η * t) * (-η)) t := by
      simpa only [Function.comp_def, id_eq, mul_one] using
        (Real.hasDerivAt_exp (-η * t)).comp t ((hasDerivAt_id t).const_mul (-η))
    rw [(hexp.const_mul ((-η) ^ r)).deriv, pow_succ]; ring

private theorem contDiff_pow_mul_exp (k m : ℕ) (η : ℝ) :
    ContDiff ℝ (m : ℕ) (fun t : ℝ ↦ t ^ k * Real.exp (-η * t)) :=
  (contDiff_id.pow k).mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))

private theorem not_integrableOn_const_one_Ioi (a : ℝ) :
    ¬ IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioi a) := fun h ↦ by
  have hfin : IsFiniteMeasure (volume.restrict (Ioi a)) :=
    ((integrable_const_iff (c := (1 : ℝ))).mp h).resolve_left one_ne_zero
  have hlt : volume (Ioi a) < ⊤ := by
    simpa only [Measure.restrict_apply_univ] using hfin.measure_univ_lt_top
  simp [Real.volume_Ioi] at hlt

/-! ### One-sided Riesz kernel and elementary properties -/

/-- The Gel'fand–Shilov one-sided Riesz approximate-identity kernel `t ^ (ε - 1) / Γ(ε)`. -/
def rieszPosKernel (ε t : ℝ) : ℝ := t ^ (ε - 1) / Real.Gamma ε

/-- Definitional formula for `Distribution.rieszPosKernel`. -/
theorem rieszPosKernel_def : rieszPosKernel = fun ε t : ℝ ↦ t ^ (ε - 1) / Real.Gamma ε := rfl

/-- Evaluation formula for `Distribution.rieszPosKernel`. -/
@[simp, grind =]
theorem rieszPosKernel_apply (ε t : ℝ) : rieszPosKernel ε t = t ^ (ε - 1) / Real.Gamma ε := rfl

/-- Positivity of `rieszPosKernel ε t` for `0 < ε` and `0 < t`. -/
theorem rieszPosKernel_pos {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) : 0 < rieszPosKernel ε t :=
  div_pos (Real.rpow_pos_of_pos ht _) (Real.Gamma_pos_of_pos hε)

/-- Nonnegativity of `rieszPosKernel ε t` for `0 < ε` and `0 ≤ t`. -/
theorem rieszPosKernel_nonneg {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) : 0 ≤ rieszPosKernel ε t :=
  div_nonneg (Real.rpow_nonneg ht _) (Real.Gamma_pos_of_pos hε).le

/-- Positive homogeneity of `rieszPosKernel ε` of degree `ε - 1` on `[0, ∞)`. -/
theorem rieszPosKernel_mul {ε c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) :
    rieszPosKernel ε (c * t) = c ^ (ε - 1) * rieszPosKernel ε t := by
  rw [rieszPosKernel_apply, rieszPosKernel_apply, Real.mul_rpow hc ht, mul_div_assoc]

/-- For `0 < ε` and `0 ≤ a`, `rieszPosKernel ε` is integrable on `(0, a]`. -/
theorem integrableOn_rieszPosKernel_Ioc {ε a : ℝ} (hε : 0 < ε) (ha : 0 ≤ a) :
    IntegrableOn (rieszPosKernel ε) (Ioc 0 a) :=
  ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha).mp
    (intervalIntegral.intervalIntegrable_rpow' (by linarith))).div_const (Real.Gamma ε)

/-- Exact integral of `rieszPosKernel ε` over `(0, a]`: `a ^ ε / Real.Gamma (ε + 1)`. -/
theorem setIntegral_Ioc_rieszPosKernel {ε a : ℝ} (hε : 0 < ε) (ha : 0 ≤ a) :
    ∫ t in Ioc 0 a, rieszPosKernel ε t = a ^ ε / Real.Gamma (ε + 1) := by
  rw [← intervalIntegral.integral_of_le ha]
  simp_rw [rieszPosKernel_apply]
  rw [intervalIntegral.integral_div, integral_rpow (Or.inl (by linarith)),
    show ε - 1 + 1 = ε by ring, Real.zero_rpow hε.ne', sub_zero, div_div,
    ← Real.Gamma_add_one hε.ne']

/-- Exact integral of `rieszPosKernel ε` over `(a, b]` for `0 < ε` and `0 ≤ a ≤ b`. -/
theorem setIntegral_Ioc_rieszPosKernel_sub {ε a b : ℝ} (hε : 0 < ε) (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ t in Ioc a b, rieszPosKernel ε t = (b ^ ε - a ^ ε) / Real.Gamma (ε + 1) := by
  have hint_b := integrableOn_rieszPosKernel_Ioc hε (ha.trans hab)
  have hadd : ∫ t in Ioc 0 b, rieszPosKernel ε t =
      (∫ t in Ioc 0 a, rieszPosKernel ε t) + ∫ t in Ioc a b, rieszPosKernel ε t := by
    rw [← Ioc_union_Ioc_eq_Ioc ha hab,
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (integrableOn_rieszPosKernel_Ioc hε ha) (hint_b.mono_set (Ioc_subset_Ioc_left ha))]
  rw [setIntegral_Ioc_rieszPosKernel hε (ha.trans hab),
    setIntegral_Ioc_rieszPosKernel hε ha] at hadd
  linarith [sub_div (b ^ ε) (a ^ ε) (Real.Gamma (ε + 1))]

/-- Mass concentration: for any `a > 0`, `∫ t in Ioc 0 a, rieszPosKernel ε t → 1` as `ε → 0⁺`. -/
theorem tendsto_setIntegral_Ioc_rieszPosKernel {a : ℝ} (ha : 0 < a) :
    Tendsto (fun ε : ℝ ↦ ∫ t in Ioc 0 a, rieszPosKernel ε t) (𝓝[>] 0) (𝓝 1) := by
  have hcont : Continuous (fun ε : ℝ ↦ a ^ ε) :=
    continuous_const.rpow continuous_id fun _ ↦ Or.inl ha.ne'
  have hpow : Tendsto (fun ε : ℝ ↦ a ^ ε) (𝓝[>] 0) (𝓝 1) := by
    simpa only [Real.rpow_zero] using (hcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hdiv : Tendsto (fun ε : ℝ ↦ a ^ ε * (Real.Gamma (ε + 1))⁻¹) (𝓝[>] 0) (𝓝 1) := by
    simpa only [inv_one, mul_one] using
      hpow.mul (tendsto_Gamma_add_one_nhdsGT_zero.inv₀ one_ne_zero)
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [setIntegral_Ioc_rieszPosKernel hε ha.le, div_eq_mul_inv]

/-- Integrability of `rieszPosKernel ε t * Real.exp (-η * t)` on `(0, ∞)` for `0 < ε, η`. -/
theorem integrableOn_rieszPosKernel_mul_exp {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    IntegrableOn (fun t : ℝ ↦ rieszPosKernel ε t * Real.exp (-η * t)) (Ioi 0) :=
  IntegrableOn.congr_fun ((integrableOn_rpow_mul_exp hε hη).div_const (Real.Gamma ε))
    (fun _ _ ↦ by rw [rieszPosKernel_apply, div_mul_eq_mul_div]) measurableSet_Ioi

/-- Laplace transform of the Riesz kernel: `∫ t in Ioi 0, g_ε(t) * exp (-η * t) = η ^ (-ε)`. -/
theorem integral_rieszPosKernel_mul_exp {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∫ t in Ioi (0 : ℝ), rieszPosKernel ε t * Real.exp (-η * t) = η ^ (-ε) := by
  have hEq : (fun t : ℝ ↦ rieszPosKernel ε t * Real.exp (-η * t)) =
      fun t : ℝ ↦ (t ^ (ε - 1) * Real.exp (-(η * t))) / Real.Gamma ε :=
    funext fun _ ↦ by rw [rieszPosKernel_apply, neg_mul, div_mul_eq_mul_div]
  rw [hEq, integral_div, Real.integral_rpow_mul_exp_neg_mul_Ioi hε hη,
    mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos hε).ne', one_div, Real.inv_rpow hη.le,
    ← Real.rpow_neg hη.le]

/-- For every `ε > 0`, `rieszPosKernel ε` is not integrable on the full half-line `(0, ∞)`. -/
theorem not_integrableOn_rieszPosKernel_Ioi {ε : ℝ} (hε : 0 < ε) :
    ¬ IntegrableOn (rieszPosKernel ε) (Ioi 0) := fun hint ↦ by
  have hG : Real.Gamma ε ≠ 0 := (Real.Gamma_pos_of_pos hε).ne'
  exact not_integrableOn_Ioi_rpow (ε - 1) <|
    IntegrableOn.congr_fun (hint.const_mul (Real.Gamma ε))
      (fun _ _ ↦ by rw [rieszPosKernel_apply, mul_div_cancel₀ _ hG]) measurableSet_Ioi

/-! ### Admissible test functions and Riesz distributional pairings -/

/-- A function `φ : ℝ → ℝ` is an admissible Riesz test function if it is right-continuous at `0`,
a.e. strongly measurable on `(0, ∞)`, bounded on `(0, 1]`, and integrable on `(1, ∞)`. -/
def IsRieszTestFun (φ : ℝ → ℝ) : Prop :=
  ContinuousWithinAt φ (Ici 0) 0 ∧ AEStronglyMeasurable φ (volume.restrict (Ioi 0)) ∧
    (∃ M : ℝ, ∀ t ∈ Ioc (0 : ℝ) 1, |φ t| ≤ M) ∧ IntegrableOn φ (Ioi 1)

/-- Definitional formula for `Distribution.IsRieszTestFun`. -/
theorem isRieszTestFun_def :
    IsRieszTestFun = fun φ : ℝ → ℝ ↦
      ContinuousWithinAt φ (Ici 0) 0 ∧ AEStronglyMeasurable φ (volume.restrict (Ioi 0)) ∧
        (∃ M : ℝ, ∀ t ∈ Ioc (0 : ℝ) 1, |φ t| ≤ M) ∧ IntegrableOn φ (Ioi 1) := rfl

/-- Characterization of `Distribution.IsRieszTestFun`. -/
@[simp, grind =]
theorem isRieszTestFun_iff (φ : ℝ → ℝ) :
    IsRieszTestFun φ ↔
      ContinuousWithinAt φ (Ici 0) 0 ∧ AEStronglyMeasurable φ (volume.restrict (Ioi 0)) ∧
        (∃ M : ℝ, ∀ t ∈ Ioc (0 : ℝ) 1, |φ t| ≤ M) ∧ IntegrableOn φ (Ioi 1) := Iff.rfl

/-- Congruence of `IsRieszTestFun` under equality on `[0, ∞)`. -/
theorem IsRieszTestFun.congr_of_eqOn {φ ψ : ℝ → ℝ} (hφ : IsRieszTestFun φ)
    (heq : EqOn φ ψ (Ici 0)) : IsRieszTestFun ψ :=
  let ⟨M, hM⟩ := hφ.2.2.1
  ⟨hφ.1.congr (fun _ hx ↦ (heq hx).symm) (heq self_mem_Ici).symm,
    hφ.2.1.congr ((ae_restrict_iff' measurableSet_Ioi).mpr <|
      Eventually.of_forall fun _ ht ↦ heq (Ioi_subset_Ici_self ht)),
    ⟨M, fun t ht ↦ by rw [← heq ht.1.le]; exact hM t ht⟩,
    IntegrableOn.congr_fun hφ.2.2.2 (fun _ ht ↦ heq (zero_le_one.trans ht.le)) measurableSet_Ioi⟩

/-- The zero function is an admissible Riesz test function. -/
theorem isRieszTestFun_zero : IsRieszTestFun (fun _ : ℝ ↦ (0 : ℝ)) :=
  ⟨continuousWithinAt_const, aestronglyMeasurable_const, ⟨0, fun _ _ ↦ by simp⟩,
    integrableOn_zero⟩

/-- Closure of `IsRieszTestFun` under negation. -/
theorem IsRieszTestFun.neg {φ : ℝ → ℝ} (hφ : IsRieszTestFun φ) :
    IsRieszTestFun (fun t ↦ -φ t) :=
  let ⟨M, hM⟩ := hφ.2.2.1
  ⟨hφ.1.neg, hφ.2.1.neg, ⟨M, fun t ht ↦ by simpa only [abs_neg] using hM t ht⟩, hφ.2.2.2.neg⟩

/-- Closure of `IsRieszTestFun` under addition. -/
theorem IsRieszTestFun.add {φ ψ : ℝ → ℝ} (hφ : IsRieszTestFun φ) (hψ : IsRieszTestFun ψ) :
    IsRieszTestFun (fun t ↦ φ t + ψ t) :=
  let ⟨M₁, hM₁⟩ := hφ.2.2.1; let ⟨M₂, hM₂⟩ := hψ.2.2.1
  ⟨hφ.1.add hψ.1, hφ.2.1.add hψ.2.1,
    ⟨M₁ + M₂, fun t ht ↦ (abs_add_le _ _).trans (add_le_add (hM₁ t ht) (hM₂ t ht))⟩,
    hφ.2.2.2.add hψ.2.2.2⟩

/-- Closure of `IsRieszTestFun` under subtraction. -/
theorem IsRieszTestFun.sub {φ ψ : ℝ → ℝ} (hφ : IsRieszTestFun φ) (hψ : IsRieszTestFun ψ) :
    IsRieszTestFun (fun t ↦ φ t - ψ t) := by simpa only [sub_eq_add_neg] using hφ.add hψ.neg

/-- Closure of `IsRieszTestFun` under left scalar multiplication. -/
theorem IsRieszTestFun.const_mul {φ : ℝ → ℝ} (hφ : IsRieszTestFun φ) (c : ℝ) :
    IsRieszTestFun (fun t ↦ c * φ t) :=
  let ⟨M, hM⟩ := hφ.2.2.1
  ⟨continuousWithinAt_const.mul hφ.1, hφ.2.1.const_mul c,
    ⟨|c| * max M 0, fun t ht ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((hM t ht).trans (le_max_left _ _))
        (abs_nonneg c)⟩,
    hφ.2.2.2.const_mul c⟩

/-- Closure of `IsRieszTestFun` under finite sums. -/
theorem isRieszTestFun_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, IsRieszTestFun (f i)) : IsRieszTestFun (fun t ↦ ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using isRieszTestFun_zero
  | @insert a s ha ih =>
    simpa only [Finset.sum_insert ha] using (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Closure of `IsRieszTestFun` under multiplication by a bounded right-continuous measurable
function on `(0, ∞)`. -/
theorem IsRieszTestFun.mul_of_bounded {φ ψ : ℝ → ℝ} (hφ : IsRieszTestFun φ)
    (hcont : ContinuousWithinAt ψ (Ici 0) 0)
    (hmeas : AEStronglyMeasurable ψ (volume.restrict (Ioi 0)))
    (hbdd : ∃ C : ℝ, ∀ t ∈ Ioi (0 : ℝ), |ψ t| ≤ C) :
    IsRieszTestFun (fun t ↦ ψ t * φ t) := by
  obtain ⟨M, hM⟩ := hφ.2.2.1; obtain ⟨C, hC⟩ := hbdd
  have hC' : ∀ t ∈ Ioi (0 : ℝ), |ψ t| ≤ max C 0 := fun t ht ↦ (hC t ht).trans (le_max_left _ _)
  refine ⟨hcont.mul hφ.1, hmeas.mul hφ.2.1, ⟨max C 0 * max M 0, fun t ht ↦ by
    rw [abs_mul]; exact mul_le_mul (hC' t ht.1) ((hM t ht).trans (le_max_left _ _))
      (abs_nonneg _) (le_max_right _ _)⟩, ?_⟩
  refine (hφ.2.2.2.norm.const_mul (max C 0)).mono'
    ((hmeas.mono_measure (Measure.restrict_mono (Ioi_subset_Ioi zero_le_one) le_rfl)).mul
      hφ.2.2.2.aestronglyMeasurable)
    ((ae_restrict_iff' measurableSet_Ioi).mpr <| Eventually.of_forall fun t (ht : 1 < t) ↦ by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hC' t (lt_trans zero_lt_one ht)) (abs_nonneg _))

/-- Closure of `IsRieszTestFun` under multiplication by a globally continuous bounded function. -/
theorem IsRieszTestFun.mul_of_continuous_bounded {φ ψ : ℝ → ℝ} (hφ : IsRieszTestFun φ)
    (hcont : Continuous ψ) (hbdd : ∃ C : ℝ, ∀ t : ℝ, |ψ t| ≤ C) :
    IsRieszTestFun (fun t ↦ ψ t * φ t) :=
  let ⟨C, hC⟩ := hbdd
  hφ.mul_of_bounded hcont.continuousWithinAt hcont.aestronglyMeasurable ⟨C, fun t _ ↦ hC t⟩

/-- Order-`m` admissible Riesz test function: `iteratedDeriv m φ` satisfies `IsRieszTestFun`. -/
def IsRieszDerivTestFun (m : ℕ) (φ : ℝ → ℝ) : Prop := IsRieszTestFun (iteratedDeriv m φ)

/-- Definitional formula for `Distribution.IsRieszDerivTestFun`. -/
theorem isRieszDerivTestFun_def :
    IsRieszDerivTestFun = fun m φ ↦ IsRieszTestFun (iteratedDeriv m φ) := rfl

/-- Characterization of `Distribution.IsRieszDerivTestFun`. -/
@[simp, grind =]
theorem isRieszDerivTestFun_iff (m : ℕ) (φ : ℝ → ℝ) :
    IsRieszDerivTestFun m φ ↔ IsRieszTestFun (iteratedDeriv m φ) := Iff.rfl

/-- Closure of `IsRieszDerivTestFun m` under left scalar multiplication. -/
theorem IsRieszDerivTestFun.const_mul {m : ℕ} {φ : ℝ → ℝ} (hφ : IsRieszDerivTestFun m φ) (c : ℝ) :
    IsRieszDerivTestFun m (fun t ↦ c * φ t) := by
  rw [isRieszDerivTestFun_iff, show iteratedDeriv m (fun t ↦ c * φ t) =
    fun t ↦ c * iteratedDeriv m φ t from funext fun _ ↦ iteratedDeriv_const_mul_field c φ]
  exact IsRieszTestFun.const_mul hφ c

/-- Closure of `IsRieszDerivTestFun m` under negation. -/
theorem IsRieszDerivTestFun.neg {m : ℕ} {φ : ℝ → ℝ} (hφ : IsRieszDerivTestFun m φ) :
    IsRieszDerivTestFun m (fun t ↦ -φ t) := by
  rw [isRieszDerivTestFun_iff, show iteratedDeriv m (fun t ↦ -φ t) =
    fun t ↦ -iteratedDeriv m φ t from funext fun t ↦ iteratedDeriv_fun_neg m φ t]
  exact IsRieszTestFun.neg hφ

/-- Closure of `IsRieszDerivTestFun m` under addition for `C^m` functions. -/
theorem IsRieszDerivTestFun.add {m : ℕ} {φ ψ : ℝ → ℝ} (hφ : IsRieszDerivTestFun m φ)
    (hψ : IsRieszDerivTestFun m ψ) (hφd : ContDiff ℝ m φ) (hψd : ContDiff ℝ m ψ) :
    IsRieszDerivTestFun m (fun t ↦ φ t + ψ t) := by
  rw [isRieszDerivTestFun_iff, show iteratedDeriv m (fun t ↦ φ t + ψ t) =
    fun t ↦ iteratedDeriv m φ t + iteratedDeriv m ψ t from
      funext fun _ ↦ iteratedDeriv_add hφd.contDiffAt hψd.contDiffAt]
  exact IsRieszTestFun.add hφ hψ

/-- Closure of `IsRieszDerivTestFun m` under subtraction for `C^m` functions. -/
theorem IsRieszDerivTestFun.sub {m : ℕ} {φ ψ : ℝ → ℝ} (hφ : IsRieszDerivTestFun m φ)
    (hψ : IsRieszDerivTestFun m ψ) (hφd : ContDiff ℝ m φ) (hψd : ContDiff ℝ m ψ) :
    IsRieszDerivTestFun m (fun t ↦ φ t - ψ t) := by
  simpa only [sub_eq_add_neg] using hφ.add hψ.neg hφd hψd.neg

/-- Pairing of `φ : ℝ → ℝ` against the one-sided Riesz kernel `rieszPosKernel ε` on `(0, ∞)`. -/
def rieszPair (ε : ℝ) (φ : ℝ → ℝ) : ℝ := ∫ t in Ioi (0 : ℝ), rieszPosKernel ε t * φ t

/-- Definitional formula for `Distribution.rieszPair`. -/
theorem rieszPair_def :
    rieszPair = fun ε φ ↦ ∫ t in Ioi (0 : ℝ), rieszPosKernel ε t * φ t := rfl

/-- Evaluation formula for `Distribution.rieszPair`. -/
@[simp, grind =]
theorem rieszPair_apply (ε : ℝ) (φ : ℝ → ℝ) :
    rieszPair ε φ = ∫ t in Ioi (0 : ℝ), rieszPosKernel ε t * φ t := rfl

/-- Order-`m` distributional derivative pairing modeling
`⟨(-1)^m (d^m / dt^m) δ_+, φ⟩ = φ^{(m)}(0)` via `rieszPosKernel ε`. -/
def rieszDerivPair (m : ℕ) (ε : ℝ) (φ : ℝ → ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), rieszPosKernel ε t * iteratedDeriv m φ t

/-- Definitional formula for `Distribution.rieszDerivPair`. -/
theorem rieszDerivPair_def :
    rieszDerivPair = fun m ε φ ↦ ∫ t in Ioi (0 : ℝ), rieszPosKernel ε t * iteratedDeriv m φ t :=
  rfl

/-- Evaluation formula for `Distribution.rieszDerivPair`. -/
@[simp, grind =]
theorem rieszDerivPair_apply (m : ℕ) (ε : ℝ) (φ : ℝ → ℝ) :
    rieszDerivPair m ε φ = ∫ t in Ioi (0 : ℝ), rieszPosKernel ε t * iteratedDeriv m φ t := rfl

/-- At order `0`, `rieszDerivPair 0 ε φ = rieszPair ε φ`. -/
theorem rieszDerivPair_zero (ε : ℝ) (φ : ℝ → ℝ) : rieszDerivPair 0 ε φ = rieszPair ε φ := by
  simp only [rieszDerivPair_apply, iteratedDeriv_zero, rieszPair_apply]

/-- Pairing with the zero function vanishes. -/
theorem rieszPair_zero (ε : ℝ) : rieszPair ε (fun _ ↦ (0 : ℝ)) = 0 := by
  simp only [rieszPair_apply, mul_zero, integral_zero]

/-- Negation linearity of `rieszPair`. -/
theorem rieszPair_neg (ε : ℝ) (φ : ℝ → ℝ) : rieszPair ε (fun t ↦ -φ t) = -rieszPair ε φ := by
  simp only [rieszPair_apply, mul_neg, integral_neg]

/-- Scalar homogeneity of `rieszPair`. -/
theorem rieszPair_const_mul (ε c : ℝ) (φ : ℝ → ℝ) :
    rieszPair ε (fun t ↦ c * φ t) = c * rieszPair ε φ := by
  rw [rieszPair_apply, show (fun t ↦ rieszPosKernel ε t * (c * φ t)) =
    fun t ↦ c * (rieszPosKernel ε t * φ t) from funext fun _ ↦ by ring,
    integral_const_mul, rieszPair_apply]

/-- Additivity of `rieszPair` under integrability hypotheses. -/
theorem rieszPair_add {ε : ℝ} {φ ψ : ℝ → ℝ}
    (hφ : IntegrableOn (fun t ↦ rieszPosKernel ε t * φ t) (Ioi 0))
    (hψ : IntegrableOn (fun t ↦ rieszPosKernel ε t * ψ t) (Ioi 0)) :
    rieszPair ε (fun t ↦ φ t + ψ t) = rieszPair ε φ + rieszPair ε ψ := by
  simp only [rieszPair_apply, mul_add]; exact integral_add hφ hψ

/-- Subtractivity of `rieszPair` under integrability hypotheses. -/
theorem rieszPair_sub {ε : ℝ} {φ ψ : ℝ → ℝ}
    (hφ : IntegrableOn (fun t ↦ rieszPosKernel ε t * φ t) (Ioi 0))
    (hψ : IntegrableOn (fun t ↦ rieszPosKernel ε t * ψ t) (Ioi 0)) :
    rieszPair ε (fun t ↦ φ t - ψ t) = rieszPair ε φ - rieszPair ε ψ := by
  simp only [rieszPair_apply, mul_sub]; exact integral_sub hφ hψ

/-- Evaluation of `rieszPair ε` on a decaying exponential `t ↦ exp (-η * t)`. -/
theorem rieszPair_exp {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    rieszPair ε (fun t ↦ Real.exp (-η * t)) = η ^ (-ε) :=
  integral_rieszPosKernel_mul_exp hε hη

/-! ### Integrability, approximate identity, and integration by parts -/

private theorem aestronglyMeasurable_rieszPosKernel (ε : ℝ) :
    AEStronglyMeasurable (rieszPosKernel ε) (volume.restrict (Ioi 0)) :=
  ((continuousOn_id.rpow_const fun _ hx ↦ Or.inl (ne_of_gt hx)).div_const _).aestronglyMeasurable
    measurableSet_Ioi

/-- For any `ε > 0` and `IsRieszTestFun φ`, `rieszPosKernel ε * φ` is integrable on `(0, 1]`. -/
theorem IsRieszTestFun.integrableOn_rieszPosKernel_mul_Ioc {φ : ℝ → ℝ} (hφ : IsRieszTestFun φ)
    {ε : ℝ} (hε : 0 < ε) : IntegrableOn (fun t ↦ rieszPosKernel ε t * φ t) (Ioc 0 1) := by
  obtain ⟨M, hM⟩ := hφ.2.2.1
  refine ((integrableOn_rieszPosKernel_Ioc hε zero_le_one).const_mul (max M 0)).mono'
    (((aestronglyMeasurable_rieszPosKernel ε).mul hφ.2.1).mono_measure
      (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl))
    ((ae_restrict_iff' measurableSet_Ioc).mpr <| Eventually.of_forall fun t ht ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (rieszPosKernel_nonneg hε ht.1.le),
        mul_comm (max M 0)]
      exact mul_le_mul_of_nonneg_left ((hM t ht).trans (le_max_left _ _))
        (rieszPosKernel_nonneg hε ht.1.le))

private theorem integrableOn_rieszPosKernel_mul_Ioi_one {φ : ℝ → ℝ} (hφ : IsRieszTestFun φ)
    {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) :
    IntegrableOn (fun t ↦ rieszPosKernel ε t * φ t) (Ioi 1) := by
  refine (hφ.2.2.2.norm.const_mul (Real.Gamma ε)⁻¹).mono'
    (((aestronglyMeasurable_rieszPosKernel ε).mul hφ.2.1).mono_measure
      (Measure.restrict_mono (Ioi_subset_Ioi zero_le_one) le_rfl))
    ((ae_restrict_iff' measurableSet_Ioi).mpr <| Eventually.of_forall fun t (ht : 1 < t) ↦ by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs,
        abs_of_nonneg (rieszPosKernel_nonneg hε.1 (zero_le_one.trans ht.le)), rieszPosKernel_apply,
        div_eq_mul_inv]
      have hle : t ^ (ε - 1) * (Real.Gamma ε)⁻¹ ≤ (Real.Gamma ε)⁻¹ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (Real.rpow_le_one_of_one_le_of_nonpos ht.le (sub_nonpos.mpr hε.2))
          (inv_nonneg.mpr (Real.Gamma_pos_of_pos hε.1).le)
      exact mul_le_mul_of_nonneg_right hle (abs_nonneg _))

/-- Main integrability theorem: for every `IsRieszTestFun φ` and `ε ∈ (0, 1]`,
`t ↦ rieszPosKernel ε t * φ t` is integrable on `(0, ∞)`. -/
theorem integrableOn_rieszPosKernel_mul {φ : ℝ → ℝ} (hφ : IsRieszTestFun φ) {ε : ℝ}
    (hε : ε ∈ Ioc (0 : ℝ) 1) : IntegrableOn (fun t ↦ rieszPosKernel ε t * φ t) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  exact (hφ.integrableOn_rieszPosKernel_mul_Ioc hε.1).union
    (integrableOn_rieszPosKernel_mul_Ioi_one hφ hε)

/-- Eventually as `ε → 0⁺`, `rieszPosKernel ε * φ` is integrable on `(0, ∞)`. -/
theorem IsRieszTestFun.eventually_integrableOn_rieszPosKernel_mul {φ : ℝ → ℝ}
    (hφ : IsRieszTestFun φ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), IntegrableOn (fun t ↦ rieszPosKernel ε t * φ t) (Ioi 0) :=
  Eventually.mono (Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1))
    (fun _ hε ↦ integrableOn_rieszPosKernel_mul hφ hε)

private theorem abs_rieszPair_sub_le {φ : ℝ → ℝ} (hφ : IsRieszTestFun φ)
    {ε η δ M : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hclose : ∀ t ∈ Ioc (0 : ℝ) η, |φ t - φ 0| ≤ δ) (hM : ∀ t ∈ Ioc (0 : ℝ) 1, |φ t| ≤ M) :
    |rieszPair ε φ - φ 0| ≤
      δ * (η ^ ε / Real.Gamma (ε + 1)) + |φ 0| * |η ^ ε / Real.Gamma (ε + 1) - 1| +
        M * ((1 - η ^ ε) / Real.Gamma (ε + 1)) +
        (Real.Gamma ε)⁻¹ * ∫ t in Ioi (1 : ℝ), |φ t| := by
  have hint_01 := hφ.integrableOn_rieszPosKernel_mul_Ioc hε.1
  have hint_1 := integrableOn_rieszPosKernel_mul_Ioi_one hφ hε
  have hint_0η := hint_01.mono_set (Ioc_subset_Ioc_right hη1)
  have hint_η1 := hint_01.mono_set (Ioc_subset_Ioc_left hη0.le)
  have hg_0η := integrableOn_rieszPosKernel_Ioc hε.1 hη0.le
  have hg_η1 := (integrableOn_rieszPosKernel_Ioc hε.1 zero_le_one).mono_set
    (Ioc_subset_Ioc_left hη0.le)
  have hsplit : rieszPair ε φ = (∫ t in Ioc 0 η, rieszPosKernel ε t * φ t) +
      (∫ t in Ioc η 1, rieszPosKernel ε t * φ t) + ∫ t in Ioi 1, rieszPosKernel ε t * φ t := by
    rw [rieszPair_apply, ← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1),
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hint_01 hint_1,
      ← Ioc_union_Ioc_eq_Ioc hη0.le hη1,
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hint_0η hint_η1]
  have hsub_eq : ∫ t in Ioc 0 η, rieszPosKernel ε t * (φ t - φ 0) =
      (∫ t in Ioc 0 η, rieszPosKernel ε t * φ t) - φ 0 * ∫ t in Ioc 0 η, rieszPosKernel ε t := by
    simp_rw [mul_sub]
    rw [integral_sub hint_0η (hg_0η.mul_const (φ 0)), integral_mul_const, mul_comm _ (φ 0)]
  have h1 : |∫ t in Ioc 0 η, rieszPosKernel ε t * (φ t - φ 0)| ≤
      δ * (η ^ ε / Real.Gamma (ε + 1)) := by
    refine abs_integral_le_integral_abs.trans ?_
    have hint_sub : IntegrableOn (fun t ↦ rieszPosKernel ε t * (φ t - φ 0)) (Ioc 0 η) :=
      IntegrableOn.congr_fun (hint_0η.sub (hg_0η.mul_const (φ 0)))
        (fun _ _ ↦ (mul_sub _ _ _).symm) measurableSet_Ioc
    rw [← setIntegral_Ioc_rieszPosKernel hε.1 hη0.le, ← integral_const_mul]
    exact setIntegral_mono_on hint_sub.abs (hg_0η.const_mul δ) measurableSet_Ioc fun t ht ↦ by
      rw [abs_mul, abs_of_nonneg (rieszPosKernel_nonneg hε.1 ht.1.le), mul_comm δ]
      exact mul_le_mul_of_nonneg_left (hclose t ht) (rieszPosKernel_nonneg hε.1 ht.1.le)
  have h2 : |φ 0 * ((∫ t in Ioc 0 η, rieszPosKernel ε t) - 1)| =
      |φ 0| * |η ^ ε / Real.Gamma (ε + 1) - 1| := by
    rw [abs_mul, setIntegral_Ioc_rieszPosKernel hε.1 hη0.le]
  have h3 : |∫ t in Ioc η 1, rieszPosKernel ε t * φ t| ≤
      M * ((1 - η ^ ε) / Real.Gamma (ε + 1)) := by
    refine abs_integral_le_integral_abs.trans ?_
    have hsub : (1 - η ^ ε) / Real.Gamma (ε + 1) = ∫ t in Ioc η 1, rieszPosKernel ε t := by
      rw [setIntegral_Ioc_rieszPosKernel_sub hε.1 hη0.le hη1, Real.one_rpow]
    rw [hsub, ← integral_const_mul]
    exact setIntegral_mono_on hint_η1.abs (hg_η1.const_mul M) measurableSet_Ioc fun t ht ↦ by
      have ht01 : t ∈ Ioc (0 : ℝ) 1 := ⟨lt_trans hη0 ht.1, ht.2⟩
      rw [abs_mul, abs_of_nonneg (rieszPosKernel_nonneg hε.1 ht01.1.le), mul_comm M]
      exact mul_le_mul_of_nonneg_left (hM t ht01) (rieszPosKernel_nonneg hε.1 ht01.1.le)
  have h4 : |∫ t in Ioi 1, rieszPosKernel ε t * φ t| ≤
      (Real.Gamma ε)⁻¹ * ∫ t in Ioi (1 : ℝ), |φ t| := by
    refine abs_integral_le_integral_abs.trans ?_
    rw [← integral_const_mul]
    exact setIntegral_mono_on hint_1.abs (hφ.2.2.2.abs.const_mul (Real.Gamma ε)⁻¹)
      measurableSet_Ioi fun t (ht : 1 < t) ↦ by
        rw [abs_mul, abs_of_nonneg (rieszPosKernel_nonneg hε.1 (zero_le_one.trans ht.le)),
          rieszPosKernel_apply, div_eq_mul_inv]
        have hle : t ^ (ε - 1) * (Real.Gamma ε)⁻¹ ≤ (Real.Gamma ε)⁻¹ := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right
            (Real.rpow_le_one_of_one_le_of_nonpos ht.le (sub_nonpos.mpr hε.2))
            (inv_nonneg.mpr (Real.Gamma_pos_of_pos hε.1).le)
        exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
  set a1 := ∫ t in Ioc 0 η, rieszPosKernel ε t * (φ t - φ 0)
  set a2 := φ 0 * ((∫ t in Ioc 0 η, rieszPosKernel ε t) - 1)
  set a3 := ∫ t in Ioc η 1, rieszPosKernel ε t * φ t
  set a4 := ∫ t in Ioi 1, rieszPosKernel ε t * φ t
  rw [show rieszPair ε φ - φ 0 = ((a1 + a2) + a3) + a4 by linarith]
  linarith [abs_add_le (a1 + a2 + a3) a4, abs_add_le (a1 + a2) a3, abs_add_le a1 a2]

/-- Order-`0` Gel'fand–Shilov approximate-identity theorem: for every `IsRieszTestFun φ`,
`∫ t in Ioi 0, (t ^ (ε - 1) / Γ(ε)) * φ t → φ 0` as `ε → 0⁺`. -/
theorem tendsto_rieszPair_nhdsGT_zero {φ : ℝ → ℝ} (hφ : IsRieszTestFun φ) :
    Tendsto (fun ε : ℝ ↦ rieszPair ε φ) (𝓝[>] 0) (𝓝 (φ 0)) := by
  rw [Metric.tendsto_nhds]; intro δ hδ
  obtain ⟨r, hr0, hr⟩ := Metric.continuousWithinAt_iff.mp hφ.1 (δ / 4) (by linarith)
  set η : ℝ := min (r / 2) 1
  have hη0 : 0 < η := lt_min (half_pos hr0) zero_lt_one
  have hη1 : η ≤ 1 := min_le_right _ _
  have hclose : ∀ t ∈ Ioc (0 : ℝ) η, |φ t - φ 0| ≤ δ / 4 := fun t ht ↦ by
    have hdist : dist t 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact lt_of_le_of_lt ht.2 (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr0))
    exact le_of_lt (by simpa only [Real.dist_eq] using hr ht.1.le hdist)
  obtain ⟨M, hM⟩ := hφ.2.2.1
  have hmass : Tendsto (fun ε : ℝ ↦ η ^ ε / Real.Gamma (ε + 1)) (𝓝[>] 0) (𝓝 1) :=
    (tendsto_setIntegral_Ioc_rieszPosKernel hη0).congr' <|
      Eventually.mono self_mem_nhdsWithin fun _ (hε : 0 < _) ↦
        setIntegral_Ioc_rieszPosKernel hε hη0.le
  have htail : Tendsto (fun ε : ℝ ↦ (1 - η ^ ε) / Real.Gamma (ε + 1)) (𝓝[>] 0) (𝓝 0) := by
    have hsub := (tendsto_setIntegral_Ioc_rieszPosKernel zero_lt_one).sub
      (tendsto_setIntegral_Ioc_rieszPosKernel hη0)
    rw [sub_self] at hsub
    exact hsub.congr' <| Eventually.mono self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ by
      dsimp only
      rw [setIntegral_Ioc_rieszPosKernel hε zero_le_one, setIntegral_Ioc_rieszPosKernel hε hη0.le,
        Real.one_rpow, sub_div]
  have hlim : Tendsto (fun ε : ℝ ↦
      (δ / 4) * (η ^ ε / Real.Gamma (ε + 1)) + |φ 0| * |η ^ ε / Real.Gamma (ε + 1) - 1| +
        M * ((1 - η ^ ε) / Real.Gamma (ε + 1)) +
        (Real.Gamma ε)⁻¹ * ∫ t in Ioi (1 : ℝ), |φ t|) (𝓝[>] 0) (𝓝 (δ / 4)) := by
    simpa only [mul_one, sub_self, abs_zero, mul_zero, zero_mul, add_zero] using
      (((hmass.const_mul (δ / 4)).add ((hmass.sub_const 1).abs.const_mul |φ 0|)).add
        (htail.const_mul M)).add
        (tendsto_inv_Gamma_nhdsGT_zero.mul_const (∫ t in Ioi (1 : ℝ), |φ t|))
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1),
    hlim.eventually (gt_mem_nhds (by linarith : δ / 4 < δ))] with ε hε hlt
  rw [Real.dist_eq]
  exact (abs_rieszPair_sub_le hφ hε hη0 hη1 hclose hM).trans_lt hlt

/-- Order-`m` distributional derivative limit: `rieszDerivPair m ε φ → iteratedDeriv m φ 0`. -/
theorem tendsto_rieszDerivPair_nhdsGT_zero {m : ℕ} {φ : ℝ → ℝ} (hφ : IsRieszDerivTestFun m φ) :
    Tendsto (fun ε : ℝ ↦ rieszDerivPair m ε φ) (𝓝[>] 0) (𝓝 (iteratedDeriv m φ 0)) :=
  tendsto_rieszPair_nhdsGT_zero hφ

/-- Pointwise derivative of `rieszPosKernel ε` at `t > 0` whenever `ε ≠ 1 - n` for all `n : ℕ`. -/
theorem hasDerivAt_rieszPosKernel {ε t : ℝ} (ht : 0 < t) (hε : ∀ n : ℕ, ε ≠ (1 : ℝ) - (n : ℝ)) :
    HasDerivAt (rieszPosKernel ε) (rieszPosKernel (ε - 1) t) t := by
  have h1 : ε - 1 ≠ 0 := fun hz ↦ hε 0 (by simp; linarith)
  have hG1 : Real.Gamma (ε - 1) ≠ 0 := by
    simpa only [Nat.cast_one] using
      Gamma_ne_zero_of_forall_ne_sub (m := 1) fun n ↦ by simpa only [Nat.cast_one] using hε n
  have hd : HasDerivAt (fun x : ℝ ↦ x ^ (ε - 1) / Real.Gamma ε)
      (((ε - 1) * t ^ (ε - 1 - 1)) / Real.Gamma ε) t :=
    (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).div_const (Real.Gamma ε)
  have hrec : Real.Gamma ε = (ε - 1) * Real.Gamma (ε - 1) := by
    conv_lhs => rw [show ε = (ε - 1) + 1 by ring]
    exact Real.Gamma_add_one h1
  have hcoeff : ((ε - 1) * t ^ (ε - 1 - 1)) / Real.Gamma ε = rieszPosKernel (ε - 1) t := by
    rw [rieszPosKernel_apply, hrec]; field_simp [h1, hG1]
  simpa only [rieszPosKernel_def, hcoeff] using hd

/-- Integration-by-parts shift identity: `rieszPair (ε + 1) (deriv φ) = -rieszPair ε φ`. -/
theorem rieszPair_add_one_deriv {ε : ℝ} (hε : 0 < ε) {φ : ℝ → ℝ}
    (hcont : ContinuousWithinAt φ (Ici 0) 0)
    (hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt φ (deriv φ t) t)
    (hlim : Tendsto (fun t : ℝ ↦ rieszPosKernel (ε + 1) t * φ t) atTop (𝓝 0))
    (hint₁ : IntegrableOn (fun t : ℝ ↦ rieszPosKernel ε t * φ t) (Ioi 0))
    (hint₂ : IntegrableOn (fun t : ℝ ↦ rieszPosKernel (ε + 1) t * deriv φ t) (Ioi 0)) :
    rieszPair (ε + 1) (deriv φ) = -rieszPair ε φ := by
  have hg_cont : ContinuousWithinAt (rieszPosKernel (ε + 1)) (Ici 0) 0 := by
    rw [show rieszPosKernel (ε + 1) = fun t : ℝ ↦ t ^ ε / Real.Gamma (ε + 1) from
      funext fun _ ↦ by simp [rieszPosKernel_apply]]
    exact ((continuous_id.rpow_const fun _ ↦ Or.inr hε.le).div_const _).continuousWithinAt
  have hprod_deriv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt (fun x ↦ rieszPosKernel (ε + 1) x * φ x)
        (rieszPosKernel ε t * φ t + rieszPosKernel (ε + 1) t * deriv φ t) t := fun t ht ↦ by
    have hg := hasDerivAt_rieszPosKernel (ε := ε + 1) ht fun n ↦ by
      linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [add_sub_cancel_right] at hg
    exact hg.mul (hderiv t ht)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto (hg_cont.mul hcont) hprod_deriv
    (hint₁.add hint₂) hlim
  have hg0 : rieszPosKernel (ε + 1) 0 = 0 := by
    rw [rieszPosKernel_apply, add_sub_cancel_right, Real.zero_rpow hε.ne', zero_div]
  rw [Pi.mul_apply, hg0, zero_mul, sub_zero, integral_add hint₁ hint₂] at hftc
  simp only [rieszPair_apply]; linarith

/-! ### Pointwise iterated derivatives of the Riesz kernel and Gamma ratios -/

/-- Exact pointwise `m`-th derivative of `rieszPosKernel ε` at `t > 0` when `ε ≠ m - n`. -/
theorem iteratedDeriv_rieszPosKernel {m : ℕ} {ε t : ℝ} (ht : 0 < t)
    (hε : ∀ n : ℕ, ε ≠ (m : ℝ) - (n : ℝ)) :
    iteratedDeriv m (rieszPosKernel ε) t =
      t ^ (ε - 1 - (m : ℝ)) / Real.Gamma (ε - (m : ℝ)) := by
  induction m generalizing ε with
  | zero => simp [rieszPosKernel_apply]
  | succ m ih =>
    have hε1 : ∀ n : ℕ, ε ≠ (1 : ℝ) - (n : ℝ) := fun n hn ↦ hε (m + n) (by push_cast; linarith)
    have hshift : ∀ n : ℕ, (ε - 1) ≠ (m : ℝ) - (n : ℝ) := fun n hn ↦ hε n (by push_cast; linarith)
    have heq : EqOn (deriv (rieszPosKernel ε)) (rieszPosKernel (ε - 1)) (Ioi 0) :=
      fun _ hx ↦ (hasDerivAt_rieszPosKernel hx hε1).deriv
    rw [iteratedDeriv_succ', heq.iteratedDeriv_of_isOpen isOpen_Ioi m ht, ih hshift,
      show ε - 1 - (m : ℝ) = ε - ((m + 1 : ℕ) : ℝ) by push_cast; ring,
      show ε - 1 - 1 - (m : ℝ) = ε - 1 - ((m + 1 : ℕ) : ℝ) by push_cast; ring]

/-- Specialization of `iteratedDeriv_rieszPosKernel` to `ε ∈ (0, 1)`. -/
theorem iteratedDeriv_rieszPosKernel_of_mem_Ioo {m : ℕ} {ε t : ℝ} (ht : 0 < t)
    (hε : ε ∈ Ioo (0 : ℝ) 1) :
    iteratedDeriv m (rieszPosKernel ε) t =
      t ^ (ε - 1 - (m : ℝ)) / Real.Gamma (ε - (m : ℝ)) :=
  iteratedDeriv_rieszPosKernel ht (forall_ne_sub_of_mem_Ioo m hε)

/-- Signed iterated derivative of `rieszPosKernel ε` via the falling-factorial product. -/
theorem neg_one_pow_mul_iteratedDeriv_rieszPosKernel {m : ℕ} {ε t : ℝ} (ht : 0 < t)
    (hε : ε ∈ Ioo (0 : ℝ) 1) :
    (-1 : ℝ) ^ m * iteratedDeriv m (rieszPosKernel ε) t =
      ((∏ j ∈ Finset.range m, ((j + 1 : ℝ) - ε)) / Real.Gamma ε) *
        t ^ (ε - 1 - (m : ℝ)) := by
  have hne := forall_ne_sub_of_mem_Ioo m hε
  have hsign : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
  rw [iteratedDeriv_rieszPosKernel ht hne,
    show (-1 : ℝ) ^ m * (t ^ (ε - 1 - (m : ℝ)) / Real.Gamma (ε - (m : ℝ))) =
      ((-1 : ℝ) ^ m / Real.Gamma (ε - (m : ℝ))) * t ^ (ε - 1 - (m : ℝ)) by ring]
  congr 1
  rw [div_eq_div_iff (Gamma_ne_zero_of_forall_ne_sub hne) (Real.Gamma_pos_of_pos hε.1).ne',
    Gamma_eq_neg_one_pow_mul_prod_mul_Gamma_sub m hne]
  rw [show (-1 : ℝ) ^ m * ((-1 : ℝ) ^ m * (∏ j ∈ Finset.range m, ((j + 1 : ℝ) - ε)) *
    Real.Gamma (ε - (m : ℝ))) = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) *
      ((∏ j ∈ Finset.range m, ((j + 1 : ℝ) - ε)) * Real.Gamma (ε - (m : ℝ))) by ring,
    hsign, one_mul]

/-- Asymptotic ratio between the leading power-law coefficient and
`(-1)^m * iteratedDeriv m (rieszPosKernel ε) t` tends to `1` as `ε → 0⁺` (`m ≥ 1`, `t > 0`). -/
theorem tendsto_sub_mul_factorial_div_iteratedDeriv_rieszPosKernel {m : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (ht : 0 < t) :
    Tendsto (fun ε : ℝ ↦
        ((((m : ℝ) - ε) * ((m - 1).factorial : ℝ) / Real.Gamma ε) *
            t ^ (ε - 1 - (m : ℝ))) /
          ((-1 : ℝ) ^ m * iteratedDeriv m (rieszPosKernel ε) t))
      (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := ⟨m - 1, by omega⟩
  have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hdiv : Tendsto (fun ε : ℝ ↦
      (k.factorial : ℝ) * (∏ j ∈ Finset.range k, ((j + 1 : ℝ) - ε))⁻¹) (𝓝[>] 0) (𝓝 1) := by
    simpa only [mul_inv_cancel₀ hk_ne] using
      ((tendsto_prod_range_sub k).inv₀ hk_ne).const_mul (k.factorial : ℝ)
  refine hdiv.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε hε
  rw [neg_one_pow_mul_iteratedDeriv_rieszPosKernel ht hε, Finset.prod_range_succ,
    Nat.add_sub_cancel]
  have hG : Real.Gamma ε ≠ 0 := (Real.Gamma_pos_of_pos hε.1).ne'
  have htpow : t ^ (ε - 1 - ((k + 1 : ℕ) : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
  have hlast : ((k : ℝ) + 1 - ε) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k, hε.2]
  have hprod_ne : (∏ j ∈ Finset.range k, ((j + 1 : ℝ) - ε)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) j, hε.2]
  push_cast; field_simp [hG, htpow, hlast, hprod_ne]

/-! ### Damped-power and polynomial-exponential evaluations -/

/-- Every exponentially damped monomial `t ↦ t ^ k * exp (-η * t)` (`η > 0`) is admissible. -/
theorem isRieszTestFun_pow_mul_exp (k : ℕ) {η : ℝ} (hη : 0 < η) :
    IsRieszTestFun (fun t : ℝ ↦ t ^ k * Real.exp (-η * t)) := by
  have hcont : Continuous (fun t : ℝ ↦ t ^ k * Real.exp (-η * t)) :=
    (continuous_pow k).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  refine ⟨hcont.continuousWithinAt, hcont.aestronglyMeasurable, ?_, ?_⟩
  · obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hcont.continuousOn
    exact ⟨M, fun t ht ↦ by simpa only [Real.norm_eq_abs] using hM t (Ioc_subset_Icc_self ht)⟩
  · exact IntegrableOn.congr_fun
      ((integrableOn_rpow_mul_exp (s := (k : ℝ) + 1) (by positivity) hη).mono_set
        (Ioi_subset_Ioi zero_le_one))
      (fun _ _ ↦ by rw [add_sub_cancel_right, Real.rpow_natCast]) measurableSet_Ioi

private theorem contDiffAt_pow (m k : ℕ) (t : ℝ) : ContDiffAt ℝ m (fun x : ℝ ↦ x ^ k) t :=
  (contDiff_id.pow k).contDiffAt

private theorem contDiffAt_exp_neg_mul (m : ℕ) (η t : ℝ) :
    ContDiffAt ℝ m (fun x : ℝ ↦ Real.exp (-η * x)) t :=
  (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffAt

/-- Every exponentially damped monomial `t ↦ t ^ k * exp (-η * t)` (`η > 0`) is order-`m`
admissible for every `m : ℕ`. -/
theorem isRieszDerivTestFun_pow_mul_exp (m k : ℕ) {η : ℝ} (hη : 0 < η) :
    IsRieszDerivTestFun m (fun t : ℝ ↦ t ^ k * Real.exp (-η * t)) := by
  rw [isRieszDerivTestFun_iff]
  have heq : iteratedDeriv m (fun x : ℝ ↦ x ^ k * Real.exp (-η * x)) =
      fun t ↦ ∑ j ∈ Finset.range (m + 1),
        ((m.choose j : ℝ) * (k.descFactorial j : ℝ) * (-η) ^ (m - j)) *
          (t ^ (k - j) * Real.exp (-η * t)) := funext fun t ↦ by
    rw [iteratedDeriv_fun_mul (contDiffAt_pow m k t) (contDiffAt_exp_neg_mul m η t)]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [iteratedDeriv_pow, iteratedDeriv_exp_neg_mul]; ring
  rw [heq]
  exact isRieszTestFun_finset_sum _ _ fun j _ ↦
    (isRieszTestFun_pow_mul_exp (k - j) hη).const_mul _

private theorem iteratedDeriv_pow_mul_exp_zero_of_le {m k : ℕ} (hk : k ≤ m) (η : ℝ) :
    iteratedDeriv m (fun t : ℝ ↦ t ^ k * Real.exp (-η * t)) 0 =
      (m.choose k : ℝ) * (k.factorial : ℝ) * (-η) ^ (m - k) := by
  rw [iteratedDeriv_fun_mul (contDiffAt_pow m k 0) (contDiffAt_exp_neg_mul m η 0),
    Finset.sum_eq_single k]
  · rw [iteratedDeriv_fun_pow_zero, iteratedDeriv_exp_neg_mul]
    simp only [↓reduceIte, mul_zero, Real.exp_zero, mul_one]
  · intro j _ hjk
    rw [iteratedDeriv_fun_pow_zero]
    simp only [hjk, ↓reduceIte, Nat.cast_zero, mul_zero, zero_mul]
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hnot

private theorem iteratedDeriv_pow_mul_exp_zero_of_lt {m k : ℕ} (hk : m < k) (η : ℝ) :
    iteratedDeriv m (fun t : ℝ ↦ t ^ k * Real.exp (-η * t)) 0 = 0 := by
  rw [iteratedDeriv_fun_mul (contDiffAt_pow m k 0) (contDiffAt_exp_neg_mul m η 0)]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hjk : j ≠ k := by have := Finset.mem_range.mp hj; omega
  rw [iteratedDeriv_fun_pow_zero]
  simp only [hjk, ↓reduceIte, Nat.cast_zero, mul_zero, zero_mul]

/-- Diagonal evaluation: `iteratedDeriv m (fun t ↦ t ^ m * Real.exp (-η * t)) 0 = m!`. -/
theorem iteratedDeriv_pow_mul_exp_zero (m : ℕ) (η : ℝ) :
    iteratedDeriv m (fun t : ℝ ↦ t ^ m * Real.exp (-η * t)) 0 = (m.factorial : ℝ) := by
  rw [iteratedDeriv_pow_mul_exp_zero_of_le le_rfl η]
  simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one]

/-- Diagonal evaluation in Gamma form: `iteratedDeriv m (t ↦ t ^ m * exp (-η * t)) 0 = Γ(m + 1)`. -/
theorem iteratedDeriv_pow_mul_exp_zero_eq_Gamma (m : ℕ) (η : ℝ) :
    iteratedDeriv m (fun t : ℝ ↦ t ^ m * Real.exp (-η * t)) 0 = Real.Gamma ((m : ℝ) + 1) := by
  rw [iteratedDeriv_pow_mul_exp_zero, Real.Gamma_nat_eq_factorial]

/-- Distributional pairing limit for damped powers:
`rieszDerivPair m ε (t ↦ t ^ m * exp (-η * t)) → Γ(m + 1)` as `ε → 0⁺`. -/
theorem tendsto_rieszDerivPair_pow_mul_exp (m : ℕ) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun ε : ℝ ↦ rieszDerivPair m ε (fun t : ℝ ↦ t ^ m * Real.exp (-η * t)))
      (𝓝[>] 0) (𝓝 (Real.Gamma ((m : ℝ) + 1))) := by
  rw [← iteratedDeriv_pow_mul_exp_zero_eq_Gamma m η]
  exact tendsto_rieszDerivPair_nhdsGT_zero (isRieszDerivTestFun_pow_mul_exp m m hη)

/-- Direct Gamma-integral evaluation of the differentiated Riesz kernel paired with
`t ^ m * exp (-η * t)` for `ε ∈ (0, 1)` and `η > 0`. -/
theorem integral_iteratedDeriv_rieszPosKernel_mul_pow_exp (m : ℕ) {η ε : ℝ} (hη : 0 < η)
    (hε : ε ∈ Ioo (0 : ℝ) 1) :
    ∫ t in Ioi (0 : ℝ),
        (-1 : ℝ) ^ m * (t ^ (ε - 1 - (m : ℝ)) / Real.Gamma (ε - (m : ℝ))) *
          (t ^ m * Real.exp (-η * t)) =
      (-1 : ℝ) ^ m * (Real.Gamma ε / Real.Gamma (ε - (m : ℝ))) * η ^ (-ε) := by
  have heq : EqOn
      (fun t : ℝ ↦ (-1 : ℝ) ^ m * (t ^ (ε - 1 - (m : ℝ)) / Real.Gamma (ε - (m : ℝ))) *
        (t ^ m * Real.exp (-η * t)))
      (fun t : ℝ ↦ ((-1 : ℝ) ^ m / Real.Gamma (ε - (m : ℝ))) *
        (t ^ (ε - 1) * Real.exp (-(η * t)))) (Ioi 0) := fun t (ht : 0 < t) ↦ by
    dsimp only
    have hpow : t ^ (ε - 1 - (m : ℝ)) * t ^ m = t ^ (ε - 1) := by
      rw [← Real.rpow_natCast t m, ← Real.rpow_add ht, sub_add_cancel]
    calc (-1 : ℝ) ^ m * (t ^ (ε - 1 - (m : ℝ)) / Real.Gamma (ε - (m : ℝ))) *
          (t ^ m * Real.exp (-η * t))
        = ((-1 : ℝ) ^ m / Real.Gamma (ε - (m : ℝ))) *
            ((t ^ (ε - 1 - (m : ℝ)) * t ^ m) * Real.exp (-η * t)) := by ring
      _ = ((-1 : ℝ) ^ m / Real.Gamma (ε - (m : ℝ))) *
            (t ^ (ε - 1) * Real.exp (-(η * t))) := by rw [hpow, neg_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
    Real.integral_rpow_mul_exp_neg_mul_Ioi hε.1 hη, one_div, Real.inv_rpow hη.le,
    ← Real.rpow_neg hη.le]; ring

/-- Limit as `ε → 0⁺` of the direct Gamma-integral evaluation of the differentiated Riesz kernel
paired against `t ^ m * exp (-η * t)`, recovering `m! = Γ(m + 1)`. -/
theorem tendsto_integral_iteratedDeriv_rieszPosKernel_mul_pow_exp (m : ℕ) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun ε : ℝ ↦ ∫ t in Ioi (0 : ℝ),
        (-1 : ℝ) ^ m * iteratedDeriv m (rieszPosKernel ε) t * (t ^ m * Real.exp (-η * t)))
      (𝓝[>] 0) (𝓝 (Real.Gamma ((m : ℝ) + 1))) := by
  have hcont : Continuous (fun ε : ℝ ↦ η ^ (-ε)) :=
    continuous_const.rpow continuous_neg fun _ ↦ Or.inl hη.ne'
  have hpow : Tendsto (fun ε : ℝ ↦ η ^ (-ε)) (𝓝[>] 0) (𝓝 1) := by
    simpa only [neg_zero, Real.rpow_zero] using (hcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hprod : Tendsto (fun ε : ℝ ↦ (∏ j ∈ Finset.range m, ((j + 1 : ℝ) - ε)) * η ^ (-ε))
      (𝓝[>] 0) (𝓝 (Real.Gamma ((m : ℝ) + 1))) := by
    simpa only [mul_one, ← Real.Gamma_nat_eq_factorial] using (tendsto_prod_range_sub m).mul hpow
  refine hprod.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε hε
  have heq : EqOn
      (fun t : ℝ ↦ (-1 : ℝ) ^ m * iteratedDeriv m (rieszPosKernel ε) t *
        (t ^ m * Real.exp (-η * t)))
      (fun t : ℝ ↦ (-1 : ℝ) ^ m * (t ^ (ε - 1 - (m : ℝ)) / Real.Gamma (ε - (m : ℝ))) *
        (t ^ m * Real.exp (-η * t))) (Ioi 0) := fun t ht ↦ by
    dsimp only; rw [iteratedDeriv_rieszPosKernel_of_mem_Ioo ht hε]
  rw [setIntegral_congr_fun measurableSet_Ioi heq,
    integral_iteratedDeriv_rieszPosKernel_mul_pow_exp m hη hε]
  have hne := forall_ne_sub_of_mem_Ioo m hε
  have hsign : ((-1 : ℝ) ^ m) ^ 2 = 1 := by rw [pow_two, ← mul_pow]; norm_num
  rw [Gamma_eq_neg_one_pow_mul_prod_mul_Gamma_sub m hne]
  field_simp [Gamma_ne_zero_of_forall_ne_sub hne]
  rw [hsign, mul_one]

/-- Order-`2` pairing limit for `t ↦ t * (t - 1) * exp (-η * t)` (`η > 0`): converges to
`2 + 2 * η` as `ε → 0⁺`. -/
theorem tendsto_rieszDerivPair_factorial_two_mul_exp {η : ℝ} (hη : 0 < η) :
    Tendsto (fun ε : ℝ ↦ rieszDerivPair 2 ε (fun t : ℝ ↦ t * (t - 1) * Real.exp (-η * t)))
      (𝓝[>] 0) (𝓝 (2 + 2 * η)) := by
  set g2 : ℝ → ℝ := fun t ↦ t ^ 2 * Real.exp (-η * t)
  set g1 : ℝ → ℝ := fun t ↦ t ^ 1 * Real.exp (-η * t)
  have heq : (fun t : ℝ ↦ t * (t - 1) * Real.exp (-η * t)) = g2 - g1 :=
    funext fun _ ↦ by dsimp only [g2, g1, Pi.sub_apply]; ring
  have hcd2 := contDiff_pow_mul_exp 2 2 η; have hcd1 := contDiff_pow_mul_exp 1 2 η
  have htest : IsRieszDerivTestFun 2 (fun t : ℝ ↦ t * (t - 1) * Real.exp (-η * t)) := by
    rw [heq]; exact (isRieszDerivTestFun_pow_mul_exp 2 2 hη).sub
      (isRieszDerivTestFun_pow_mul_exp 2 1 hη) hcd2 hcd1
  have hval : iteratedDeriv 2 (fun t : ℝ ↦ t * (t - 1) * Real.exp (-η * t)) 0 = 2 + 2 * η := by
    rw [heq, iteratedDeriv_sub hcd2.contDiffAt hcd1.contDiffAt,
      iteratedDeriv_pow_mul_exp_zero 2 η,
      iteratedDeriv_pow_mul_exp_zero_of_le (by omega : 1 ≤ 2) η]
    norm_num
  rw [← hval]; exact tendsto_rieszDerivPair_nhdsGT_zero htest

/-- Iterated damping-removal limit for `t ↦ t * (t - 1) * exp (-η * t)`:
`lim_{η → 0⁺} lim_{ε → 0⁺} rieszDerivPair 2 ε (t ↦ t * (t - 1) * exp (-η * t)) = 2`. -/
theorem tendsto_limUnder_rieszDerivPair_factorial_two_mul_exp :
    Tendsto (fun η : ℝ ↦ limUnder (𝓝[>] (0 : ℝ))
        (fun ε : ℝ ↦ rieszDerivPair 2 ε (fun t : ℝ ↦ t * (t - 1) * Real.exp (-η * t))))
      (𝓝[>] 0) (𝓝 2) := by
  have hc : Continuous (fun η : ℝ ↦ (2 : ℝ) + 2 * η) :=
    continuous_const.add (continuous_const.mul continuous_id)
  have hlin : Tendsto (fun η : ℝ ↦ (2 : ℝ) + 2 * η) (𝓝[>] (0 : ℝ)) (𝓝 2) := by
    simpa only [mul_zero, add_zero] using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  exact hlin.congr' <| Eventually.mono self_mem_nhdsWithin fun η (hη : 0 < η) ↦
    (tendsto_rieszDerivPair_factorial_two_mul_exp hη).limUnder_eq.symm

/-- Direct `η`-independent order-`2` pairing limit using the flat-origin cutoff
`χ_η(t) = (1 + η * t) * exp (-η * t)` (`χ_η(0) = 1`, `χ_η'(0) = 0`), converging to `2`. -/
theorem tendsto_rieszDerivPair_factorial_two_flat_exp {η : ℝ} (hη : 0 < η) :
    Tendsto (fun ε : ℝ ↦
        rieszDerivPair 2 ε (fun t : ℝ ↦ t * (t - 1) * (1 + η * t) * Real.exp (-η * t)))
      (𝓝[>] 0) (𝓝 2) := by
  set f3 : ℝ → ℝ := fun t ↦ η * (t ^ 3 * Real.exp (-η * t))
  set f2 : ℝ → ℝ := fun t ↦ (1 - η) * (t ^ 2 * Real.exp (-η * t))
  set f1 : ℝ → ℝ := fun t ↦ t ^ 1 * Real.exp (-η * t)
  have heq : (fun t : ℝ ↦ t * (t - 1) * (1 + η * t) * Real.exp (-η * t)) = (f3 + f2) - f1 :=
    funext fun _ ↦ by dsimp only [f3, f2, f1, Pi.add_apply, Pi.sub_apply]; ring
  have hcd3 : ContDiff ℝ (2 : ℕ) f3 := contDiff_const.mul (contDiff_pow_mul_exp 3 2 η)
  have hcd2 : ContDiff ℝ (2 : ℕ) f2 := contDiff_const.mul (contDiff_pow_mul_exp 2 2 η)
  have hcd1 : ContDiff ℝ (2 : ℕ) f1 := contDiff_pow_mul_exp 1 2 η
  have hcd32 : ContDiff ℝ (2 : ℕ) (f3 + f2) := hcd3.add hcd2
  have htest : IsRieszDerivTestFun 2
      (fun t : ℝ ↦ t * (t - 1) * (1 + η * t) * Real.exp (-η * t)) := by
    rw [heq]
    exact (((isRieszDerivTestFun_pow_mul_exp 2 3 hη).const_mul η).add
      ((isRieszDerivTestFun_pow_mul_exp 2 2 hη).const_mul (1 - η)) hcd3 hcd2).sub
      (isRieszDerivTestFun_pow_mul_exp 2 1 hη) hcd32 hcd1
  have hval : iteratedDeriv 2
      (fun t : ℝ ↦ t * (t - 1) * (1 + η * t) * Real.exp (-η * t)) 0 = 2 := by
    rw [heq, iteratedDeriv_sub hcd32.contDiffAt hcd1.contDiffAt,
      iteratedDeriv_add hcd3.contDiffAt hcd2.contDiffAt]; dsimp only [f3, f2, f1]
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
      iteratedDeriv_pow_mul_exp_zero_of_lt (by omega : 2 < 3) η,
      iteratedDeriv_pow_mul_exp_zero 2 η,
      iteratedDeriv_pow_mul_exp_zero_of_le (by omega : 1 ≤ 2) η]
    norm_num; ring
  rw [← hval]; exact tendsto_rieszDerivPair_nhdsGT_zero htest

/-! ### Canonical bridges from compactly supported functions and Schwartz space -/

/-- Every continuous compactly supported function `φ : ℝ → ℝ` is admissible. -/
theorem isRieszTestFun_of_continuous_hasCompactSupport {φ : ℝ → ℝ} (hcont : Continuous φ)
    (hsupp : HasCompactSupport φ) : IsRieszTestFun φ := by
  refine ⟨hcont.continuousWithinAt, hcont.aestronglyMeasurable, ?_,
    (hcont.integrable_of_hasCompactSupport hsupp).integrableOn⟩
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hcont.continuousOn
  exact ⟨M, fun t ht ↦ by simpa only [Real.norm_eq_abs] using hM t (Ioc_subset_Icc_self ht)⟩

/-- Every `C^m` compactly supported function `φ : ℝ → ℝ` is order-`m` admissible. -/
theorem isRieszDerivTestFun_of_contDiff_hasCompactSupport {m : ℕ} {φ : ℝ → ℝ}
    (hdiff : ContDiff ℝ m φ) (hsupp : HasCompactSupport φ) : IsRieszDerivTestFun m φ := by
  have hsupp_iter : ∀ k : ℕ, HasCompactSupport (iteratedDeriv k φ) := fun k ↦ by
    induction k with
    | zero => simpa only [iteratedDeriv_zero] using hsupp
    | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv
  exact isRieszTestFun_of_continuous_hasCompactSupport
    (hdiff.continuous_iteratedDeriv m le_rfl) (hsupp_iter m)

/-- Every smooth (`C^∞`) compactly supported function is order-`m` admissible for every `m`. -/
theorem isRieszDerivTestFun_of_contDiff_infty_hasCompactSupport (m : ℕ) {φ : ℝ → ℝ}
    (hdiff : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ) : IsRieszDerivTestFun m φ :=
  isRieszDerivTestFun_of_contDiff_hasCompactSupport (hdiff.of_le (by simp)) hsupp

/-- Every Schwartz function `f : 𝓢(ℝ, ℝ)` is an admissible Riesz test function. -/
theorem isRieszTestFun_schwartzMap (f : 𝓢(ℝ, ℝ)) : IsRieszTestFun f := by
  refine ⟨f.continuous.continuousWithinAt, f.continuous.aestronglyMeasurable, ?_,
    f.integrable.integrableOn⟩
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    f.continuous.continuousOn
  exact ⟨M, fun t ht ↦ by simpa only [Real.norm_eq_abs] using hM t (Ioc_subset_Icc_self ht)⟩

/-- Every Schwartz function `f : 𝓢(ℝ, ℝ)` is order-`m` admissible for every `m : ℕ`. -/
theorem isRieszDerivTestFun_schwartzMap (m : ℕ) (f : 𝓢(ℝ, ℝ)) : IsRieszDerivTestFun m f := by
  induction m generalizing f with
  | zero => rw [isRieszDerivTestFun_iff, iteratedDeriv_zero]; exact isRieszTestFun_schwartzMap f
  | succ m ih =>
    rw [isRieszDerivTestFun_iff, iteratedDeriv_succ',
      show deriv (f : ℝ → ℝ) = (SchwartzMap.derivCLM ℝ ℝ f : ℝ → ℝ) from
        funext fun t ↦ (SchwartzMap.derivCLM_apply (𝕜 := ℝ) (F := ℝ) f t).symm]
    exact ih (SchwartzMap.derivCLM ℝ ℝ f)

/-- Order-`0` approximate-identity limit on Schwartz space `𝓢(ℝ, ℝ)`. -/
theorem tendsto_rieszPair_schwartzMap (f : 𝓢(ℝ, ℝ)) :
    Tendsto (fun ε : ℝ ↦ rieszPair ε f) (𝓝[>] 0) (𝓝 (f 0)) :=
  tendsto_rieszPair_nhdsGT_zero (isRieszTestFun_schwartzMap f)

/-- Order-`m` distributional derivative limit on Schwartz space `𝓢(ℝ, ℝ)`. -/
theorem tendsto_rieszDerivPair_schwartzMap (m : ℕ) (f : 𝓢(ℝ, ℝ)) :
    Tendsto (fun ε : ℝ ↦ rieszDerivPair m ε f) (𝓝[>] 0) (𝓝 (iteratedDeriv m f 0)) :=
  tendsto_rieszDerivPair_nhdsGT_zero (isRieszDerivTestFun_schwartzMap m f)

/-! ### Non-vacuity and sharpness witnesses -/

/-- Positive witness: `t ↦ Real.exp (-t)` is an admissible Riesz test function. -/
theorem isRieszTestFun_exp_neg : IsRieszTestFun (fun t : ℝ ↦ Real.exp (-t)) := by
  simpa only [pow_zero, one_mul, neg_one_mul] using
    isRieszTestFun_pow_mul_exp 0 (zero_lt_one : (0 : ℝ) < 1)

/-- Exact pairing of `rieszPosKernel ε` with `t ↦ Real.exp (-t)` equals `1`. -/
theorem rieszPair_exp_neg {ε : ℝ} (hε : 0 < ε) :
    rieszPair ε (fun t : ℝ ↦ Real.exp (-t)) = 1 := by
  simpa only [neg_one_mul, Real.one_rpow] using rieszPair_exp hε zero_lt_one

/-- Non-vacuity of `IsRieszTestFun`. -/
theorem exists_isRieszTestFun : ∃ φ : ℝ → ℝ, IsRieszTestFun φ :=
  ⟨fun t ↦ Real.exp (-t), isRieszTestFun_exp_neg⟩

/-- Sharpness witness: the constant function `1` fails `IsRieszTestFun`. -/
theorem not_isRieszTestFun_const_one : ¬ IsRieszTestFun (fun _ : ℝ ↦ (1 : ℝ)) :=
  fun h ↦ not_integrableOn_const_one_Ioi 1 h.2.2.2

/-- Non-triviality (negative witness) of `IsRieszTestFun`. -/
theorem exists_not_isRieszTestFun : ∃ φ : ℝ → ℝ, ¬ IsRieszTestFun φ :=
  ⟨fun _ ↦ (1 : ℝ), not_isRieszTestFun_const_one⟩

/-- Sharpness witness for every order `m : ℕ`: `t ↦ t ^ m` fails `IsRieszDerivTestFun m`. -/
theorem not_isRieszDerivTestFun_pow (m : ℕ) : ¬ IsRieszDerivTestFun m (fun t : ℝ ↦ t ^ m) := by
  intro h
  have hint : IntegrableOn (fun _ : ℝ ↦ (m.factorial : ℝ)) (Ioi 1) := by
    have hconst : iteratedDeriv m (fun t : ℝ ↦ t ^ m) = fun _ : ℝ ↦ (m.factorial : ℝ) :=
      funext fun _ ↦ by simp [iteratedDeriv_pow, Nat.descFactorial_self]
    rw [← hconst]; exact h.2.2.2
  have hne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  exact not_integrableOn_const_one_Ioi 1 <|
    IntegrableOn.congr_fun (hint.const_mul (m.factorial : ℝ)⁻¹)
      (fun _ _ ↦ inv_mul_cancel₀ hne) measurableSet_Ioi

end Distribution

end
