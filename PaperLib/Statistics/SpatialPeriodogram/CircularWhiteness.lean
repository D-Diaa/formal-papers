module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Two-Dimensional Circular Auto-Correlation and Asymptotic Whiteness

Deterministic algebra, exact finite-sample second-moment identities, fourth-moment `O(1/(nr*nc)²)`
bounds via greedy 3-coloring, convergence in probability (`TendstoInMeasure`), and almost-sure
Borel–Cantelli consistency for 2D circular auto-correlations on periodic grids `Fin nr × Fin nc`.

## Main declarations

* `sampleCircAutocorr2D`, `normCircAutocorr2D`, `sampleCircAutocorr2D_neg_lag`,
  `abs_sampleCircAutocorr2D_le`, `normCircAutocorr2D_smul`, `abs_normCircAutocorr2D_le_one`
* `IsWhiteNoiseField2D`, `isWhiteNoiseField2D_of_hasLaw_gaussianReal`,
  `integral_sampleCircAutocorr2D`, `integral_sq_sub_sampleCircAutocorr2D_zero_le`,
  `integral_sq_sampleCircAutocorr2D_of_ne_zero`, `integral_sq_sub_sampleCircAutocorr2D_le`,
  `integral_pow_four_sub_sampleCircAutocorr2D_zero_le`,
  `integral_pow_four_sampleCircAutocorr2D_of_ne_zero_le`
* `tendstoInMeasure_sampleCircAutocorr2D`, `tendstoInMeasure_normCircAutocorr2D`,
  `summable_inv_sq_grid_of_injective`, `ae_tendsto_{sample,norm}CircAutocorr2D_of_summable_inv`,
  `ae_tendsto_{sample,norm}CircAutocorr2D_of_injective`, `*_gaussian*`, and witnesses
  `unitImpulse2D_normCircAutocorr2D`, `constOne2D_normCircAutocorr2D`,
  `isWhiteNoiseField2D_pi_gaussianReal`, `not_isWhiteNoiseField2D_const_one`
-/

public section
noncomputable section
open Filter MeasureTheory
open scoped ENNReal NNReal ProbabilityTheory Topology
namespace ProbabilityTheory

/-! ### 1. Deterministic 2D circular sample and normalized auto-correlation -/
section Deterministic
variable {nr nc : ℕ}
/-- Two-dimensional circular sample auto-correlation on `Fin nr × Fin nc` under modular addition. -/
def sampleCircAutocorr2D (e : Fin nr × Fin nc → ℝ) (l : Fin nr × Fin nc) : ℝ :=
  ((nr * nc : ℕ) : ℝ)⁻¹ * ∑ p : Fin nr × Fin nc, e p * e (p.1 + l.1, p.2 + l.2)

theorem sampleCircAutocorr2D_def (nr nc : ℕ) : sampleCircAutocorr2D (nr := nr) (nc := nc) =
    fun e l ↦ ((nr * nc : ℕ) : ℝ)⁻¹ * ∑ p, e p * e (p.1 + l.1, p.2 + l.2) := by rfl

@[simp, grind =] theorem sampleCircAutocorr2D_apply (e : Fin nr × Fin nc → ℝ)
    (l : Fin nr × Fin nc) : sampleCircAutocorr2D e l =
      ((nr * nc : ℕ) : ℝ)⁻¹ * ∑ p : Fin nr × Fin nc, e p * e (p.1 + l.1, p.2 + l.2) := by rfl

/-- Iterated row-column sum form of `sampleCircAutocorr2D`. -/
theorem sampleCircAutocorr2D_apply_prod (e : Fin nr × Fin nc → ℝ) (l : Fin nr) (m : Fin nc) :
    sampleCircAutocorr2D e (l, m) = ((nr * nc : ℕ) : ℝ)⁻¹ *
      ∑ i : Fin nr, ∑ j : Fin nc, e (i, j) * e (i + l, j + m) := by
  simp only [sampleCircAutocorr2D_apply, Fintype.sum_prod_type]

theorem sampleCircAutocorr2D_zero_signal (l : Fin nr × Fin nc) :
    sampleCircAutocorr2D (0 : Fin nr × Fin nc → ℝ) l = 0 := by simp [sampleCircAutocorr2D_apply]

/-- Quadratic scaling: `sampleCircAutocorr2D (c • e) l = c ^ 2 * sampleCircAutocorr2D e l`. -/
theorem sampleCircAutocorr2D_smul (c : ℝ) (e : Fin nr × Fin nc → ℝ) (l : Fin nr × Fin nc) :
    sampleCircAutocorr2D (c • e) l = c ^ 2 * sampleCircAutocorr2D e l := by
  simp only [sampleCircAutocorr2D_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma grid_cast_pos (nr nc : ℕ) [NeZero nr] [NeZero nc] :
    (0 : ℝ) < ((nr * nc : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (NeZero.pos nr) (NeZero.pos nc))

/-- Normalized 2D circular auto-correlation `ρ_l(e) = a_l(e) / a_{(0,0)}(e)` (`0` when `e = 0`). -/
def normCircAutocorr2D [NeZero nr] [NeZero nc]
    (e : Fin nr × Fin nc → ℝ) (l : Fin nr × Fin nc) : ℝ :=
  sampleCircAutocorr2D e l / sampleCircAutocorr2D e (0, 0)

theorem normCircAutocorr2D_def (nr nc : ℕ) [NeZero nr] [NeZero nc] :
    normCircAutocorr2D (nr := nr) (nc := nc) =
      fun e l ↦ sampleCircAutocorr2D e l / sampleCircAutocorr2D e (0, 0) := by rfl
section NeZeroGrid
variable [NeZero nr] [NeZero nc]
@[simp, grind =] theorem normCircAutocorr2D_apply (e : Fin nr × Fin nc → ℝ) (l : Fin nr × Fin nc) :
    normCircAutocorr2D e l = sampleCircAutocorr2D e l / sampleCircAutocorr2D e (0, 0) := by rfl

/-- At zero lag `(0, 0)`, `sampleCircAutocorr2D` equals the mean squared amplitude. -/
theorem sampleCircAutocorr2D_zero_lag (e : Fin nr × Fin nc → ℝ) :
    sampleCircAutocorr2D e (0, 0) = ((nr * nc : ℕ) : ℝ)⁻¹ * ∑ p : Fin nr × Fin nc, e p ^ 2 := by
  simp only [sampleCircAutocorr2D_apply, add_zero, Prod.mk.eta, sq]

private lemma sampleCircAutocorr2D_zero_sub_eq (e : Fin nr × Fin nc → ℝ) (c : ℝ) :
    sampleCircAutocorr2D e (0, 0) - c = ((nr * nc : ℕ) : ℝ)⁻¹ * ∑ p, (e p ^ 2 - c) := by
  rw [sampleCircAutocorr2D_zero_lag, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, mul_sub, ← mul_assoc,
    inv_mul_cancel₀ (grid_cast_pos nr nc).ne', one_mul]

/-- Zero-lag sample circular auto-correlation is nonnegative. -/
theorem sampleCircAutocorr2D_zero_lag_nonneg (e : Fin nr × Fin nc → ℝ) :
    0 ≤ sampleCircAutocorr2D e (0, 0) := by
  rw [sampleCircAutocorr2D_zero_lag]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Zero-lag sample circular auto-correlation is strictly positive iff `e ≠ 0`. -/
theorem sampleCircAutocorr2D_zero_lag_pos_iff (e : Fin nr × Fin nc → ℝ) :
    0 < sampleCircAutocorr2D e (0, 0) ↔ e ≠ 0 := by
  rw [sampleCircAutocorr2D_zero_lag, mul_pos_iff_of_pos_left (inv_pos.mpr (grid_cast_pos nr nc))]
  refine ⟨fun hpos he ↦ by subst he; simp at hpos, fun hne ↦ ?_⟩
  obtain ⟨p, hp⟩ : ∃ p, e p ≠ 0 := by by_contra h; push Not at h; exact hne (funext h)
  exact Finset.sum_pos' (fun q _ ↦ sq_nonneg (e q)) ⟨p, Finset.mem_univ p, sq_pos_of_ne_zero hp⟩

/-- Lag inversion symmetry `sampleCircAutocorr2D e (-l) = sampleCircAutocorr2D e l`. -/
theorem sampleCircAutocorr2D_neg_lag (e : Fin nr × Fin nc → ℝ) (l : Fin nr × Fin nc) :
    sampleCircAutocorr2D e (-l) = sampleCircAutocorr2D e l := by
  simp only [sampleCircAutocorr2D_apply]; congr 1
  refine Fintype.sum_equiv (Equiv.addRight (-l)) _ _ fun p ↦ ?_
  change e p * e (p.1 + (-l).1, p.2 + (-l).2) = e (p + -l) * e ((p + -l).1 + l.1, (p + -l).2 + l.2)
  rw [show (p + -l).1 + l.1 = p.1 by simp, show (p + -l).2 + l.2 = p.2 by simp,
    Prod.mk.eta, mul_comm]; rfl

/-- Cauchy–Schwarz / AM–GM bound: `|sampleCircAutocorr2D e l| ≤ sampleCircAutocorr2D e (0, 0)`. -/
theorem abs_sampleCircAutocorr2D_le (e : Fin nr × Fin nc → ℝ) (l : Fin nr × Fin nc) :
    |sampleCircAutocorr2D e l| ≤ sampleCircAutocorr2D e (0, 0) := by
  rw [sampleCircAutocorr2D_apply, sampleCircAutocorr2D_zero_lag, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
  have hshift : (∑ p : Fin nr × Fin nc, e (p.1 + l.1, p.2 + l.2) ^ 2) = ∑ p, e p ^ 2 :=
    Fintype.sum_equiv (Equiv.addRight l) _ _ fun _ ↦ rfl
  have hle : ∑ p : Fin nr × Fin nc, |e p * e (p.1 + l.1, p.2 + l.2)| ≤
      ∑ p : Fin nr × Fin nc, (e p ^ 2 + e (p.1 + l.1, p.2 + l.2) ^ 2) / 2 :=
    Finset.sum_le_sum fun p _ ↦ by
      rw [abs_mul]; nlinarith [sq_nonneg (|e p| - |e (p.1 + l.1, p.2 + l.2)|),
        sq_abs (e p), sq_abs (e (p.1 + l.1, p.2 + l.2))]
  have hsum := (Finset.abs_sum_le_sum_abs _ _).trans hle
  rw [← Finset.sum_div, Finset.sum_add_distrib, hshift] at hsum; linarith

/-- Ratio of raw circular correlation to squared Frobenius energy. -/
theorem normCircAutocorr2D_eq_div_sum_sq (e : Fin nr × Fin nc → ℝ) (l : Fin nr × Fin nc) :
    normCircAutocorr2D e l = (∑ p : Fin nr × Fin nc, e p * e (p.1 + l.1, p.2 + l.2)) /
      ∑ p, e p ^ 2 := by
  rw [normCircAutocorr2D_apply, sampleCircAutocorr2D_apply, sampleCircAutocorr2D_zero_lag,
    mul_div_mul_left _ _ (inv_ne_zero (grid_cast_pos nr nc).ne')]

theorem normCircAutocorr2D_zero_signal (l : Fin nr × Fin nc) :
    normCircAutocorr2D (nr := nr) (nc := nc) 0 l = 0 := by simp [normCircAutocorr2D_apply]

/-- At zero lag `(0, 0)`, every nonzero array satisfies `normCircAutocorr2D e (0, 0) = 1`. -/
theorem normCircAutocorr2D_zero_lag {e : Fin nr × Fin nc → ℝ} (he : e ≠ 0) :
    normCircAutocorr2D e (0, 0) = 1 :=
  div_self ((sampleCircAutocorr2D_zero_lag_pos_iff e).mpr he).ne'

/-- Lag inversion symmetry `normCircAutocorr2D e (-l) = normCircAutocorr2D e l`. -/
theorem normCircAutocorr2D_neg_lag (e : Fin nr × Fin nc → ℝ) (l : Fin nr × Fin nc) :
    normCircAutocorr2D e (-l) = normCircAutocorr2D e l := by
  rw [normCircAutocorr2D_apply, normCircAutocorr2D_apply, sampleCircAutocorr2D_neg_lag]

/-- Scale invariance of `normCircAutocorr2D`: for `c ≠ 0`, `ρ_l(c • e) = ρ_l(e)`. -/
theorem normCircAutocorr2D_smul {c : ℝ} (hc : c ≠ 0) (e : Fin nr × Fin nc → ℝ)
    (l : Fin nr × Fin nc) : normCircAutocorr2D (c • e) l = normCircAutocorr2D e l := by
  rw [normCircAutocorr2D_apply, normCircAutocorr2D_apply, sampleCircAutocorr2D_smul,
    sampleCircAutocorr2D_smul, mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

/-- Uniform unit bound `|normCircAutocorr2D e l| ≤ 1` for every real array `e` (including `0`). -/
theorem abs_normCircAutocorr2D_le_one (e : Fin nr × Fin nc → ℝ) (l : Fin nr × Fin nc) :
    |normCircAutocorr2D e l| ≤ 1 := by
  by_cases he : e = 0
  · subst he; simp
  · have hpos := (sampleCircAutocorr2D_zero_lag_pos_iff e).mpr he
    rw [normCircAutocorr2D_apply, abs_div, abs_of_pos hpos, div_le_one hpos]
    exact abs_sampleCircAutocorr2D_le e l
end NeZeroGrid
end Deterministic

/-! ### 2. Finite-grid 2D white noise and exact second-moment bounds -/
section WhiteNoiseField
variable {Ω : Type*} [MeasurableSpace Ω]

private lemma integrable_pow_of_memLp {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ}
    {k p : ℕ} (hf : MemLp f p P) (hk0 : k ≠ 0 := by decide) (hkp : k ≤ p := by decide) :
    Integrable (fun ω ↦ (f ω) ^ k) P :=
  ((hf.mono_exponent (by exact_mod_cast hkp : (k : ℝ≥0∞) ≤ p)).integrable_norm_pow hk0).mono'
    (hf.aestronglyMeasurable.pow k) (Eventually.of_forall fun _ ↦ by simp [norm_pow])

private lemma integrable_add_fun {P : Measure Ω} {f g : Ω → ℝ}
    (hf : Integrable f P) (hg : Integrable g P) : Integrable (fun ω ↦ f ω + g ω) P := hf.add hg

private lemma hasLaw_integral_pow {P : Measure Ω} {Y : Ω → ℝ} {μ : Measure ℝ} {k : ℕ}
    (h : HasLaw Y μ P) : ∫ ω, (Y ω) ^ k ∂P = ∫ x, x ^ k ∂μ :=
  h.integral_comp (f := fun x : ℝ ↦ x ^ k) (continuous_pow k).measurable.aestronglyMeasurable

private lemma integral_sq_sub_const_sq {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ}
    (hf : MemLp f 4 P) {σ : ℝ} (h2 : ∫ ω, (f ω) ^ 2 ∂P = σ ^ 2) :
    ∫ ω, ((f ω) ^ 2 - σ ^ 2) ^ 2 ∂P = (∫ ω, (f ω) ^ 4 ∂P) - σ ^ 4 := by
  have h4 := integrable_pow_of_memLp (k := 4) hf
  have h2i := (hf.mono_exponent (by norm_num)).integrable_sq
  have h1 : Integrable (fun ω ↦ (f ω) ^ 4 - 2 * σ ^ 2 * (f ω) ^ 2) P := h4.sub (h2i.const_mul _)
  rw [show (fun ω ↦ ((f ω) ^ 2 - σ ^ 2) ^ 2) =
      fun ω ↦ ((f ω) ^ 4 - 2 * σ ^ 2 * (f ω) ^ 2) + σ ^ 4 by ext; ring,
    integral_add h1 (integrable_const _), integral_sub h4 (h2i.const_mul _),
    integral_const_mul, integral_const, h2]; simp only [probReal_univ, one_smul]; ring

private lemma memLp_four_mul_of_indepFun {P : Measure Ω} [IsProbabilityMeasure P] {f g : Ω → ℝ}
    (hf : MemLp f 4 P) (hg : MemLp g 4 P) (hind : IndepFun f g P) :
    MemLp (fun ω ↦ f ω * g ω) 4 P := by
  have hm : Measurable (fun r : ℝ ↦ r ^ 4) := by fun_prop
  refine (integrable_norm_rpow_iff (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (by simp) (by simp)).mp (((hind.comp hm hm).integrable_mul
      (integrable_pow_of_memLp (k := 4) hf) (integrable_pow_of_memLp (k := 4) hg)).congr
      (Eventually.of_forall fun ω ↦ ?_))
  simp only [Function.comp_def, Pi.mul_apply, Real.norm_eq_abs, ENNReal.toReal_ofNat,
    Real.rpow_ofNat, abs_mul]
  rw [mul_pow, (by decide : Even 4).pow_abs, (by decide : Even 4).pow_abs]

/-- **2D finite-grid fourth-moment white noise**: mutually independent `L⁴(P)` variables on
`Fin nr × Fin nc` with zero mean, common variance `σ ^ 2`, and fourth moment `≤ M4`. -/
def IsWhiteNoiseField2D {nr nc : ℕ} (X : Fin nr × Fin nc → Ω → ℝ) (P : Measure Ω)
    (σ M4 : ℝ) : Prop :=
  iIndepFun X P ∧ (∀ p, MemLp (X p) 4 P) ∧ (∀ p, ∫ ω, X p ω ∂P = 0) ∧
    (∀ p, ∫ ω, (X p ω) ^ 2 ∂P = σ ^ 2) ∧ (∀ p, ∫ ω, (X p ω) ^ 4 ∂P ≤ M4)

section BasicField
variable {nr nc : ℕ} {X : Fin nr × Fin nc → Ω → ℝ} {P : Measure Ω} {σ M4 : ℝ}
theorem isWhiteNoiseField2D_def (X : Fin nr × Fin nc → Ω → ℝ) (P : Measure Ω) (σ M4 : ℝ) :
    IsWhiteNoiseField2D X P σ M4 = (iIndepFun X P ∧ (∀ p, MemLp (X p) 4 P) ∧
      (∀ p, ∫ ω, X p ω ∂P = 0) ∧ (∀ p, ∫ ω, (X p ω) ^ 2 ∂P = σ ^ 2) ∧
      (∀ p, ∫ ω, (X p ω) ^ 4 ∂P ≤ M4)) := by rfl

@[simp, grind =] theorem isWhiteNoiseField2D_iff : IsWhiteNoiseField2D X P σ M4 ↔
    iIndepFun X P ∧ (∀ p, MemLp (X p) 4 P) ∧ (∀ p, ∫ ω, X p ω ∂P = 0) ∧
      (∀ p, ∫ ω, (X p ω) ^ 2 ∂P = σ ^ 2) ∧ (∀ p, ∫ ω, (X p ω) ^ 4 ∂P ≤ M4) := Iff.rfl
namespace IsWhiteNoiseField2D
theorem iIndepFun (h : IsWhiteNoiseField2D X P σ M4) : ProbabilityTheory.iIndepFun X P := h.1

theorem memLp_four (h : IsWhiteNoiseField2D X P σ M4) (p) : MemLp (X p) 4 P := h.2.1 p

theorem memLp_two [IsProbabilityMeasure P] (h : IsWhiteNoiseField2D X P σ M4) (p) :
    MemLp (X p) 2 P := (h.memLp_four p).mono_exponent (by norm_num)

theorem integral_eq_zero (h : IsWhiteNoiseField2D X P σ M4) (p) : ∫ ω, X p ω ∂P = 0 := h.2.2.1 p

theorem integral_sq_eq (h : IsWhiteNoiseField2D X P σ M4) (p) :
    ∫ ω, (X p ω) ^ 2 ∂P = σ ^ 2 := h.2.2.2.1 p

theorem integral_pow_four_le (h : IsWhiteNoiseField2D X P σ M4) (p) :
    ∫ ω, (X p ω) ^ 4 ∂P ≤ M4 := h.2.2.2.2 p

/-- By Cauchy–Schwarz on any site of a nonempty grid, `σ ^ 4 ≤ M4`. -/
theorem pow_four_le [NeZero nr] [NeZero nc] [IsProbabilityMeasure P]
    (hX : IsWhiteNoiseField2D X P σ M4) : σ ^ 4 ≤ M4 := by
  have hnn : 0 ≤ ∫ ω, ((X (0, 0) ω) ^ 2 - σ ^ 2) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  rw [integral_sq_sub_const_sq (hX.memLp_four (0, 0)) (hX.integral_sq_eq (0, 0))] at hnn
  linarith [hX.integral_pow_four_le (0, 0)]
end IsWhiteNoiseField2D

/-- Independent `𝒩(0, σ²)` marginals satisfy `IsWhiteNoiseField2D X P σ (3 * σ ^ 4)`. -/
theorem isWhiteNoiseField2D_of_hasLaw_gaussianReal (hind : iIndepFun X P)
    (hlaw : ∀ p, HasLaw (X p) (gaussianReal 0 (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0)) P) :
    IsWhiteNoiseField2D X P σ (3 * σ ^ 4) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  refine ⟨hind, fun p ↦ (hlaw p).memLp (memLp_id_gaussianReal' 4 ENNReal.ofNat_ne_top),
    fun p ↦ ?_, fun p ↦ ?_, fun p ↦ ?_⟩
  · have h := (hlaw p).integral_eq; change ∫ ω, X p ω ∂P = ∫ x, x ∂gaussianReal 0 v at h
    rw [h, integral_id_gaussianReal]
  · rw [hasLaw_integral_pow (hlaw p), TauCeti.Probability.integral_sq_gaussianReal 0 v]
    change (σ ^ 2 : ℝ) + 0 ^ 2 = _; ring
  · have h4 := TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 v
    simp only [sub_zero] at h4; rw [hasLaw_integral_pow (hlaw p), h4]
    change 3 * (σ ^ 2) ^ 2 ≤ 3 * σ ^ 4; linarith [show (σ ^ 2) ^ 2 = σ ^ 4 by ring]

private lemma memLp_eight_and_integral_of_hasLaw_gaussianReal {Y : Ω → ℝ}
    (hlaw : HasLaw Y (gaussianReal 0 (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0)) P) :
    MemLp Y 8 P ∧ ∫ ω, (Y ω) ^ 8 ∂P = 105 * σ ^ 8 := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  refine ⟨hlaw.memLp (memLp_id_gaussianReal' 8 ENNReal.ofNat_ne_top), ?_⟩
  have h8 := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 v 4
  simp only [sub_zero, Nat.reduceMul] at h8
  rw [hasLaw_integral_pow hlaw, h8, show Nat.doubleFactorial (2 * 4 - 1) = 105 by decide]
  change (σ ^ 2) ^ 4 * ((105 : ℕ) : ℝ) = 105 * σ ^ 8; norm_num; ring

private lemma IsWhiteNoiseField2D.integral_mul_eq_zero (hX : IsWhiteNoiseField2D X P σ M4)
    {p q : Fin nr × Fin nc} (hpq : p ≠ q) : ∫ ω, X p ω * X q ω ∂P = 0 := by
  rw [(hX.iIndepFun.indepFun hpq).integral_fun_mul_eq_mul_integral
    (hX.memLp_four p).aestronglyMeasurable (hX.memLp_four q).aestronglyMeasurable,
    hX.integral_eq_zero p, zero_mul]

private lemma IsWhiteNoiseField2D.integral_sq_mul_sq (hX : IsWhiteNoiseField2D X P σ M4)
    {p q : Fin nr × Fin nc} (hpq : p ≠ q) : ∫ ω, (X p ω) ^ 2 * (X q ω) ^ 2 ∂P = σ ^ 4 := by
  have hc := ((hX.iIndepFun.indepFun hpq).comp (by fun_prop : Measurable (· ^ 2))
    (by fun_prop : Measurable (· ^ 2))).integral_fun_mul_eq_mul_integral
    ((hX.memLp_four p).aestronglyMeasurable.pow 2) ((hX.memLp_four q).aestronglyMeasurable.pow 2)
  dsimp only [Function.comp_def] at hc; rw [hc, hX.integral_sq_eq p, hX.integral_sq_eq q]; ring

private lemma IsWhiteNoiseField2D.integral_single_mul_three (hX : IsWhiteNoiseField2D X P σ M4)
    {a b c d : Fin nr × Fin nc} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) :
    ∫ ω, X a ω * (X b ω * X c ω * X d ω) ∂P = 0 := by
  classical
  have hm (p) : AEMeasurable (X p) P := (hX.memLp_four p).aestronglyMeasurable.aemeasurable
  let S : Finset (Fin nr × Fin nc) := {a}; let T : Finset (Fin nr × Fin nc) := {b, c, d}
  have hφ : Measurable (fun f : S → ℝ ↦ f ⟨a, by simp [S]⟩) := measurable_pi_apply _
  have hψ : Measurable (fun g : T → ℝ ↦
      g ⟨b, by simp [T]⟩ * g ⟨c, by simp [T]⟩ * g ⟨d, by simp [T]⟩) := by fun_prop
  have hc := ((hX.iIndepFun.indepFun_finset₀ S T (by simp [S, T, hab, hac, had]) hm).comp
    hφ hψ).integral_fun_mul_eq_mul_integral (hX.memLp_four a).aestronglyMeasurable
      (((hX.memLp_four b).aestronglyMeasurable.mul (hX.memLp_four c).aestronglyMeasurable).mul
        (hX.memLp_four d).aestronglyMeasurable)
  dsimp only [Function.comp_def] at hc; rw [hc, hX.integral_eq_zero a, zero_mul]

/-- For a fourth-moment white-noise field, `sampleCircAutocorr2D (X · ω) l` lies in `L²(P)`. -/
theorem IsWhiteNoiseField2D.memLp_two_sampleCircAutocorr2D (hX : IsWhiteNoiseField2D X P σ M4)
    (l : Fin nr × Fin nc) : MemLp (fun ω ↦ sampleCircAutocorr2D (fun p ↦ X p ω) l) 2 P := by
  have : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
  simp_rw [sampleCircAutocorr2D_apply]
  exact (memLp_finsetSum Finset.univ fun p _ ↦
    (hX.memLp_four p).fun_mul (hX.memLp_four (p.1 + l.1, p.2 + l.2))).const_mul _
end BasicField

section Moments
variable {nr nc : ℕ} [NeZero nr] [NeZero nc]
variable {X : Fin nr × Fin nc → Ω → ℝ} {P : Measure Ω} {σ M4 : ℝ}
private lemma ne_add_of_ne_zero {l : Fin nr × Fin nc} (hl : l ≠ (0, 0)) (p : Fin nr × Fin nc) :
    p ≠ p + l := fun h ↦ hl (left_eq_add.mp h)

/-- Exact expectation of `sampleCircAutocorr2D`: `σ ^ 2` at `(0, 0)` and `0` otherwise. -/
theorem IsWhiteNoiseField2D.integral_sampleCircAutocorr2D [IsProbabilityMeasure P]
    (hX : IsWhiteNoiseField2D X P σ M4) (l : Fin nr × Fin nc) :
    ∫ ω, sampleCircAutocorr2D (fun p ↦ X p ω) l ∂P = if l = (0, 0) then σ ^ 2 else 0 := by
  by_cases hl : l = (0, 0)
  · subst hl; simp only [↓reduceIte]; simp_rw [sampleCircAutocorr2D_zero_lag]
    rw [integral_const_mul, integral_finsetSum _ fun p _ ↦ (hX.memLp_two p).integrable_sq]
    simp_rw [hX.integral_sq_eq]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (grid_cast_pos nr nc).ne', one_mul]
  · simp only [hl, ↓reduceIte]
    have : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
    simp_rw [sampleCircAutocorr2D_apply]
    rw [integral_const_mul, integral_finsetSum _ fun p _ ↦
      ((hX.memLp_four p).fun_mul (hX.memLp_four (p.1 + l.1, p.2 + l.2))).integrable one_le_two]
    have hz (p : Fin nr × Fin nc) : ∫ ω, X p ω * X (p.1 + l.1, p.2 + l.2) ω ∂P = 0 :=
      hX.integral_mul_eq_zero (ne_add_of_ne_zero hl p)
    simp [hz]

/-- Sharp zero-lag variance bound `𝔼[(a_{(0,0)}(X) - σ²)²] ≤ (M4 - σ⁴) / (nr * nc)`. -/
theorem IsWhiteNoiseField2D.integral_sq_sub_sampleCircAutocorr2D_zero_le [IsProbabilityMeasure P]
    (hX : IsWhiteNoiseField2D X P σ M4) :
    ∫ ω, (sampleCircAutocorr2D (fun p ↦ X p ω) (0, 0) - σ ^ 2) ^ 2 ∂P ≤
      (M4 - σ ^ 4) / ((nr * nc : ℕ) : ℝ) := by
  let Y : Fin nr × Fin nc → Ω → ℝ := fun p ω ↦ (X p ω) ^ 2 - σ ^ 2
  have hY_L2 (p) : MemLp (Y p) 2 P := by
    have : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
    exact (by simpa only [sq] using (hX.memLp_four p).fun_mul (hX.memLp_four p) :
      MemLp (fun ω ↦ (X p ω) ^ 2) 2 P).sub (memLp_const (σ ^ 2))
  have hY_ind {p q} (hpq : p ≠ q) : ∫ ω, Y p ω * Y q ω ∂P = 0 := by
    have h0 : ∫ ω, Y p ω ∂P = 0 := by
      rw [integral_sub (hX.memLp_two p).integrable_sq (integrable_const _), hX.integral_sq_eq p,
        integral_const]; simp
    have hm : Measurable (fun r : ℝ ↦ r ^ 2 - σ ^ 2) := by fun_prop
    have hc := ((hX.iIndepFun.indepFun hpq).comp hm hm).integral_fun_mul_eq_mul_integral
      (hY_L2 p).aestronglyMeasurable (hY_L2 q).aestronglyMeasurable
    dsimp only [Function.comp_def] at hc; rw [hc, h0, zero_mul]
  have hp (p q) : Integrable (fun ω ↦ Y p ω * Y q ω) P := (hY_L2 p).integrable_mul (hY_L2 q)
  simp_rw [show ∀ ω, (sampleCircAutocorr2D (fun p ↦ X p ω) (0, 0) - σ ^ 2) ^ 2 =
    (((nr * nc : ℕ) : ℝ)⁻¹ ^ 2) * ∑ p, ∑ q, Y p ω * Y q ω from fun ω ↦ by
      rw [sampleCircAutocorr2D_zero_sub_eq, mul_pow,
        show (∑ p, ((X p ω) ^ 2 - σ ^ 2)) ^ 2 = (∑ p, Y p ω) * ∑ q, Y q ω from sq _,
        Finset.sum_mul_sum]]
  rw [integral_const_mul, integral_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q _ ↦ hp p q]
  simp_rw [show ∀ p, ∫ ω, ∑ q, Y p ω * Y q ω ∂P = ∫ ω, (Y p ω) ^ 2 ∂P from fun p ↦ by
    rw [integral_finsetSum _ fun q _ ↦ hp p q, Finset.sum_eq_single p
      (fun q _ hqp ↦ hY_ind hqp.symm) (fun h ↦ absurd (Finset.mem_univ p) h)]; simp only [sq]]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ by
    rw [integral_sq_sub_const_sq (hX.memLp_four p) (hX.integral_sq_eq p)]
    linarith [hX.integral_pow_four_le p] : _ ≤ ∑ _p : Fin nr × Fin nc, (M4 - σ ^ 4))
    (sq_nonneg _)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul]; field_simp [(grid_cast_pos nr nc).ne']

/-- **Exact off-diagonal second moment identity**: for every nonzero lag `l ≠ (0, 0)`,
`𝔼[a_l(X)²] = (if l + l = (0, 0) then 2 else 1) * σ⁴ / (nr * nc)`. -/
theorem IsWhiteNoiseField2D.integral_sq_sampleCircAutocorr2D_of_ne_zero
    (hX : IsWhiteNoiseField2D X P σ M4) {l : Fin nr × Fin nc} (hl : l ≠ (0, 0)) :
    ∫ ω, (sampleCircAutocorr2D (fun p ↦ X p ω) l) ^ 2 ∂P =
      (if l + l = (0, 0) then (2 : ℝ) else 1) * σ ^ 4 / ((nr * nc : ℕ) : ℝ) := by
  have : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
  have hl_ne (p) : p ≠ p + l := ne_add_of_ne_zero hl p
  have hprod (p) : MemLp (fun ω ↦ X p ω * X (p + l) ω) 2 P :=
    (hX.memLp_four p).fun_mul (hX.memLp_four (p + l))
  have hint (p q) : Integrable (fun ω ↦ (X p ω * X (p + l) ω) * (X q ω * X (q + l) ω)) P :=
    (hprod p).integrable_mul (hprod q)
  have hcross (p q : Fin nr × Fin nc) :
      ∫ ω, (X p ω * X (p + l) ω) * (X q ω * X (q + l) ω) ∂P =
        if q = p ∨ (l + l = (0, 0) ∧ q = p + l) then σ ^ 4 else 0 := by
    have h0 {u v w z} (heq : ∀ ω, (X p ω * X (p + l) ω) * (X q ω * X (q + l) ω) =
        X u ω * (X v ω * X w ω * X z ω)) (h1 : u ≠ v) (h2 : u ≠ w) (h3 : u ≠ z) :
        ∫ ω, (X p ω * X (p + l) ω) * (X q ω * X (q + l) ω) ∂P = 0 := by
      simp_rw [heq]; exact hX.integral_single_mul_three h1 h2 h3
    by_cases hqp : q = p
    · subst hqp; simp only [true_or, ↓reduceIte]
      simpa only [show ∀ ω, (X q ω * X (q + l) ω) * (X q ω * X (q + l) ω) =
        (X q ω) ^ 2 * (X (q + l) ω) ^ 2 from fun _ ↦ by ring] using hX.integral_sq_mul_sq (hl_ne q)
    · by_cases h2 : l + l = (0, 0) ∧ q = p + l
      · rcases h2 with ⟨h2l, rfl⟩
        have hb : p + l + l = p := by rw [add_assoc, show l + l = 0 from h2l, add_zero]
        simp only [hqp, h2l, and_self, or_true, ↓reduceIte, hb]
        simpa only [show ∀ ω, (X p ω * X (p + l) ω) * (X (p + l) ω * X p ω) =
          (X p ω) ^ 2 * (X (p + l) ω) ^ 2 from fun _ ↦ by ring] using
          hX.integral_sq_mul_sq (hl_ne p)
      · simp only [hqp, h2, or_self, ↓reduceIte]
        by_cases hq_pl : q = p + l
        · have hp_ql : p ≠ q + l := fun h ↦ h2 ⟨by
            have h0' : l + l = 0 := by simpa [hq_pl, add_assoc] using congrArg (· - p) h.symm
            exact h0', hq_pl⟩
          exact h0 (fun _ ↦ by ring) (hl_ne p) (Ne.symm hqp) hp_ql
        · by_cases hp_ql : p = q + l
          · exact h0 (fun _ ↦ by ring) hqp hq_pl (hl_ne q)
          · exact h0 (fun _ ↦ by ring) (hl_ne p) (Ne.symm hqp) hp_ql
  simp_rw [show ∀ ω, (sampleCircAutocorr2D (fun p ↦ X p ω) l) ^ 2 =
    (((nr * nc : ℕ) : ℝ)⁻¹ ^ 2) * ∑ p, ∑ q, (X p ω * X (p + l) ω) * (X q ω * X (q + l) ω) from
      fun ω ↦ by
        change (((nr * nc : ℕ) : ℝ)⁻¹ * ∑ p, X p ω * X (p + l) ω) ^ 2 = _
        rw [mul_pow, show (∑ p, X p ω * X (p + l) ω) ^ 2 =
          (∑ p, X p ω * X (p + l) ω) * ∑ q, X q ω * X (q + l) ω from sq _, Finset.sum_mul_sum]]
  rw [integral_const_mul, integral_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q _ ↦ hint p q]
  simp_rw [show ∀ p, ∫ ω, ∑ q, (X p ω * X (p + l) ω) * (X q ω * X (q + l) ω) ∂P =
      (if l + l = (0, 0) then (2 : ℝ) else 1) * σ ^ 4 from fun p ↦ by
    rw [integral_finsetSum _ fun q _ ↦ hint p q]; simp_rw [hcross]
    by_cases h2l : l + l = (0, 0)
    · simp only [h2l, true_and, ↓reduceIte]
      have hpair : (∑ q : Fin nr × Fin nc, if q = p ∨ q = p + l then σ ^ 4 else 0) =
          ∑ _q ∈ ({p, p + l} : Finset (Fin nr × Fin nc)), σ ^ 4 := by
        rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext q; simp) fun _ _ ↦ rfl
      rw [hpair, Finset.sum_pair (hl_ne p)]; ring
    · simp [h2l]]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul]; field_simp [(grid_cast_pos nr nc).ne']

/-- Sharp off-diagonal variance bound `𝔼[a_l(X)²] ≤ 2 σ⁴ / (nr * nc)` for every `l ≠ (0, 0)`. -/
theorem IsWhiteNoiseField2D.integral_sq_sampleCircAutocorr2D_of_ne_zero_le
    (hX : IsWhiteNoiseField2D X P σ M4) {l : Fin nr × Fin nc} (hl : l ≠ (0, 0)) :
    ∫ ω, (sampleCircAutocorr2D (fun p ↦ X p ω) l) ^ 2 ∂P ≤ 2 * σ ^ 4 / ((nr * nc : ℕ) : ℝ) := by
  rw [hX.integral_sq_sampleCircAutocorr2D_of_ne_zero hl]
  refine div_le_div_of_nonneg_right ?_ (grid_cast_pos nr nc).le
  split_ifs <;> nlinarith [pow_nonneg (sq_nonneg σ) 2]

/-- Unified mean-square error bound for `sampleCircAutocorr2D`. -/
theorem IsWhiteNoiseField2D.integral_sq_sub_sampleCircAutocorr2D_le [IsProbabilityMeasure P]
    (hX : IsWhiteNoiseField2D X P σ M4) (l : Fin nr × Fin nc) :
    ∫ ω, (sampleCircAutocorr2D (fun p ↦ X p ω) l - if l = (0, 0) then σ ^ 2 else 0) ^ 2 ∂P ≤
      (if l = (0, 0) then M4 - σ ^ 4 else 2 * σ ^ 4) / ((nr * nc : ℕ) : ℝ) := by
  by_cases hl : l = (0, 0)
  · simp only [hl, ↓reduceIte]; exact hX.integral_sq_sub_sampleCircAutocorr2D_zero_le
  · simp only [hl, ↓reduceIte, sub_zero]; exact hX.integral_sq_sampleCircAutocorr2D_of_ne_zero_le hl
end Moments

/-! ### 3. Fourth-moment `O(1 / (nr * nc)²)` bounds via greedy 3-coloring -/
section FourthMoment
private lemma exists_three_coloring_shift {G : Type*} [AddCommGroup G] [Finite G] (l : G) :
    ∃ c : G → Fin 3, ∀ p q : G, p ≠ q → (q = p + l ∨ p = q + l) → c p ≠ c q := by
  classical
  let _ := Fintype.ofFinite G
  suffices h : ∀ s : Finset G,
      ∃ c : G → Fin 3, ∀ p ∈ s, ∀ q ∈ s, p ≠ q → (q = p + l ∨ p = q + l) → c p ≠ c q by
    obtain ⟨c, hc⟩ := h Finset.univ; exact ⟨c, fun p q ↦ hc p (by simp) q (by simp)⟩
  intro s; induction s using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ 0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨c, hc⟩ := ih
    obtain ⟨col, _, hcol⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (lt_of_le_of_lt (Finset.card_le_two (a := c (a + l)) (b := c (a - l)))
        (by decide : 2 < (Finset.univ : Finset (Fin 3)).card))
    have h1 : col ≠ c (a + l) := fun h ↦ hcol (by simp [h])
    have h2 : col ≠ c (a - l) := fun h ↦ hcol (by simp [h])
    refine ⟨Function.update c a col, fun p hp q hq hpq hadj ↦ ?_⟩
    rcases Finset.mem_insert.mp hp with rfl | hps <;>
      rcases Finset.mem_insert.mp hq with rfl | hqs
    · exact absurd rfl hpq
    · rw [Function.update_self, Function.update_of_ne (by rintro rfl; exact ha hqs)]
      rcases hadj with rfl | hEq
      · exact h1
      · rw [eq_sub_of_add_eq hEq.symm]; exact h2
    · rw [Function.update_self, Function.update_of_ne (by rintro rfl; exact ha hps)]
      rcases hadj with hEq | rfl
      · rw [eq_sub_of_add_eq hEq.symm]; exact h2.symm
      · exact h1.symm
    · rw [Function.update_of_ne (by rintro rfl; exact ha hps),
        Function.update_of_ne (by rintro rfl; exact ha hqs)]; exact hc p hps q hqs hpq hadj

private lemma integral_sum_pow_four_le {ι : Type*} {P : Measure Ω} [IsProbabilityMeasure P]
    (S : Finset ι) {Z : ι → Ω → ℝ} {V2 V4 : ℝ} (hV2 : 0 ≤ V2)
    (h4 : ∀ a ∈ S, MemLp (Z a) 4 P) (hzero : ∀ a ∈ S, ∫ ω, Z a ω ∂P = 0)
    (hsq : ∀ a ∈ S, ∫ ω, (Z a ω) ^ 2 ∂P ≤ V2) (hpow4 : ∀ a ∈ S, ∫ ω, (Z a ω) ^ 4 ∂P ≤ V4)
    (hind : ∀ (a : ι) (s : Finset ι), a ∈ S → s ⊆ S → a ∉ s →
      IndepFun (Z a) (fun ω ↦ ∑ b ∈ s, Z b ω) P) :
    ∫ ω, (∑ a ∈ S, Z a ω) ^ 4 ∂P ≤ (S.card : ℝ) * V4 + 3 * (S.card : ℝ) ^ 2 * V2 ^ 2 := by
  classical
  have hmain : ∀ s : Finset ι, s ⊆ S →
      (∫ ω, (∑ b ∈ s, Z b ω) ^ 2 ∂P ≤ (s.card : ℝ) * V2) ∧
      (∫ ω, (∑ b ∈ s, Z b ω) ^ 4 ∂P ≤
        (s.card : ℝ) * V4 + 3 * (s.card : ℝ) * ((s.card : ℝ) - 1) * V2 ^ 2) := by
    intro s hs; induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have haS := hs (Finset.mem_insert_self a s); have hsS := (Finset.subset_insert a s).trans hs
      obtain ⟨ih2, ih4⟩ := ih hsS; let T : Ω → ℝ := fun ω ↦ ∑ b ∈ s, Z b ω
      have hZa := h4 a haS; have hT : MemLp T 4 P := memLp_finsetSum s fun b hb ↦ h4 b (hsS hb)
      have hT0 : ∫ ω, T ω ∂P = 0 := by
        rw [integral_finsetSum s fun b hb ↦ (integrable_pow_of_memLp (k := 1) (h4 b (hsS hb))).congr
          (Eventually.of_forall fun _ ↦ pow_one _)]
        exact Finset.sum_eq_zero fun b hb ↦ hzero b (hsS hb)
      have hip (i j : ℕ) (hi0 : i ≠ 0 := by decide) (hj0 : j ≠ 0 := by decide)
          (hi : i ≤ 4 := by decide) (hj : j ≤ 4 := by decide) :
          Integrable (fun ω ↦ (Z a ω) ^ i * (T ω) ^ j) P ∧
            ∫ ω, (Z a ω) ^ i * (T ω) ^ j ∂P = (∫ ω, (Z a ω) ^ i ∂P) * (∫ ω, (T ω) ^ j ∂P) := by
        have hij := (hind a s haS hsS ha).comp (by fun_prop : Measurable (· ^ i))
          (by fun_prop : Measurable (· ^ j))
        refine ⟨hij.integrable_mul (integrable_pow_of_memLp hZa hi0 hi)
          (integrable_pow_of_memLp hT hj0 hj), ?_⟩
        simpa [Function.comp_def] using hij.integral_fun_mul_eq_mul_integral
          (hZa.aestronglyMeasurable.pow i) (hT.aestronglyMeasurable.pow j)
      have h11 := hip 1 1; have hT2 := integrable_pow_of_memLp (k := 2) hT
      have hcard : ((insert a s).card : ℝ) = (s.card : ℝ) + 1 := by
        rw [Finset.card_insert_of_notMem ha]; push_cast; ring
      constructor
      · rw [show (fun ω ↦ (∑ b ∈ insert a s, Z b ω) ^ 2) = fun ω ↦ (Z a ω) ^ 2 +
            (2 * ((Z a ω) ^ 1 * (T ω) ^ 1) + (T ω) ^ 2) by ext; rw [Finset.sum_insert ha]; ring,
          integral_add (integrable_pow_of_memLp (k := 2) hZa)
            (integrable_add_fun (h11.1.const_mul 2) hT2),
          integral_add (h11.1.const_mul 2) hT2, integral_const_mul, h11.2]
        simp only [pow_one, hzero a haS, zero_mul, mul_zero, zero_add]
        rw [hcard]; linarith [hsq a haS, ih2]
      · have h31 := hip 3 1; have h22 := hip 2 2; have h13 := hip 1 3
        have hT4 := integrable_pow_of_memLp (k := 4) hT
        have hI3 := integrable_add_fun (h13.1.const_mul 4) hT4
        have hI2 := integrable_add_fun (h22.1.const_mul 6) hI3
        rw [show (fun ω ↦ (∑ b ∈ insert a s, Z b ω) ^ 4) = fun ω ↦ (Z a ω) ^ 4 +
            (4 * ((Z a ω) ^ 3 * (T ω) ^ 1) + (6 * ((Z a ω) ^ 2 * (T ω) ^ 2) +
              (4 * ((Z a ω) ^ 1 * (T ω) ^ 3) + (T ω) ^ 4))) by
            ext; rw [Finset.sum_insert ha]; ring,
          integral_add (integrable_pow_of_memLp (k := 4) hZa)
            (integrable_add_fun (h31.1.const_mul 4) hI2),
          integral_add (h31.1.const_mul 4) hI2, integral_add (h22.1.const_mul 6) hI3,
          integral_add (h13.1.const_mul 4) hT4, integral_const_mul, integral_const_mul,
          integral_const_mul, h31.2, h22.2, h13.2]
        simp only [pow_one, hT0, mul_zero, zero_add, hzero a haS, zero_mul]
        rw [hcard]; nlinarith [hpow4 a haS, ih4,
          mul_le_mul (hsq a haS) ih2 (integral_nonneg fun _ ↦ sq_nonneg _) hV2]
  nlinarith [(hmain S Finset.Subset.rfl).2, sq_nonneg V2, Nat.cast_nonneg (α := ℝ) S.card]

private lemma inv_pow_four_mul_bound {nr nc : ℕ} [NeZero nr] [NeZero nc] {a b C : ℝ}
    (ha : 0 ≤ a) (hle : C ≤ ((nr * nc : ℕ) : ℝ) * a + ((nr * nc : ℕ) : ℝ) ^ 2 * b) :
    ((nr * nc : ℕ) : ℝ)⁻¹ ^ 4 * C ≤ (a + b) / ((nr * nc : ℕ) : ℝ) ^ 2 := by
  have hn1 : (1 : ℝ) ≤ ((nr * nc : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (NeZero.pos nr) (NeZero.pos nc)
  have hstep := mul_le_mul_of_nonneg_right
    (by nlinarith : ((nr * nc : ℕ) : ℝ) ≤ ((nr * nc : ℕ) : ℝ) ^ 2) ha
  refine (mul_le_mul_of_nonneg_left (by linarith : C ≤ ((nr * nc : ℕ) : ℝ) ^ 2 * (a + b))
    (by positivity)).trans_eq ?_; field_simp [(grid_cast_pos nr nc).ne']

variable {nr nc : ℕ} [NeZero nr] [NeZero nc]
variable {X : Fin nr × Fin nc → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {σ M4 : ℝ}

/-- **Zero-lag fourth central moment `O(1 / (nr * nc)²)` bound** under uniform `L⁸` control:
`𝔼[(a_{(0,0)}(X) - σ²)⁴] ≤ (8 (M8 + σ⁸) + 3 (M4 - σ⁴)²) / (nr * nc)²`. -/
theorem IsWhiteNoiseField2D.integral_pow_four_sub_sampleCircAutocorr2D_zero_le {M8 : ℝ}
    (hX : IsWhiteNoiseField2D X P σ M4) (hL8 : ∀ p, MemLp (X p) 8 P)
    (hM8 : ∀ p, ∫ ω, (X p ω) ^ 8 ∂P ≤ M8) :
    ∫ ω, (sampleCircAutocorr2D (fun p ↦ X p ω) (0, 0) - σ ^ 2) ^ 4 ∂P ≤
      (8 * (M8 + σ ^ 8) + 3 * (M4 - σ ^ 4) ^ 2) / ((nr * nc : ℕ) : ℝ) ^ 2 := by
  classical
  let Y : Fin nr × Fin nc → Ω → ℝ := fun p ω ↦ (X p ω) ^ 2 - σ ^ 2
  have hY_L4 (p) : MemLp (Y p) 4 P := by
    have : ENNReal.HolderTriple 8 8 4 := .of_toReal (by norm_num [Real.holderTriple_iff])
    exact (by simpa only [sq] using (hL8 p).fun_mul (hL8 p) :
      MemLp (fun ω ↦ (X p ω) ^ 2) 4 P).sub (memLp_const (σ ^ 2))
  have hbound := integral_sum_pow_four_le (S := Finset.univ) (Z := Y) (V2 := M4 - σ ^ 4)
    (V4 := 8 * (M8 + σ ^ 8)) (sub_nonneg.mpr hX.pow_four_le) (fun p _ ↦ hY_L4 p)
    (fun p _ ↦ by rw [integral_sub (hX.memLp_two p).integrable_sq (integrable_const _),
      hX.integral_sq_eq p, integral_const]; simp)
    (fun p _ ↦ by rw [integral_sq_sub_const_sq (hX.memLp_four p) (hX.integral_sq_eq p)]
                  linarith [hX.integral_pow_four_le p])
    (fun p _ ↦ by
      have h8 := integrable_pow_of_memLp (k := 8) (hL8 p)
      have hle := integral_mono (integrable_pow_of_memLp (k := 4) (hY_L4 p))
        ((integrable_add_fun h8 (integrable_const (σ ^ 8))).const_mul 8) fun ω ↦ by
          have h1 := pow_le_pow_left₀ (sq_nonneg ((X p ω) ^ 2 - σ ^ 2))
            (by nlinarith [sq_nonneg ((X p ω) ^ 2 + σ ^ 2)] :
              ((X p ω) ^ 2 - σ ^ 2) ^ 2 ≤ 2 * ((X p ω) ^ 4 + σ ^ 4)) 2
          nlinarith [sq_nonneg ((X p ω) ^ 4 - σ ^ 4),
            show (Y p ω) ^ 4 = (((X p ω) ^ 2 - σ ^ 2) ^ 2) ^ 2 by simp only [Y]; ring]
      rw [integral_const_mul, integral_add h8 (integrable_const _), integral_const] at hle
      simp only [probReal_univ, one_smul] at hle; linarith [hM8 p])
    fun a s _ _ ha ↦ by
      have hm (p) : AEMeasurable (X p) P := (hX.memLp_four p).aestronglyMeasurable.aemeasurable
      simpa only [Function.comp_def, Finset.univ_eq_attach, ← Finset.sum_attach s (fun b ↦ Y b _)]
        using (hX.iIndepFun.indepFun_finset₀ {a} s (by simp [ha]) hm).comp
          (by fun_prop : Measurable fun f : ({a} : Finset _) → ℝ ↦ (f ⟨a, by simp⟩) ^ 2 - σ ^ 2)
          (by fun_prop : Measurable fun g : s → ℝ ↦ ∑ b : s, ((g b) ^ 2 - σ ^ 2))
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hbound
  simp_rw [sampleCircAutocorr2D_zero_sub_eq, mul_pow]; rw [integral_const_mul]
  exact inv_pow_four_mul_bound
    (by linarith [hM8 (0, 0), show (0 : ℝ) ≤ ∫ ω, (X (0, 0) ω) ^ 8 ∂P from
      integral_nonneg fun _ ↦ by positivity, show (0 : ℝ) ≤ σ ^ 8 by positivity])
    (by push_cast at hbound ⊢; linarith)

/-- **Off-diagonal fourth-moment `O(1 / (nr * nc)²)` bound** (requiring only `L⁴` moments) via
greedy 3-coloring: `𝔼[a_l(X)⁴] ≤ 27 * (M4² + 3 * σ⁸) / (nr * nc)²` for `l ≠ (0, 0)`. -/
theorem IsWhiteNoiseField2D.integral_pow_four_sampleCircAutocorr2D_of_ne_zero_le
    (hX : IsWhiteNoiseField2D X P σ M4) {l : Fin nr × Fin nc} (hl : l ≠ (0, 0)) :
    ∫ ω, (sampleCircAutocorr2D (fun p ↦ X p ω) l) ^ 4 ∂P ≤
      27 * (M4 ^ 2 + 3 * σ ^ 8) / ((nr * nc : ℕ) : ℝ) ^ 2 := by
  classical
  have hl_ne (p) : p ≠ p + l := ne_add_of_ne_zero hl p
  let Z : Fin nr × Fin nc → Ω → ℝ := fun p ω ↦ X p ω * X (p + l) ω
  have hZ_L4 (p) : MemLp (Z p) 4 P := memLp_four_mul_of_indepFun (hX.memLp_four p)
    (hX.memLp_four (p + l)) (hX.iIndepFun.indepFun (hl_ne p))
  obtain ⟨col, hcol⟩ := exists_three_coloring_shift l
  let S : Fin 3 → Finset (Fin nr × Fin nc) := fun k ↦ Finset.univ.filter fun p ↦ col p = k
  have hclass (k : Fin 3) : ∫ ω, (∑ p ∈ S k, Z p ω) ^ 4 ∂P ≤
      ((S k).card : ℝ) * M4 ^ 2 + 3 * ((S k).card : ℝ) ^ 2 * (σ ^ 4) ^ 2 := by
    refine integral_sum_pow_four_le (S k) (V2 := σ ^ 4) (V4 := M4 ^ 2) (by positivity)
      (fun p _ ↦ hZ_L4 p) (fun p _ ↦ hX.integral_mul_eq_zero (hl_ne p))
      (fun p _ ↦ by simpa only [Z, mul_pow] using (hX.integral_sq_mul_sq (hl_ne p)).le)
      (fun p _ ↦ by
        have hc := ((hX.iIndepFun.indepFun (hl_ne p)).comp (by fun_prop : Measurable (· ^ 4))
          (by fun_prop : Measurable (· ^ 4))).integral_fun_mul_eq_mul_integral
          ((hX.memLp_four p).aestronglyMeasurable.pow 4)
          ((hX.memLp_four (p + l)).aestronglyMeasurable.pow 4)
        dsimp only [Function.comp_def] at hc
        rw [show (fun ω ↦ (Z p ω) ^ 4) = fun ω ↦ (X p ω) ^ 4 * (X (p + l) ω) ^ 4 by
          ext; simp [Z]; ring, hc]
        exact (mul_le_mul (hX.integral_pow_four_le p) (hX.integral_pow_four_le (p + l))
          (integral_nonneg fun _ ↦ by positivity)
          ((by positivity : (0 : ℝ) ≤ σ ^ 4).trans hX.pow_four_le)).trans_eq (sq M4).symm)
      fun a s ha hs ha_not ↦ ?_
    have hm (p) : AEMeasurable (X p) P := (hX.memLp_four p).aestronglyMeasurable.aemeasurable
    let A : Finset (Fin nr × Fin nc) := {a, a + l}
    let B : Finset (Fin nr × Fin nc) := s.biUnion fun b ↦ {b, b + l}
    have hAB : Disjoint A B := by
      rw [Finset.disjoint_biUnion_right]; intro b hb
      have hab : a ≠ b := fun h ↦ ha_not (h ▸ hb)
      have hc : col a = col b :=
        ((Finset.mem_filter.mp ha).2).trans (Finset.mem_filter.mp (hs hb)).2.symm
      have h1 : a + l ≠ b := fun h ↦ hcol a b hab (Or.inl h.symm) hc
      have h2 : a ≠ b + l := fun h ↦ hcol a b hab (Or.inr h) hc
      simp [A, Finset.disjoint_left, hab, h1, h2]
    simpa only [Function.comp_def, Finset.univ_eq_attach, ← Finset.sum_attach s (fun b ↦ Z b _)]
      using (hX.iIndepFun.indepFun_finset₀ A B hAB hm).comp
        (by fun_prop : Measurable fun f : A → ℝ ↦ f ⟨a, by simp [A]⟩ * f ⟨a + l, by simp [A]⟩)
        (by fun_prop : Measurable fun g : B → ℝ ↦ ∑ b : s,
          g ⟨b.1, Finset.mem_biUnion.mpr ⟨b.1, b.2, by simp⟩⟩ *
          g ⟨b.1 + l, Finset.mem_biUnion.mpr ⟨b.1, b.2, by simp⟩⟩)
  have hS_L4 (k : Fin 3) : Integrable (fun ω ↦ (∑ p ∈ S k, Z p ω) ^ 4) P :=
    integrable_pow_of_memLp (k := 4) (memLp_finsetSum (S k) fun p _ ↦ hZ_L4 p)
  have hcard : ((S 0).card : ℝ) + ((S 1).card : ℝ) + ((S 2).card : ℝ) = ((nr * nc : ℕ) : ℝ) := by
    have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin nr × Fin nc)))
      (t := (Finset.univ : Finset (Fin 3))) (f := col) (fun _ _ ↦ Finset.mem_univ _)
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fin.sum_univ_three] at h
    exact_mod_cast h.symm
  have hsum_sq_card : ((S 0).card : ℝ) ^ 2 + ((S 1).card : ℝ) ^ 2 + ((S 2).card : ℝ) ^ 2 ≤
      ((nr * nc : ℕ) : ℝ) ^ 2 := by
    rw [← hcard]; nlinarith [Nat.cast_nonneg (α := ℝ) (S 0).card,
      Nat.cast_nonneg (α := ℝ) (S 1).card, Nat.cast_nonneg (α := ℝ) (S 2).card]
  have h01 := integrable_add_fun (hS_L4 0) (hS_L4 1)
  have hm1 := integral_mono (integrable_pow_of_memLp (k := 4)
    (memLp_finsetSum Finset.univ fun p _ ↦ hZ_L4 p))
    ((integrable_add_fun h01 (hS_L4 2)).const_mul 27) fun ω ↦ by
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := col)
        (f := fun p ↦ Z p ω) (fun _ _ ↦ Finset.mem_univ _), Fin.sum_univ_three]
      set a := ∑ p ∈ S 0, Z p ω; set b := ∑ p ∈ S 1, Z p ω; set c := ∑ p ∈ S 2, Z p ω
      have h1 := pow_le_pow_left₀ (sq_nonneg (a + b + c))
        (by nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)] :
          (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2)) 2
      nlinarith [sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (b ^ 2 - c ^ 2), sq_nonneg (c ^ 2 - a ^ 2),
        show (a + b + c) ^ 4 = ((a + b + c) ^ 2) ^ 2 by ring]
  rw [integral_const_mul, integral_add h01 (hS_L4 2), integral_add (hS_L4 0) (hS_L4 1)] at hm1
  simp_rw [show ∀ ω, (sampleCircAutocorr2D (fun p ↦ X p ω) l) ^ 4 =
    (((nr * nc : ℕ) : ℝ)⁻¹ ^ 4) * (∑ p, Z p ω) ^ 4 from fun ω ↦ by
      change (((nr * nc : ℕ) : ℝ)⁻¹ * ∑ p, Z p ω) ^ 4 = _; rw [mul_pow]]
  rw [integral_const_mul]
  refine (inv_pow_four_mul_bound (a := 27 * M4 ^ 2) (b := 81 * σ ^ 8) (by positivity) ?_).trans_eq
    (by ring)
  nlinarith [hclass 0, hclass 1, hclass 2, show (0 : ℝ) ≤ σ ^ 8 by positivity]
end FourthMoment

/-! ### 4. Convergence in probability (`TendstoInMeasure`) and almost-sure consistency -/
section Asymptotics
private lemma measureReal_ge_le_of_pow_integral {P : Measure Ω} [IsProbabilityMeasure P]
    {g : Ω → ℝ} {c ε B : ℝ} {q : ℕ} (hq : Even q) (hε : 0 < ε)
    (hint : Integrable (fun ω ↦ (g ω - c) ^ q) P) (hbound : ∫ ω, (g ω - c) ^ q ∂P ≤ B) :
    P.real {ω | ε ≤ |g ω - c|} ≤ B / ε ^ q := by
  have hsub : {ω | ε ≤ |g ω - c|} ⊆ {ω | ε ^ q ≤ (g ω - c) ^ q} := fun ω hω ↦ by
    have := pow_le_pow_left₀ hε.le hω q; rwa [hq.pow_abs] at this
  rw [le_div_iff₀ (pow_pos hε q), mul_comm]
  exact ((mul_le_mul_of_nonneg_left (measureReal_mono hsub) (pow_nonneg hε.le q)).trans
    (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun ω ↦ hq.pow_nonneg (g ω - c))
      hint (ε ^ q))).trans hbound

private lemma tendstoInMeasure_const_of_sq_bound {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ℕ → Ω → ℝ} {c C : ℝ} {n : ℕ → ℕ} (hL2 : ∀ k, MemLp (f k) 2 P)
    (hsq : ∀ k, ∫ ω, (f k ω - c) ^ 2 ∂P ≤ C / (n k : ℝ)) (hn : Tendsto n atTop atTop) :
    TendstoInMeasure P f atTop (fun _ ↦ c) := by
  rw [tendstoInMeasure_iff_measureReal_norm]; intro ε hε
  have hlim : Tendsto (fun k ↦ (C / ε ^ 2) * ((n k : ℝ)⁻¹)) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hn)).const_mul
      (C / ε ^ 2)
  refine squeeze_zero (g := fun k ↦ (C / (n k : ℝ)) / ε ^ 2) (fun _ ↦ ENNReal.toReal_nonneg)
    (fun k ↦ ?_) (hlim.congr fun _ ↦ by ring)
  simpa only [Real.norm_eq_abs] using measureReal_ge_le_of_pow_integral even_two hε
    ((hL2 k).sub (memLp_const c)).integrable_sq (hsq k)

private lemma ae_tendsto_of_pow_moment_summable {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ℕ → Ω → ℝ} {c : ℝ} {q : ℕ} (hq : Even q) {b : ℕ → ℝ} (hb_sum : Summable b)
    (hb_nn : ∀ k, 0 ≤ b k) (hint : ∀ k, Integrable (fun ω ↦ (f k ω - c) ^ q) P)
    (hbound : ∀ k, ∫ ω, (f k ω - c) ^ q ∂P ≤ b k) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ f k ω) atTop (𝓝 c) := by
  have hev (m : ℕ) : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, |f k ω - c| < ((m : ℝ) + 1)⁻¹ := by
    let ε : ℝ := ((m : ℝ) + 1)⁻¹; have hε : 0 < ε := inv_pos.mpr (by positivity)
    have hle (k : ℕ) : P {ω | ε ≤ |f k ω - c|} ≤ ENNReal.ofReal (b k / ε ^ q) := by
      rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal (measureReal_ge_le_of_pow_integral hq hε (hint k) (hbound k))
    have hfin : (∑' k, ENNReal.ofReal (b k / ε ^ q)) ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ div_nonneg (hb_nn k) (pow_nonneg hε.le q))
        (hb_sum.div_const (ε ^ q))]; exact ENNReal.ofReal_ne_top
    filter_upwards [ae_eventually_notMem (ne_top_of_le_ne_top hfin (tsum_le_tsum hle))] with ω hω
    exact hω.mono fun k hk ↦ lt_of_not_ge hk
  filter_upwards [ae_all_iff.mpr hev] with ω hω
  rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hω m)
  exact ⟨N, fun k hk ↦ by rw [Real.dist_eq]; exact (hN k hk).trans (by simpa [one_div] using hm)⟩

/-- For any injective sequence `k ↦ (nr k, nc k)`, `(((nr k * nc k : ℕ) : ℝ) ^ 2)⁻¹` is summable. -/
theorem summable_inv_sq_grid_of_injective {nr nc : ℕ → ℕ}
    (hinj : Function.Injective fun k : ℕ ↦ (nr k, nc k)) :
    Summable fun k : ℕ ↦ (((nr k * nc k : ℕ) : ℝ) ^ 2)⁻¹ := by
  have hp : Summable fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹ :=
    (Real.summable_nat_pow_inv (p := 2)).mpr (by norm_num)
  exact ((hp.mul_of_nonneg hp (fun _ ↦ by positivity) (fun _ ↦ by positivity)).comp_injective
    hinj).congr fun k ↦ by simp only [Function.comp_apply, Nat.cast_mul, mul_pow, mul_inv]

private lemma ae_tendsto_norm_of_sample {P : Measure Ω} {nr nc : ℕ → ℕ} [∀ k, NeZero (nr k)]
    [∀ k, NeZero (nc k)] {X : ∀ k, Fin (nr k) × Fin (nc k) → Ω → ℝ} {σ : ℝ} (hσ : σ ≠ 0)
    {l : ∀ k, Fin (nr k) × Fin (nc k)}
    (h0 : ∀ᵐ ω ∂P, Tendsto (fun k ↦ sampleCircAutocorr2D (fun p ↦ X k p ω) (0, 0)) atTop
      (𝓝 (σ ^ 2)))
    (hl : ∀ᵐ ω ∂P, Tendsto (fun k ↦ sampleCircAutocorr2D (fun p ↦ X k p ω) (l k)) atTop
      (𝓝 (if l 0 = (0, 0) then σ ^ 2 else 0))) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ normCircAutocorr2D (fun p ↦ X k p ω) (l k)) atTop
      (𝓝 (if l 0 = (0, 0) then 1 else 0)) := by
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  filter_upwards [h0, hl] with ω hω0 hωl
  have hdiv := hωl.div hω0 hσ2
  rwa [show ((if l 0 = (0, 0) then σ ^ 2 else 0) / σ ^ 2) = if l 0 = (0, 0) then 1 else 0 by
    split_ifs <;> simp [div_self hσ2]] at hdiv

section Sequences
variable {P : Measure Ω} [IsProbabilityMeasure P]
variable {nr nc : ℕ → ℕ} [∀ k, NeZero (nr k)] [∀ k, NeZero (nc k)]
variable {X : ∀ k, Fin (nr k) × Fin (nc k) → Ω → ℝ} {σ M4 : ℝ} {l : ∀ k, Fin (nr k) × Fin (nc k)}

/-- Unified piecewise convergence in probability of `sampleCircAutocorr2D` as `nr k * nc k → ∞`. -/
theorem tendstoInMeasure_sampleCircAutocorr2D (hX : ∀ k, IsWhiteNoiseField2D (X k) P σ M4)
    (hl : (∀ k, l k = (0, 0)) ∨ (∀ k, l k ≠ (0, 0)))
    (hgrid : Tendsto (fun k ↦ nr k * nc k) atTop atTop) :
    TendstoInMeasure P (fun k ω ↦ sampleCircAutocorr2D (fun p ↦ X k p ω) (l k)) atTop
      (fun _ ↦ if l 0 = (0, 0) then σ ^ 2 else 0) := by
  rcases hl with hl0 | hlne
  · simp only [hl0, ↓reduceIte]
    exact tendstoInMeasure_const_of_sq_bound (fun k ↦ (hX k).memLp_two_sampleCircAutocorr2D (0, 0))
      (fun k ↦ (hX k).integral_sq_sub_sampleCircAutocorr2D_zero_le) hgrid
  · simp only [hlne 0, ↓reduceIte]
    exact tendstoInMeasure_const_of_sq_bound (fun k ↦ (hX k).memLp_two_sampleCircAutocorr2D (l k))
      (fun k ↦ by simpa using (hX k).integral_sq_sampleCircAutocorr2D_of_ne_zero_le (hlne k)) hgrid

/-- Unified piecewise convergence in probability of `normCircAutocorr2D` for `σ ≠ 0`. -/
theorem tendstoInMeasure_normCircAutocorr2D (hσ : σ ≠ 0)
    (hX : ∀ k, IsWhiteNoiseField2D (X k) P σ M4) (hl : (∀ k, l k = (0, 0)) ∨ (∀ k, l k ≠ (0, 0)))
    (hgrid : Tendsto (fun k ↦ nr k * nc k) atTop atTop) :
    TendstoInMeasure P (fun k ω ↦ normCircAutocorr2D (fun p ↦ X k p ω) (l k)) atTop
      (fun _ ↦ if l 0 = (0, 0) then 1 else 0) := by
  have hσ2 := sq_pos_of_ne_zero hσ
  have h0s := tendstoInMeasure_sampleCircAutocorr2D hX (l := fun _ ↦ (0, 0))
    (Or.inl fun _ ↦ rfl) hgrid
  simp only [↓reduceIte] at h0s
  have h0 := (tendstoInMeasure_iff_measureReal_norm.mp h0s) (σ ^ 2 / 2) (half_pos hσ2)
  rcases hl with hl0 | hlne
  · simp only [hl0, ↓reduceIte]; rw [tendstoInMeasure_iff_measureReal_norm]; intro ε hε
    refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun k ↦ measureReal_mono fun ω hω ↦ ?_) h0
    simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at hω ⊢; by_contra hlt; push Not at hlt
    have hpos : 0 < sampleCircAutocorr2D (fun p ↦ X k p ω) (0, 0) := by linarith [(abs_lt.mp hlt).1]
    rw [normCircAutocorr2D_zero_lag ((sampleCircAutocorr2D_zero_lag_pos_iff _).mp hpos),
      sub_self, abs_zero] at hω; linarith
  · simp only [hlne 0, ↓reduceIte]; rw [tendstoInMeasure_iff_measureReal_norm]; intro ε hε
    have hls := tendstoInMeasure_sampleCircAutocorr2D hX (Or.inr hlne) hgrid
    simp only [hlne 0, ↓reduceIte] at hls
    have hl_lim := (tendstoInMeasure_iff_measureReal_norm.mp hls)
      (ε * (σ ^ 2 / 2)) (mul_pos hε (half_pos hσ2))
    refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun k ↦ ?_)
      (by simpa only [add_zero] using h0.add hl_lim)
    refine (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_union_le _ _)
    by_contra hnot; simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, Real.norm_eq_abs,
      sub_zero] at hω hnot
    have hgt : σ ^ 2 / 2 < sampleCircAutocorr2D (fun p ↦ X k p ω) (0, 0) := by
      linarith [(abs_lt.mp hnot.1).1]
    have hpos : 0 < sampleCircAutocorr2D (fun p ↦ X k p ω) (0, 0) := by linarith
    rw [normCircAutocorr2D_apply, abs_div, abs_of_pos hpos, le_div_iff₀ hpos] at hω
    linarith [mul_lt_mul_of_pos_left hgt hε]

/-- Almost-sure convergence of `sampleCircAutocorr2D` under `∑ (nr k * nc k)⁻¹ < ∞` (`L⁴` only). -/
theorem ae_tendsto_sampleCircAutocorr2D_of_summable_inv
    (hX : ∀ k, IsWhiteNoiseField2D (X k) P σ M4) (hl : (∀ k, l k = (0, 0)) ∨ (∀ k, l k ≠ (0, 0)))
    (hsum : Summable fun k ↦ ((nr k * nc k : ℕ) : ℝ)⁻¹) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ sampleCircAutocorr2D (fun p ↦ X k p ω) (l k)) atTop
      (𝓝 (if l 0 = (0, 0) then σ ^ 2 else 0)) := by
  rcases hl with hl0 | hlne
  · simp only [hl0, ↓reduceIte]
    exact ae_tendsto_of_pow_moment_summable (q := 2) even_two (hsum.mul_left (M4 - σ ^ 4))
      (fun k ↦ mul_nonneg (sub_nonneg.mpr (hX k).pow_four_le) (by positivity))
      (fun k ↦ ((hX k).memLp_two_sampleCircAutocorr2D (0, 0) |>.sub (memLp_const _)).integrable_sq)
      (fun k ↦ by rw [← div_eq_mul_inv]; exact (hX k).integral_sq_sub_sampleCircAutocorr2D_zero_le)
  · simp only [hlne 0, ↓reduceIte]
    exact ae_tendsto_of_pow_moment_summable (q := 2) even_two (hsum.mul_left (2 * σ ^ 4))
      (fun _ ↦ by positivity)
      (fun k ↦ by simpa using ((hX k).memLp_two_sampleCircAutocorr2D (l k)).integrable_sq)
      (fun k ↦ by simp_rw [sub_zero]; rw [← div_eq_mul_inv]
                  exact (hX k).integral_sq_sampleCircAutocorr2D_of_ne_zero_le (hlne k))

/-- Almost-sure convergence of `normCircAutocorr2D` for `σ ≠ 0` under `∑ (nr k * nc k)⁻¹ < ∞`. -/
theorem ae_tendsto_normCircAutocorr2D_of_summable_inv (hσ : σ ≠ 0)
    (hX : ∀ k, IsWhiteNoiseField2D (X k) P σ M4) (hl : (∀ k, l k = (0, 0)) ∨ (∀ k, l k ≠ (0, 0)))
    (hsum : Summable fun k ↦ ((nr k * nc k : ℕ) : ℝ)⁻¹) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ normCircAutocorr2D (fun p ↦ X k p ω) (l k)) atTop
      (𝓝 (if l 0 = (0, 0) then 1 else 0)) := by
  have h0 := ae_tendsto_sampleCircAutocorr2D_of_summable_inv hX (l := fun _ ↦ (0, 0))
    (Or.inl fun _ ↦ rfl) hsum
  simp only [↓reduceIte] at h0
  exact ae_tendsto_norm_of_sample hσ h0 (ae_tendsto_sampleCircAutocorr2D_of_summable_inv hX hl hsum)

/-- Almost-sure convergence of `sampleCircAutocorr2D` along every injective grid sequence
`k ↦ (nr k, nc k)` under `L⁸` moment control (only `L⁴` needed at nonzero lags). -/
theorem ae_tendsto_sampleCircAutocorr2D_of_injective {M8 : ℝ}
    (hX : ∀ k, IsWhiteNoiseField2D (X k) P σ M4) (hL8 : ∀ k p, MemLp (X k p) 8 P)
    (hM8 : ∀ k p, ∫ ω, (X k p ω) ^ 8 ∂P ≤ M8) (hl : (∀ k, l k = (0, 0)) ∨ (∀ k, l k ≠ (0, 0)))
    (hinj : Function.Injective fun k : ℕ ↦ (nr k, nc k)) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ sampleCircAutocorr2D (fun p ↦ X k p ω) (l k)) atTop
      (𝓝 (if l 0 = (0, 0) then σ ^ 2 else 0)) := by
  have hsum := summable_inv_sq_grid_of_injective hinj
  rcases hl with hl0 | hlne
  · simp only [hl0, ↓reduceIte]
    have hM8_nn : 0 ≤ M8 + σ ^ 8 := by
      linarith [hM8 0 (0, 0), show (0 : ℝ) ≤ ∫ ω, (X 0 (0, 0) ω) ^ 8 ∂P from
        integral_nonneg fun _ ↦ by positivity, show (0 : ℝ) ≤ σ ^ 8 by positivity]
    refine ae_tendsto_of_pow_moment_summable (q := 4) (by decide)
      (hsum.mul_left (8 * (M8 + σ ^ 8) + 3 * (M4 - σ ^ 4) ^ 2)) (fun _ ↦ by positivity)
      (fun k ↦ ?_) fun k ↦ by rw [← div_eq_mul_inv]
                              exact (hX k).integral_pow_four_sub_sampleCircAutocorr2D_zero_le
                                (hL8 k) (hM8 k)
    have : ENNReal.HolderTriple 8 8 4 := .of_toReal (by norm_num [Real.holderTriple_iff])
    have hsq (p) : MemLp (fun ω ↦ (X k p ω) ^ 2) 4 P := by
      simpa only [sq] using (hL8 k p).fun_mul (hL8 k p)
    have hsum4 : MemLp (fun ω ↦ ((nr k * nc k : ℕ) : ℝ)⁻¹ * ∑ p, (X k p ω) ^ 2) 4 P :=
      (memLp_finsetSum Finset.univ fun p _ ↦ hsq p).const_mul _
    have h4 : MemLp (fun ω ↦ sampleCircAutocorr2D (fun p ↦ X k p ω) (0, 0) - σ ^ 2) 4 P := by
      simp_rw [sampleCircAutocorr2D_zero_lag]; exact hsum4.sub (memLp_const (σ ^ 2))
    exact integrable_pow_of_memLp (k := 4) h4
  · simp only [hlne 0, ↓reduceIte]
    refine ae_tendsto_of_pow_moment_summable (q := 4) (by decide)
      (hsum.mul_left (27 * (M4 ^ 2 + 3 * σ ^ 8))) (fun _ ↦ by positivity) (fun k ↦ ?_)
      fun k ↦ by simp_rw [sub_zero]; rw [← div_eq_mul_inv]
                 exact (hX k).integral_pow_four_sampleCircAutocorr2D_of_ne_zero_le (hlne k)
    have h4 : MemLp (fun ω ↦ sampleCircAutocorr2D (fun p ↦ X k p ω) (l k)) 4 P :=
      (memLp_finsetSum Finset.univ fun p _ ↦ memLp_four_mul_of_indepFun ((hX k).memLp_four p)
        ((hX k).memLp_four (p.1 + (l k).1, p.2 + (l k).2))
        ((hX k).iIndepFun.indepFun (ne_add_of_ne_zero (hlne k) p))).const_mul _
    simpa only [sub_zero] using integrable_pow_of_memLp (k := 4) h4

/-- Almost-sure convergence of `normCircAutocorr2D` (`σ ≠ 0`) along every injective grid sequence
`k ↦ (nr k, nc k)` under `L⁸` moment control. -/
theorem ae_tendsto_normCircAutocorr2D_of_injective {M8 : ℝ} (hσ : σ ≠ 0)
    (hX : ∀ k, IsWhiteNoiseField2D (X k) P σ M4) (hL8 : ∀ k p, MemLp (X k p) 8 P)
    (hM8 : ∀ k p, ∫ ω, (X k p ω) ^ 8 ∂P ≤ M8) (hl : (∀ k, l k = (0, 0)) ∨ (∀ k, l k ≠ (0, 0)))
    (hinj : Function.Injective fun k : ℕ ↦ (nr k, nc k)) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ normCircAutocorr2D (fun p ↦ X k p ω) (l k)) atTop
      (𝓝 (if l 0 = (0, 0) then 1 else 0)) := by
  have h0 := ae_tendsto_sampleCircAutocorr2D_of_injective hX hL8 hM8 (l := fun _ ↦ (0, 0))
    (Or.inl fun _ ↦ rfl) hinj
  simp only [↓reduceIte] at h0
  exact ae_tendsto_norm_of_sample hσ h0
    (ae_tendsto_sampleCircAutocorr2D_of_injective hX hL8 hM8 hl hinj)

section GaussianSeq
variable (hind : ∀ k, iIndepFun (X k) P)
variable (hlaw : ∀ k p, HasLaw (X k p) (gaussianReal 0 (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0)) P)
variable (hl : (∀ k, l k = (0, 0)) ∨ (∀ k, l k ≠ (0, 0)))
include hind hlaw hl
/-- Gaussian specialization: convergence in probability of `sampleCircAutocorr2D`. -/
theorem tendstoInMeasure_sampleCircAutocorr2D_gaussian
    (hgrid : Tendsto (fun k ↦ nr k * nc k) atTop atTop) :
    TendstoInMeasure P (fun k ω ↦ sampleCircAutocorr2D (fun p ↦ X k p ω) (l k)) atTop
      (fun _ ↦ if l 0 = (0, 0) then σ ^ 2 else 0) :=
  tendstoInMeasure_sampleCircAutocorr2D
    (fun k ↦ isWhiteNoiseField2D_of_hasLaw_gaussianReal (hind k) (hlaw k)) hl hgrid

/-- Gaussian specialization: convergence in probability of `normCircAutocorr2D` (`σ ≠ 0`). -/
theorem tendstoInMeasure_normCircAutocorr2D_gaussian (hσ : σ ≠ 0)
    (hgrid : Tendsto (fun k ↦ nr k * nc k) atTop atTop) :
    TendstoInMeasure P (fun k ω ↦ normCircAutocorr2D (fun p ↦ X k p ω) (l k)) atTop
      (fun _ ↦ if l 0 = (0, 0) then 1 else 0) :=
  tendstoInMeasure_normCircAutocorr2D hσ
    (fun k ↦ isWhiteNoiseField2D_of_hasLaw_gaussianReal (hind k) (hlaw k)) hl hgrid

/-- Gaussian specialization: almost-sure convergence of `sampleCircAutocorr2D` (injective grids). -/
theorem ae_tendsto_sampleCircAutocorr2D_gaussian_of_injective
    (hinj : Function.Injective fun k : ℕ ↦ (nr k, nc k)) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ sampleCircAutocorr2D (fun p ↦ X k p ω) (l k)) atTop
      (𝓝 (if l 0 = (0, 0) then σ ^ 2 else 0)) :=
  ae_tendsto_sampleCircAutocorr2D_of_injective
    (fun k ↦ isWhiteNoiseField2D_of_hasLaw_gaussianReal (hind k) (hlaw k))
    (fun k p ↦ (memLp_eight_and_integral_of_hasLaw_gaussianReal (hlaw k p)).1)
    (fun k p ↦ (memLp_eight_and_integral_of_hasLaw_gaussianReal (hlaw k p)).2.le) hl hinj

/-- Gaussian specialization: almost-sure convergence of `normCircAutocorr2D` (injective grids). -/
theorem ae_tendsto_normCircAutocorr2D_gaussian_of_injective (hσ : σ ≠ 0)
    (hinj : Function.Injective fun k : ℕ ↦ (nr k, nc k)) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ normCircAutocorr2D (fun p ↦ X k p ω) (l k)) atTop
      (𝓝 (if l 0 = (0, 0) then 1 else 0)) :=
  ae_tendsto_normCircAutocorr2D_of_injective hσ
    (fun k ↦ isWhiteNoiseField2D_of_hasLaw_gaussianReal (hind k) (hlaw k))
    (fun k p ↦ (memLp_eight_and_integral_of_hasLaw_gaussianReal (hlaw k p)).1)
    (fun k p ↦ (memLp_eight_and_integral_of_hasLaw_gaussianReal (hlaw k p)).2.le) hl hinj
end GaussianSeq
end Sequences
end Asymptotics
end WhiteNoiseField

/-! ### 5. Concrete deterministic and stochastic non-vacuity witnesses -/
section Witnesses
/-- Unit impulse witness on `Fin 2 × Fin 2`: `a_l(δ) = (1/4) δ` and `ρ_l(δ) = δ`. -/
theorem unitImpulse2D_normCircAutocorr2D (l : Fin 2 × Fin 2) :
    let δ : Fin 2 × Fin 2 → ℝ := fun p ↦ if p = (0, 0) then 1 else 0
    sampleCircAutocorr2D δ l = (if l = (0, 0) then 1 / 4 else 0) ∧
      normCircAutocorr2D δ l = if l = (0, 0) then 1 else 0 := by
  intro δ
  have hs : sampleCircAutocorr2D δ l = if l = (0, 0) then 1 / 4 else 0 := by
    rcases l with ⟨l1, l2⟩; fin_cases l1 <;> fin_cases l2 <;>
      simp [δ, sampleCircAutocorr2D_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  have h0 : sampleCircAutocorr2D δ (0, 0) = 1 / 4 := by simp [δ, sampleCircAutocorr2D_apply]
  exact ⟨hs, by rw [normCircAutocorr2D_apply, hs, h0]; split_ifs <;> norm_num⟩

/-- Non-white constant signal witness on `Fin 2 × Fin 2`: both auto-correlations equal `1`. -/
theorem constOne2D_normCircAutocorr2D (l : Fin 2 × Fin 2) :
    sampleCircAutocorr2D (fun _ : Fin 2 × Fin 2 ↦ (1 : ℝ)) l = 1 ∧
      normCircAutocorr2D (fun _ : Fin 2 × Fin 2 ↦ (1 : ℝ)) l = 1 := by
  have h1 (m) : sampleCircAutocorr2D (fun _ : Fin 2 × Fin 2 ↦ (1 : ℝ)) m = 1 := by
    simp [sampleCircAutocorr2D_apply, Fintype.card_prod]
  exact ⟨h1 l, by rw [normCircAutocorr2D_apply, h1 l, h1 (0, 0), div_one]⟩

/-- Stochastic witness: coordinate projections on `Measure.pi` of `gaussianReal`. -/
theorem isWhiteNoiseField2D_pi_gaussianReal (nr nc : ℕ) (σ : ℝ) :
    IsWhiteNoiseField2D (fun p (ω : Fin nr × Fin nc → ℝ) ↦ ω p)
      (Measure.pi fun _ : Fin nr × Fin nc ↦ gaussianReal 0 (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0))
      σ (3 * σ ^ 4) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  let μ : Fin nr × Fin nc → Measure ℝ := fun _ ↦ gaussianReal 0 v
  let _ : ∀ i, IsProbabilityMeasure (μ i) := fun _ ↦
    inferInstanceAs (IsProbabilityMeasure (gaussianReal 0 v))
  exact isWhiteNoiseField2D_of_hasLaw_gaussianReal
    (iIndepFun_pi (μ := μ) (X := fun _ ↦ id) fun _ ↦ measurable_id.aemeasurable)
    fun p ↦ ⟨(measurable_pi_apply p).aemeasurable, (measurePreserving_eval μ p).map_eq⟩

/-- Negative non-tautology witness on `Fin 2 × Fin 2`: a constant `1` field under a probability
measure fails zero-mean whiteness for every `(σ, M4)`. -/
theorem not_isWhiteNoiseField2D_const_one (σ M4 : ℝ) :
    ¬ IsWhiteNoiseField2D (fun (_ : Fin 2 × Fin 2) (_ : Fin 2 × Fin 2 → ℝ) ↦ (1 : ℝ))
      (Measure.pi fun _ : Fin 2 × Fin 2 ↦ gaussianReal 0 1) σ M4 := by
  intro h
  have h0 := h.integral_eq_zero (0, 0)
  simp at h0
end Witnesses
end ProbabilityTheory
