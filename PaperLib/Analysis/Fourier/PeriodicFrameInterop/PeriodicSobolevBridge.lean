module

public import TauCeti.Analysis.Fourier.AddCircle
public import PaperLib.Analysis.Fourier.AddCircleMeasure
public import PaperLib.Analysis.Fourier.AbelSeries
public import TauCeti.Analysis.Sobolev.Circle.Basic

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Periodic Sobolev Spaces on `AddCircle T`, Parseval Equivalence, and Abel–Poisson Approximation

This module develops fractional and integer-order periodic Sobolev spaces on `AddCircle T`,
establishing quadratic Sobolev weight properties, Parseval equivalence with iterated periodic
derivatives, one-dimensional Sobolev–Morrey embeddings into continuous functions, and
Abel–Poisson smoothing estimates.
-/

public section

noncomputable section

open scoped ENNReal ComplexConjugate Real Topology

open MeasureTheory Filter AddCircle

namespace Analysis.FourierFrameInterop

section WeightAndMembership

/-- The quadratic Fourier Sobolev weight `(1 + k^2)^s` of order `s : ℝ` at frequency `k : ℤ`. -/
def sobolevWeight (s : ℝ) (k : ℤ) : ℝ :=
  (1 + (k : ℝ) ^ 2) ^ s

theorem sobolevWeight_def (s : ℝ) (k : ℤ) :
    sobolevWeight s k = (1 + (k : ℝ) ^ 2) ^ s := by rfl

private theorem one_add_sq_pos (k : ℤ) : 0 < 1 + (k : ℝ) ^ 2 := by positivity

private theorem one_le_one_add_sq (k : ℤ) : 1 ≤ 1 + (k : ℝ) ^ 2 := by
  have hk : 0 ≤ (k : ℝ) ^ 2 := sq_nonneg (k : ℝ)
  linarith

private theorem one_add_pow_le_two_pow {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    (1 + x) ^ m ≤ (2 : ℝ) ^ m * (1 + x ^ m) := by
  by_cases hx1 : x ≤ 1
  · have h2 : (1 + x) ^ m ≤ (2 : ℝ) ^ m := pow_le_pow_left₀ (by linarith) (by linarith) m
    have h3 : (1 : ℝ) ≤ 1 + x ^ m := by linarith [pow_nonneg hx m]
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) m]
  · have h1x : 1 ≤ x := le_of_not_ge hx1
    have h2 : (1 + x) ^ m ≤ (2 * x) ^ m := pow_le_pow_left₀ (by linarith) (by linarith) m
    rw [mul_pow] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

theorem sobolevWeight_pos (s : ℝ) (k : ℤ) : 0 < sobolevWeight s k := by
  rw [sobolevWeight_def]; exact Real.rpow_pos_of_pos (one_add_sq_pos k) s

theorem sobolevWeight_nonneg (s : ℝ) (k : ℤ) : 0 ≤ sobolevWeight s k :=
  (sobolevWeight_pos s k).le

@[simp] theorem sobolevWeight_zero_order (k : ℤ) : sobolevWeight 0 k = 1 := by
  rw [sobolevWeight_def, Real.rpow_zero]

@[simp] theorem sobolevWeight_zero_freq (s : ℝ) : sobolevWeight s 0 = 1 := by
  simp [sobolevWeight_def]

@[simp] theorem sobolevWeight_neg_freq (s : ℝ) (k : ℤ) :
    sobolevWeight s (-k) = sobolevWeight s k := by simp [sobolevWeight_def]

theorem sobolevWeight_add (s t : ℝ) (k : ℤ) :
    sobolevWeight (s + t) k = sobolevWeight s k * sobolevWeight t k := by
  simp only [sobolevWeight_def]; exact Real.rpow_add (one_add_sq_pos k) s t

theorem sobolevWeight_neg (s : ℝ) (k : ℤ) :
    sobolevWeight (-s) k = (sobolevWeight s k)⁻¹ := by
  simp only [sobolevWeight_def]; exact Real.rpow_neg (one_add_sq_pos k).le s

theorem sobolevWeight_mono {s t : ℝ} (h : t ≤ s) (k : ℤ) :
    sobolevWeight t k ≤ sobolevWeight s k := by
  simp only [sobolevWeight_def]; exact Real.rpow_le_rpow_of_exponent_le (one_le_one_add_sq k) h

theorem one_le_sobolevWeight {s : ℝ} (hs : 0 ≤ s) (k : ℤ) : 1 ≤ sobolevWeight s k := by
  simpa using sobolevWeight_mono hs k

/-- Weighted Fourier-coefficient summability condition for `f : AddCircle T → ℂ` of Sobolev
order `s : ℝ` on `AddCircle T` (characterizing `H^s(AddCircle T)` for integrable functions). -/
def PeriodicSobolevMem {T : ℝ} [Fact (0 < T)] (s : ℝ) (f : AddCircle T → ℂ) : Prop :=
  Summable fun k : ℤ ↦ (1 + (k : ℝ) ^ 2) ^ s * ‖fourierCoeff f k‖ ^ 2

theorem periodicSobolevMem_def {T : ℝ} [Fact (0 < T)] (s : ℝ) (f : AddCircle T → ℂ) :
    PeriodicSobolevMem s f ↔
      Summable fun k : ℤ ↦ (1 + (k : ℝ) ^ 2) ^ s * ‖fourierCoeff f k‖ ^ 2 := by rfl

theorem periodicSobolevMem_iff {T : ℝ} [Fact (0 < T)] (s : ℝ) (f : AddCircle T → ℂ) :
    PeriodicSobolevMem s f ↔
      Summable fun k : ℤ ↦ sobolevWeight s k * ‖fourierCoeff f k‖ ^ 2 := by
  simp only [periodicSobolevMem_def, sobolevWeight_def]

theorem PeriodicSobolevMem.mono {T : ℝ} [Fact (0 < T)] {t s : ℝ} (hts : t ≤ s)
    {f : AddCircle T → ℂ} (hf : PeriodicSobolevMem s f) : PeriodicSobolevMem t f := by
  rw [periodicSobolevMem_iff] at hf ⊢
  exact hf.of_nonneg_of_le (fun k ↦ mul_nonneg (sobolevWeight_nonneg t k) (sq_nonneg _))
    fun k ↦ mul_le_mul_of_nonneg_right (sobolevWeight_mono hts k) (sq_nonneg _)

@[simp]
theorem periodicSobolevMem_zero {T : ℝ} [Fact (0 < T)] (s : ℝ) :
    PeriodicSobolevMem s (0 : AddCircle T → ℂ) := by
  rw [periodicSobolevMem_def]
  have hzero : (fun k : ℤ ↦ (1 + (k : ℝ) ^ 2) ^ s *
      ‖fourierCoeff (0 : AddCircle T → ℂ) k‖ ^ 2) = 0 := by ext k; simp [fourierCoeff]
  rw [hzero]; exact summable_zero

theorem periodicSobolevMem_const {T : ℝ} [Fact (0 < T)] (s : ℝ) (c : ℂ) :
    PeriodicSobolevMem s (fun _ : AddCircle T ↦ c) := by
  rw [periodicSobolevMem_def]
  have hterm : (fun k : ℤ ↦ (1 + (k : ℝ) ^ 2) ^ s *
      ‖fourierCoeff (fun _ : AddCircle T ↦ c) k‖ ^ 2) =
      fun k : ℤ ↦ if k = 0 then ‖c‖ ^ 2 else 0 := by
    ext k; by_cases hk : k = 0 <;> simp [fourierCoeff_const, hk]
  rw [hterm]; exact (hasSum_ite_eq (0 : ℤ) (‖c‖ ^ 2)).summable

theorem periodicSobolevMem_fourier {T : ℝ} [Fact (0 < T)] (s : ℝ) (n : ℤ) :
    PeriodicSobolevMem s (fourier (T := T) n) := by
  rw [periodicSobolevMem_def]
  have hterm : (fun k : ℤ ↦ (1 + (k : ℝ) ^ 2) ^ s *
      ‖fourierCoeff (fourier (T := T) n) k‖ ^ 2) =
      fun k : ℤ ↦ if k = n then (1 + (n : ℝ) ^ 2) ^ s else 0 := by
    ext k; by_cases hk : k = n <;> simp [fourierCoeff_fourier, hk]
  rw [hterm]; exact (hasSum_ite_eq n ((1 + (n : ℝ) ^ 2) ^ s)).summable

theorem PeriodicSobolevMem.add {T : ℝ} [Fact (0 < T)] {s : ℝ} {f g : AddCircle T → ℂ}
    (hf_int : Integrable f haarAddCircle) (hg_int : Integrable g haarAddCircle)
    (hf : PeriodicSobolevMem s f) (hg : PeriodicSobolevMem s g) :
    PeriodicSobolevMem s (f + g) := by
  rw [periodicSobolevMem_iff] at hf hg ⊢
  refine ((hf.add hg).mul_left 2).of_nonneg_of_le
    (fun k ↦ mul_nonneg (sobolevWeight_nonneg s k) (sq_nonneg _)) fun k ↦ ?_
  have hadd : fourierCoeff (f + g) k = fourierCoeff f k + fourierCoeff g k := by
    rw [fourierCoeff.add hf_int hg_int, Pi.add_apply]
  rw [hadd]
  have htri := norm_add_le (fourierCoeff f k) (fourierCoeff g k)
  have hsq : ‖fourierCoeff f k + fourierCoeff g k‖ ^ 2 ≤
      2 * (‖fourierCoeff f k‖ ^ 2 + ‖fourierCoeff g k‖ ^ 2) := by
    nlinarith [sq_nonneg (‖fourierCoeff f k‖ - ‖fourierCoeff g k‖),
      norm_nonneg (fourierCoeff f k + fourierCoeff g k)]
  nlinarith [sobolevWeight_nonneg s k]

theorem PeriodicSobolevMem.const_mul {T : ℝ} [Fact (0 < T)] {s : ℝ} (c : ℂ)
    {f : AddCircle T → ℂ} (hf : PeriodicSobolevMem s f) :
    PeriodicSobolevMem s (fun x ↦ c * f x) := by
  rw [periodicSobolevMem_def] at hf ⊢
  simpa [fourierCoeff.const_mul, mul_pow, mul_left_comm, mul_assoc] using hf.mul_left (‖c‖ ^ 2)

theorem PeriodicSobolevMem.comp_neg {T : ℝ} [Fact (0 < T)] {s : ℝ} {f : AddCircle T → ℂ}
    (hf : PeriodicSobolevMem s f) : PeriodicSobolevMem s (fun x ↦ f (-x)) := by
  rw [periodicSobolevMem_iff] at hf ⊢
  have hcomp : Summable fun k : ℤ ↦ sobolevWeight s (-k) * ‖fourierCoeff f (-k)‖ ^ 2 :=
    hf.comp_injective neg_injective
  simpa [TauCeti.fourierCoeff_comp_neg] using hcomp

theorem PeriodicSobolevMem.congr_ae {T : ℝ} [Fact (0 < T)] {s : ℝ} {f g : AddCircle T → ℂ}
    (h : f =ᵐ[haarAddCircle] g) (hf : PeriodicSobolevMem s f) : PeriodicSobolevMem s g := by
  simpa [periodicSobolevMem_def, fourierCoeff_congr_ae h] using hf

/-- The squared periodic Sobolev `H^s(AddCircle T)` norm of `f`. -/
def periodicSobolevNormSq {T : ℝ} [Fact (0 < T)] (s : ℝ) (f : AddCircle T → ℂ) : ℝ :=
  ∑' k : ℤ, (1 + (k : ℝ) ^ 2) ^ s * ‖fourierCoeff f k‖ ^ 2

theorem periodicSobolevNormSq_def {T : ℝ} [Fact (0 < T)] (s : ℝ) (f : AddCircle T → ℂ) :
    periodicSobolevNormSq s f =
      ∑' k : ℤ, (1 + (k : ℝ) ^ 2) ^ s * ‖fourierCoeff f k‖ ^ 2 := by rfl

theorem periodicSobolevNormSq_nonneg {T : ℝ} [Fact (0 < T)] (s : ℝ) (f : AddCircle T → ℂ) :
    0 ≤ periodicSobolevNormSq s f :=
  tsum_nonneg fun k ↦ mul_nonneg (sobolevWeight_nonneg s k) (sq_nonneg _)

@[simp]
theorem periodicSobolevNormSq_zero {T : ℝ} [Fact (0 < T)] (s : ℝ) :
    periodicSobolevNormSq s (0 : AddCircle T → ℂ) = 0 := by
  simp [periodicSobolevNormSq_def, fourierCoeff]

theorem periodicSobolevNormSq_const {T : ℝ} [Fact (0 < T)] (s : ℝ) (c : ℂ) :
    periodicSobolevNormSq s (fun _ : AddCircle T ↦ c) = ‖c‖ ^ 2 := by
  rw [periodicSobolevNormSq_def]
  have hterm : (fun k : ℤ ↦ (1 + (k : ℝ) ^ 2) ^ s *
      ‖fourierCoeff (fun _ : AddCircle T ↦ c) k‖ ^ 2) =
      fun k : ℤ ↦ if k = 0 then ‖c‖ ^ 2 else 0 := by
    ext k; by_cases hk : k = 0 <;> simp [fourierCoeff_const, hk]
  rw [hterm, tsum_ite_eq]

theorem periodicSobolevNormSq_fourier {T : ℝ} [Fact (0 < T)] (s : ℝ) (n : ℤ) :
    periodicSobolevNormSq s (fourier (T := T) n) = (1 + (n : ℝ) ^ 2) ^ s := by
  rw [periodicSobolevNormSq_def]
  have hterm : (fun k : ℤ ↦ (1 + (k : ℝ) ^ 2) ^ s * ‖fourierCoeff (fourier (T := T) n) k‖ ^ 2) =
      fun k : ℤ ↦ if k = n then (1 + (n : ℝ) ^ 2) ^ s else 0 := by
    ext k; by_cases hk : k = n <;> simp [fourierCoeff_fourier, hk]
  rw [hterm, tsum_ite_eq]

theorem periodicSobolevNormSq_const_mul {T : ℝ} [Fact (0 < T)] (s : ℝ) (c : ℂ)
    (f : AddCircle T → ℂ) :
    periodicSobolevNormSq s (fun x ↦ c * f x) = ‖c‖ ^ 2 * periodicSobolevNormSq s f := by
  simp only [periodicSobolevNormSq_def, fourierCoeff.const_mul, norm_mul, mul_pow]
  rw [← tsum_mul_left]; exact tsum_congr fun k ↦ by ring

theorem periodicSobolevNormSq_comp_neg {T : ℝ} [Fact (0 < T)] (s : ℝ) (f : AddCircle T → ℂ) :
    periodicSobolevNormSq s (fun x ↦ f (-x)) = periodicSobolevNormSq s f := by
  simp only [periodicSobolevNormSq_def, TauCeti.fourierCoeff_comp_neg]
  rw [← Equiv.tsum_eq (Equiv.neg ℤ)]; exact tsum_congr fun k ↦ by simp

theorem periodicSobolevNormSq_mono {T : ℝ} [Fact (0 < T)] {t s : ℝ} (hts : t ≤ s)
    {f : AddCircle T → ℂ} (hf : PeriodicSobolevMem s f) :
    periodicSobolevNormSq t f ≤ periodicSobolevNormSq s f :=
  Summable.tsum_le_tsum
    (fun k ↦ mul_le_mul_of_nonneg_right (sobolevWeight_mono hts k) (sq_nonneg _))
    (hf.mono hts) hf

theorem periodicSobolevNormSq_zero_eq_integral {T : ℝ} [Fact (0 < T)]
    (f : Lp ℂ 2 (haarAddCircle (T := T))) :
    periodicSobolevNormSq 0 f = ∫ t : AddCircle T, ‖f t‖ ^ 2 ∂haarAddCircle := by
  rw [periodicSobolevNormSq_def, tsum_congr fun k ↦ by rw [Real.rpow_zero, one_mul]]
  exact tsum_sq_fourierCoeff f

theorem periodicSobolevNormSq_eq_zero_iff {T : ℝ} [Fact (0 < T)] {s : ℝ}
    (f : C(AddCircle T, ℂ)) (hf : PeriodicSobolevMem s f) :
    periodicSobolevNormSq s f = 0 ↔ f = 0 := by
  constructor
  · intro hzero
    refine ContinuousMap.eq_zero_of_forall_fourierCoeff_eq_zero f fun k ↦ ?_
    have hle := hf.le_tsum k fun j _ ↦ mul_nonneg (sobolevWeight_nonneg s j) (sq_nonneg _)
    rw [← periodicSobolevNormSq_def, hzero] at hle
    have hk := le_antisymm hle (mul_nonneg (sobolevWeight_nonneg s k) (sq_nonneg _))
    rcases mul_eq_zero.mp hk with h0 | h0
    · exact absurd h0 (sobolevWeight_pos s k).ne'
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
  · rintro rfl; exact periodicSobolevNormSq_zero s

theorem periodicSobolevNormSq_density_eq_measureFourierCoeff {T : ℝ} [Fact (0 < T)]
    (s : ℝ) {f : AddCircle T → ℝ} (hf : AEMeasurable f haarAddCircle)
    (hnonneg : ∀ x, 0 ≤ f x) :
    periodicSobolevNormSq s (fun x ↦ (f x : ℂ)) =
      ∑' k : ℤ, (1 + (k : ℝ) ^ 2) ^ s *
        ‖AddCircle.measureFourierCoeff
          (haarAddCircle.withDensity (fun x ↦ ENNReal.ofReal (f x))) k‖ ^ 2 := by
  simp only [periodicSobolevNormSq_def,
    AddCircle.measureFourierCoeff_haarAddCircle_ofReal hf hnonneg]

end WeightAndMembership

section ParsevalDerivEquiv

/-- The periodic `j`-th iterated derivative of `f : AddCircle T → ℂ`, defined via
`AddCircle.liftIco T 0` on the pullback of `f` to `ℝ`. -/
def periodicIterDeriv (T : ℝ) [Fact (0 < T)] (j : ℕ) (f : AddCircle T → ℂ) :
    AddCircle T → ℂ :=
  AddCircle.liftIco T 0 (iteratedDeriv j fun x : ℝ ↦ f (x : AddCircle T))

private theorem periodic_coe_fun (T : ℝ) (f : AddCircle T → ℂ) :
    Function.Periodic (fun x : ℝ ↦ f (x : AddCircle T)) T := fun x ↦ by
  dsimp only; rw [AddCircle.coe_add_period]

private theorem periodic_deriv_of_periodic {T : ℝ} {g : ℝ → ℂ} (hg : Function.Periodic g T) :
    Function.Periodic (deriv g) T := fun x ↦ by
  have hshift : (fun y : ℝ ↦ g (y + T)) = g := funext hg
  rw [← deriv_comp_add_const g T x, hshift]

private theorem periodic_iteratedDeriv {T : ℝ} {g : ℝ → ℂ} (hg : Function.Periodic g T) :
    ∀ j : ℕ, Function.Periodic (iteratedDeriv j g) T
  | 0 => by simpa [iteratedDeriv_zero] using hg
  | j + 1 => by
      simpa [iteratedDeriv_succ] using periodic_deriv_of_periodic (periodic_iteratedDeriv hg j)

private theorem liftIco_coe_of_periodic {T : ℝ} [hT : Fact (0 < T)] {h : ℝ → ℂ}
    (hh : Function.Periodic h T) (x : ℝ) : AddCircle.liftIco T 0 h (x : AddCircle T) = h x := by
  let k : ℤ := ⌊x / T⌋
  let y : ℝ := x - (k : ℝ) * T
  have hTpos : 0 < T := hT.out
  have hy0 : 0 ≤ y := by
    have := mul_le_mul_of_nonneg_right (Int.floor_le (x / T)) hTpos.le
    rw [div_mul_cancel₀ _ hTpos.ne'] at this; dsimp [y]; linarith
  have hyT : y < 0 + T := by
    have := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (x / T)) hTpos
    rw [div_mul_cancel₀ _ hTpos.ne'] at this; dsimp [y]; linarith
  have hper_coe : Function.Periodic (fun z : ℝ ↦ (z : AddCircle T)) T := AddCircle.coe_add_period T
  have hcoe : (x : AddCircle T) = (y : AddCircle T) := by
    rw [show x = y + (k : ℝ) * T by dsimp [y]; ring]; exact hper_coe.int_mul k y
  rw [hcoe, AddCircle.liftIco_coe_apply ⟨hy0, hyT⟩]
  have hper := hh.int_mul k y
  rw [show y + (k : ℝ) * T = x by dsimp [y]; ring] at hper
  exact hper.symm

theorem periodicIterDeriv_coe {T : ℝ} [Fact (0 < T)] (j : ℕ) (f : AddCircle T → ℂ) (x : ℝ) :
    periodicIterDeriv T j f (x : AddCircle T) =
      iteratedDeriv j (fun y : ℝ ↦ f (y : AddCircle T)) x := by
  rw [periodicIterDeriv]
  exact liftIco_coe_of_periodic (periodic_iteratedDeriv (periodic_coe_fun T f) j) x

theorem periodicIterDeriv_zero {T : ℝ} [Fact (0 < T)] (f : AddCircle T → ℂ) :
    periodicIterDeriv T 0 f = f := by
  ext x; obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [periodicIterDeriv_coe, iteratedDeriv_zero]

private theorem fourierCoeff_eq_fourierCoeffOn_coe {T : ℝ} [hT : Fact (0 < T)]
    (f : AddCircle T → ℂ) (k : ℤ) :
    fourierCoeff f k =
      fourierCoeffOn (lt_add_of_pos_right 0 hT.out) (fun x : ℝ ↦ f (x : AddCircle T)) k := by
  have hlift : AddCircle.liftIco T 0 (fun x : ℝ ↦ f (x : AddCircle T)) = f := by
    ext x; obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact liftIco_coe_of_periodic (periodic_coe_fun T f) y
  have h := fourierCoeff_liftIco_eq (T := T) (a := 0) (fun x : ℝ ↦ f (x : AddCircle T)) k
  rwa [hlift] at h

theorem fourierCoeff_periodicIterDeriv_one {T : ℝ} [hT : Fact (0 < T)]
    {f : AddCircle T → ℂ} (hf : ContDiff ℝ 1 (fun x : ℝ ↦ f (x : AddCircle T))) (k : ℤ) :
    fourierCoeff (periodicIterDeriv T 1 f) k =
      (2 * Real.pi * Complex.I * k / T) * fourierCoeff f k := by
  let g : ℝ → ℂ := fun x ↦ f (x : AddCircle T)
  have hg_per : Function.Periodic g T := periodic_coe_fun T f
  have hg_diff : Differentiable ℝ g := hf.differentiable (by simp)
  have hg_int : IntervalIntegrable (deriv g) volume 0 T :=
    (hf.continuous_deriv (by simp)).intervalIntegrable 0 T
  have h0T : (0 : ℝ) < 0 + T := lt_add_of_pos_right 0 hT.out
  have hcoeff_deriv :
      fourierCoeff (periodicIterDeriv T 1 f) k = fourierCoeffOn h0T (deriv g) k := by
    rw [periodicIterDeriv, iteratedDeriv_one]; exact fourierCoeff_liftIco_eq (deriv g) k
  rw [hcoeff_deriv, fourierCoeff_eq_fourierCoeffOn_coe f k]
  by_cases hk : k = 0
  · subst hk
    rw [fourierCoeffOn_eq_integral]
    simp only [Int.cast_zero, mul_zero, zero_div, zero_mul, neg_zero, fourier_zero, one_smul]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ (hg_diff x).hasDerivAt) (by simpa using hg_int), hg_per 0, sub_self, smul_zero]
  · have hby := fourierCoeffOn_of_hasDerivAt h0T hk
      (fun x _ ↦ (hg_diff x).hasDerivAt) (by simpa using hg_int)
    rw [hg_per 0, sub_self, mul_zero, zero_sub,
      show ((0 + T : ℝ) : ℂ) - ((0 : ℝ) : ℂ) = (T : ℂ) by simp] at hby
    have hTne : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.out.ne'
    have hden : (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) ≠ 0 := by
      simp [Real.pi_pos.ne', Complex.I_ne_zero, hk]
    have hmul : (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) * fourierCoeffOn h0T g k =
        -(T : ℂ) * fourierCoeffOn h0T (deriv g) k := by
      have hmul' := congrArg (fun z ↦ (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) * z) hby
      rw [← mul_assoc, mul_one_div_cancel hden, one_mul] at hmul'
      linear_combination hmul'
    dsimp only [g]
    rw [div_mul_eq_mul_div, eq_div_iff hTne]
    linear_combination hmul

private theorem contDiff_iteratedDeriv_one {g : ℝ → ℂ} {j : ℕ}
    (hg : ContDiff ℝ (j + 1) g) : ContDiff ℝ 1 (iteratedDeriv j g) := by
  induction j generalizing g with
  | zero => simpa [iteratedDeriv_zero] using hg
  | succ j ih =>
      rw [iteratedDeriv_succ']
      exact ih (contDiff_succ_iff_deriv.mp (by simpa [Nat.cast_add] using hg)).2.2

theorem fourierCoeff_periodicIterDeriv_succ {T : ℝ} [Fact (0 < T)] {m j : ℕ}
    {f : AddCircle T → ℂ} (hf : ContDiff ℝ m (fun x : ℝ ↦ f (x : AddCircle T)))
    (hj : j + 1 ≤ m) (k : ℤ) :
    fourierCoeff (periodicIterDeriv T (j + 1) f) k =
      (2 * Real.pi * Complex.I * k / T) * fourierCoeff (periodicIterDeriv T j f) k := by
  have hj_le : ((j + 1 : ℕ) : WithTop ℕ∞) ≤ m := WithTop.coe_le_coe.mpr (Nat.cast_le.mpr hj)
  have hcd_j : ContDiff ℝ 1 (fun x : ℝ ↦ periodicIterDeriv T j f (x : AddCircle T)) := by
    rw [funext (periodicIterDeriv_coe j f)]
    exact contDiff_iteratedDeriv_one (by simpa [Nat.cast_add] using hf.of_le hj_le)
  have h1 : periodicIterDeriv T 1 (periodicIterDeriv T j f) = periodicIterDeriv T (j + 1) f := by
    ext x; obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [periodicIterDeriv_coe, periodicIterDeriv_coe, iteratedDeriv_one,
      funext (periodicIterDeriv_coe j f), iteratedDeriv_succ]
  rw [← h1]
  exact fourierCoeff_periodicIterDeriv_one hcd_j k

theorem fourierCoeff_periodicIterDeriv {T : ℝ} [Fact (0 < T)] {m j : ℕ}
    {f : AddCircle T → ℂ} (hf : ContDiff ℝ m (fun x : ℝ ↦ f (x : AddCircle T)))
    (hj : j ≤ m) (k : ℤ) :
    fourierCoeff (periodicIterDeriv T j f) k =
      (2 * Real.pi * Complex.I * k / T) ^ j * fourierCoeff f k := by
  induction j with
  | zero => simp [periodicIterDeriv_zero]
  | succ j ih => rw [fourierCoeff_periodicIterDeriv_succ hf hj k, ih (Nat.le_of_succ_le hj)]; ring

private theorem continuous_periodicIterDeriv {T : ℝ} [Fact (0 < T)] {m j : ℕ}
    {f : AddCircle T → ℂ} (hf : ContDiff ℝ m (fun x : ℝ ↦ f (x : AddCircle T)))
    (hj : j ≤ m) :
    Continuous (periodicIterDeriv T j f) := by
  refine (isQuotientMap_quotient_mk' :
    Topology.IsQuotientMap (QuotientAddGroup.mk : ℝ → AddCircle T)).continuous_iff.mpr ?_
  change Continuous (fun x : ℝ ↦ periodicIterDeriv T j f (x : AddCircle T))
  rw [funext (periodicIterDeriv_coe j f)]
  exact hf.continuous_iteratedDeriv j (by exact_mod_cast hj)

private theorem tsum_sq_fourierCoeff_of_continuous {T : ℝ} [Fact (0 < T)]
    {h : AddCircle T → ℂ} (hh : Continuous h) :
    HasSum (fun k : ℤ ↦ ‖fourierCoeff h k‖ ^ 2)
      (∫ t : AddCircle T, ‖h t‖ ^ 2 ∂haarAddCircle) := by
  let hC : C(AddCircle T, ℂ) := ⟨h, hh⟩
  let hLp : Lp ℂ 2 (haarAddCircle (T := T)) := ContinuousMap.toLp 2 haarAddCircle ℂ hC
  have hcoe : (hLp : AddCircle T → ℂ) =ᵐ[haarAddCircle] h :=
    ContinuousMap.coeFn_toAEEqFun haarAddCircle hC
  have hcoeff : ∀ k : ℤ, fourierCoeff (hLp : AddCircle T → ℂ) k = fourierCoeff h k :=
    fun k ↦ congrFun (fourierCoeff_congr_ae hcoe) k
  have hint : ∫ t : AddCircle T, ‖(hLp : AddCircle T → ℂ) t‖ ^ 2 ∂haarAddCircle =
      ∫ t : AddCircle T, ‖h t‖ ^ 2 ∂haarAddCircle := by
    refine integral_congr_ae ?_; filter_upwards [hcoe] with t ht; rw [ht]
  simpa only [hcoeff, hint] using hasSum_sq_fourierCoeff hLp

private theorem norm_sq_fourierCoeff_periodicIterDeriv {T : ℝ} [Fact (0 < T)] {m j : ℕ}
    {f : AddCircle T → ℂ} (hf : ContDiff ℝ m (fun x : ℝ ↦ f (x : AddCircle T)))
    (hj : j ≤ m) (k : ℤ) :
    ‖fourierCoeff (periodicIterDeriv T j f) k‖ ^ 2 =
      ((2 * Real.pi / T) ^ 2 * (k : ℝ) ^ 2) ^ j * ‖fourierCoeff f k‖ ^ 2 := by
  rw [fourierCoeff_periodicIterDeriv hf hj k, norm_mul, norm_pow, mul_pow]
  congr 1
  have hTpos : 0 < T := Fact.out
  have hnorm : ‖2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (T : ℂ)‖ =
      (2 * Real.pi / T) * |(k : ℝ)| := by
    rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_ofNat,
      Complex.norm_real, Complex.norm_real, Complex.norm_intCast,
      Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg hTpos.le]
    ring
  rw [hnorm, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm j 2, pow_mul, pow_mul, sq_abs,
    mul_pow]

theorem periodicSobolevMem_of_contDiff {T : ℝ} [Fact (0 < T)] {m : ℕ}
    {f : AddCircle T → ℂ} (hf : ContDiff ℝ m (fun x : ℝ ↦ f (x : AddCircle T))) :
    PeriodicSobolevMem (m : ℝ) f := by
  rw [periodicSobolevMem_def]
  have hf0 : Summable (fun k : ℤ ↦ ‖fourierCoeff f k‖ ^ 2) :=
    (tsum_sq_fourierCoeff_of_continuous
      (by simpa [periodicIterDeriv_zero] using
        continuous_periodicIterDeriv hf (Nat.zero_le m))).summable
  have hfm : Summable (fun k : ℤ ↦ ‖fourierCoeff (periodicIterDeriv T m f) k‖ ^ 2) :=
    (tsum_sq_fourierCoeff_of_continuous (continuous_periodicIterDeriv hf le_rfl)).summable
  let ω : ℝ := 2 * Real.pi / T
  have hω : 0 < ω := by have hTpos : 0 < T := Fact.out; positivity
  let C : ℝ := (2 : ℝ) ^ m * max 1 (ω⁻¹ ^ (2 * m))
  refine ((hf0.add hfm).mul_left C).of_nonneg_of_le
    (fun k ↦ mul_nonneg (Real.rpow_nonneg (one_add_sq_pos k).le _) (sq_nonneg _)) fun k ↦ ?_
  rw [Real.rpow_natCast, norm_sq_fourierCoeff_periodicIterDeriv hf le_rfl k]
  have hpoly := one_add_pow_le_two_pow (sq_nonneg (k : ℝ)) m
  have hscale : 1 + ((k : ℝ) ^ 2) ^ m ≤
      max 1 (ω⁻¹ ^ (2 * m)) * (1 + (ω ^ 2 * (k : ℝ) ^ 2) ^ m) := by
    have h1 : (1 : ℝ) ≤ max 1 (ω⁻¹ ^ (2 * m)) := le_max_left _ _
    have h2 : ((k : ℝ) ^ 2) ^ m = ω⁻¹ ^ (2 * m) * (ω ^ 2 * (k : ℝ) ^ 2) ^ m := by
      rw [mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hω.ne', one_pow,
        one_mul]
    have h3 : ((k : ℝ) ^ 2) ^ m ≤ max 1 (ω⁻¹ ^ (2 * m)) * (ω ^ 2 * (k : ℝ) ^ 2) ^ m := by
      rw [h2]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    linarith
  have hmul : (1 + (k : ℝ) ^ 2) ^ m ≤ C * (1 + (ω ^ 2 * (k : ℝ) ^ 2) ^ m) := by
    simpa [C, mul_assoc] using hpoly.trans (mul_le_mul_of_nonneg_left hscale (by positivity))
  nlinarith [mul_le_mul_of_nonneg_right hmul (sq_nonneg ‖fourierCoeff f k‖)]

theorem periodicSobolevMem_of_isSmooth {T : ℝ} [Fact (0 < T)] {f : AddCircle T → ℝ}
    (hf : AddCircle.IsSmooth f) (m : ℕ) :
    PeriodicSobolevMem (m : ℝ) (fun x ↦ (f x : ℂ)) := by
  rw [AddCircle.isSmooth_def] at hf
  have hcomplex : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ (f (x : AddCircle T) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hf
  exact periodicSobolevMem_of_contDiff (hcomplex.of_le (WithTop.coe_le_coe.mpr le_top))

private theorem hasSum_sq_fourierCoeff_periodicIterDeriv {T : ℝ} [Fact (0 < T)] {m j : ℕ}
    {f : AddCircle T → ℂ} (hf : ContDiff ℝ m (fun x : ℝ ↦ f (x : AddCircle T)))
    (hj : j ≤ m) :
    HasSum (fun k : ℤ ↦ ‖fourierCoeff (periodicIterDeriv T j f) k‖ ^ 2)
      (∫ t : AddCircle T, ‖periodicIterDeriv T j f t‖ ^ 2 ∂AddCircle.haarAddCircle) :=
  tsum_sq_fourierCoeff_of_continuous (continuous_periodicIterDeriv hf hj)

private theorem integral_norm_sq_periodicIterDeriv_eq_tsum {T : ℝ} [Fact (0 < T)] {m j : ℕ}
    {f : AddCircle T → ℂ} (hf : ContDiff ℝ m (fun x : ℝ ↦ f (x : AddCircle T)))
    (hj : j ≤ m) :
    ∫ t : AddCircle T, ‖periodicIterDeriv T j f t‖ ^ 2 ∂AddCircle.haarAddCircle =
      ∑' k : ℤ, ((2 * Real.pi / T) ^ 2 * (k : ℝ) ^ 2) ^ j * ‖fourierCoeff f k‖ ^ 2 := by
  rw [← (hasSum_sq_fourierCoeff_periodicIterDeriv hf hj).tsum_eq]
  exact tsum_congr fun k ↦ norm_sq_fourierCoeff_periodicIterDeriv hf hj k

private theorem summable_scaled_fourierCoeff_sq {T : ℝ} [Fact (0 < T)] {m j : ℕ}
    {f : AddCircle T → ℂ} (hf : ContDiff ℝ m (fun x : ℝ ↦ f (x : AddCircle T)))
    (hj : j ≤ m) :
    Summable fun k : ℤ ↦ ((2 * Real.pi / T) ^ 2 * (k : ℝ) ^ 2) ^ j * ‖fourierCoeff f k‖ ^ 2 := by
  have hs := (hasSum_sq_fourierCoeff_periodicIterDeriv hf hj).summable
  exact hs.congr fun k ↦ norm_sq_fourierCoeff_periodicIterDeriv hf hj k

private theorem one_add_sq_pow_eq_sum_choose (k : ℤ) (m : ℕ) :
    (1 + (k : ℝ) ^ 2) ^ m =
      ∑ j ∈ Finset.range (m + 1), ((k : ℝ) ^ 2) ^ j * (m.choose j : ℝ) := by
  rw [add_comm, add_pow]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [one_pow, mul_one]

section TwoPiIdentities

local instance instFactTwoPi_PeriodicSobolevBridge : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem periodicSobolevNormSq_two_pi_eq_sum_choose_integral (m : ℕ)
    {f : AddCircle (2 * Real.pi) → ℂ}
    (hf : ContDiff ℝ m (fun x : ℝ ↦ f (x : AddCircle (2 * Real.pi)))) :
    periodicSobolevNormSq (m : ℝ) f =
      ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) *
        ∫ t : AddCircle (2 * Real.pi),
          ‖periodicIterDeriv (2 * Real.pi) j f t‖ ^ 2 ∂AddCircle.haarAddCircle := by
  have hω : 2 * Real.pi / (2 * Real.pi) = 1 := div_self (by positivity)
  have htsum_j : ∀ j ∈ Finset.range (m + 1),
      (m.choose j : ℝ) * ∫ t : AddCircle (2 * Real.pi),
          ‖periodicIterDeriv (2 * Real.pi) j f t‖ ^ 2 ∂AddCircle.haarAddCircle =
        ∑' k : ℤ, (m.choose j : ℝ) * (((k : ℝ) ^ 2) ^ j * ‖fourierCoeff f k‖ ^ 2) := fun j hj ↦ by
    rw [integral_norm_sq_periodicIterDeriv_eq_tsum hf (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
    simp only [hω, one_pow, one_mul]
    rw [tsum_mul_left]
  have hsummable_j : ∀ j ∈ Finset.range (m + 1),
      Summable (fun k : ℤ ↦ (m.choose j : ℝ) * (((k : ℝ) ^ 2) ^ j * ‖fourierCoeff f k‖ ^ 2)) :=
    fun j hj ↦ by
      have hs := summable_scaled_fourierCoeff_sq hf (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      simp only [hω, one_pow, one_mul] at hs
      exact hs.mul_left (m.choose j : ℝ)
  rw [Finset.sum_congr rfl htsum_j, ← Summable.tsum_finsetSum hsummable_j,
    periodicSobolevNormSq_def]
  refine tsum_congr fun k ↦ ?_
  rw [Real.rpow_natCast, one_add_sq_pow_eq_sum_choose k m, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

theorem periodicSobolevNormSq_two_pi_one_eq
    {f : AddCircle (2 * Real.pi) → ℂ}
    (hf : ContDiff ℝ 1 (fun x : ℝ ↦ f (x : AddCircle (2 * Real.pi)))) :
    periodicSobolevNormSq 1 f =
      (∫ t : AddCircle (2 * Real.pi), ‖f t‖ ^ 2 ∂AddCircle.haarAddCircle) +
        ∫ t : AddCircle (2 * Real.pi),
          ‖periodicIterDeriv (2 * Real.pi) 1 f t‖ ^ 2 ∂AddCircle.haarAddCircle := by
  have h := periodicSobolevNormSq_two_pi_eq_sum_choose_integral 1 hf
  simpa [Finset.sum_range_succ, periodicIterDeriv_zero] using h

end TwoPiIdentities

theorem periodicSobolev_parseval_deriv_equiv {T : ℝ} [Fact (0 < T)] (m : ℕ)
    {f : AddCircle T → ℂ} (hf : ContDiff ℝ m (fun x : ℝ ↦ f (x : AddCircle T))) :
    (min 1 ((2 * Real.pi / T) ^ (2 * m)) / (2 : ℝ) ^ m) * periodicSobolevNormSq (m : ℝ) f ≤
      (∑ j ∈ Finset.range (m + 1),
        ∫ t : AddCircle T, ‖periodicIterDeriv T j f t‖ ^ 2 ∂AddCircle.haarAddCircle) ∧
    (∑ j ∈ Finset.range (m + 1),
      ∫ t : AddCircle T, ‖periodicIterDeriv T j f t‖ ^ 2 ∂AddCircle.haarAddCircle) ≤
      max 1 ((2 * Real.pi / T) ^ (2 * m)) * periodicSobolevNormSq (m : ℝ) f := by
  let ω : ℝ := 2 * Real.pi / T
  let c₁ : ℝ := min 1 (ω ^ (2 * m)) / (2 : ℝ) ^ m
  let c₂ : ℝ := max 1 (ω ^ (2 * m))
  change c₁ * periodicSobolevNormSq (m : ℝ) f ≤ _ ∧ _ ≤ c₂ * periodicSobolevNormSq (m : ℝ) f
  have hω_pos : 0 < ω := by have hTpos : 0 < T := Fact.out; positivity
  have hsummable_j : ∀ j ∈ Finset.range (m + 1),
      Summable (fun k : ℤ ↦ (ω ^ 2 * (k : ℝ) ^ 2) ^ j * ‖fourierCoeff f k‖ ^ 2) :=
    fun j hj ↦ summable_scaled_fourierCoeff_sq hf (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  have hsum_total :
      (∑ j ∈ Finset.range (m + 1),
        ∫ t : AddCircle T, ‖periodicIterDeriv T j f t‖ ^ 2 ∂AddCircle.haarAddCircle) =
      ∑' k : ℤ,
        (∑ j ∈ Finset.range (m + 1), (ω ^ 2 * (k : ℝ) ^ 2) ^ j) * ‖fourierCoeff f k‖ ^ 2 := by
    rw [Finset.sum_congr rfl fun j hj ↦ integral_norm_sq_periodicIterDeriv_eq_tsum hf
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), ← Summable.tsum_finsetSum hsummable_j]
    exact tsum_congr fun k ↦ by rw [Finset.sum_mul]
  have hmem_def : Summable (fun k : ℤ ↦ (1 + (k : ℝ) ^ 2) ^ m * ‖fourierCoeff f k‖ ^ 2) := by
    simpa only [periodicSobolevMem_def, Real.rpow_natCast] using periodicSobolevMem_of_contDiff hf
  have hsummable_rhs : Summable (fun k : ℤ ↦
      (∑ j ∈ Finset.range (m + 1), (ω ^ 2 * (k : ℝ) ^ 2) ^ j) * ‖fourierCoeff f k‖ ^ 2) := by
    simpa only [Finset.sum_mul] using summable_sum hsummable_j
  rw [hsum_total, periodicSobolevNormSq_def, ← tsum_mul_left, ← tsum_mul_left]
  simp_rw [Real.rpow_natCast]
  constructor
  · refine Summable.tsum_le_tsum (fun k ↦ ?_) (hmem_def.mul_left c₁) hsummable_rhs
    have hx : 0 ≤ (k : ℝ) ^ 2 := sq_nonneg (k : ℝ)
    have hc1_le : c₁ * (1 + (k : ℝ) ^ 2) ^ m ≤
        ∑ j ∈ Finset.range (m + 1), (ω ^ 2 * (k : ℝ) ^ 2) ^ j := by
      by_cases hm : m = 0
      · subst hm; dsimp [c₁]; norm_num
      · have hpair := Finset.add_le_sum (f := fun j ↦ (ω ^ 2 * (k : ℝ) ^ 2) ^ j)
          (fun j _ ↦ by positivity) (Finset.mem_range.mpr (Nat.succ_pos m))
          (Finset.mem_range.mpr (Nat.lt_succ_self m)) (Ne.symm hm)
        rw [pow_zero, mul_pow, ← pow_mul] at hpair
        have hmin1 : min 1 (ω ^ (2 * m)) ≤ 1 := min_le_left _ _
        have hm2 : min 1 (ω ^ (2 * m)) * ((k : ℝ) ^ 2) ^ m ≤
            ω ^ (2 * m) * ((k : ℝ) ^ 2) ^ m :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (pow_nonneg hx m)
        have hlow : min 1 (ω ^ (2 * m)) * (1 + ((k : ℝ) ^ 2) ^ m) ≤
            ∑ j ∈ Finset.range (m + 1), (ω ^ 2 * (k : ℝ) ^ 2) ^ j := by linarith
        have hdiv : c₁ * (1 + (k : ℝ) ^ 2) ^ m ≤
            min 1 (ω ^ (2 * m)) * (1 + ((k : ℝ) ^ 2) ^ m) := by
          dsimp [c₁]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          have hmin_nonneg : 0 ≤ min 1 (ω ^ (2 * m)) := le_min zero_le_one (by positivity)
          calc
            min 1 (ω ^ (2 * m)) * (1 + (k : ℝ) ^ 2) ^ m
                ≤ min 1 (ω ^ (2 * m)) * ((2 : ℝ) ^ m * (1 + ((k : ℝ) ^ 2) ^ m)) :=
              mul_le_mul_of_nonneg_left (one_add_pow_le_two_pow hx m) hmin_nonneg
            _ = min 1 (ω ^ (2 * m)) * (1 + ((k : ℝ) ^ 2) ^ m) * (2 : ℝ) ^ m := by ring
        exact hdiv.trans hlow
    nlinarith [mul_le_mul_of_nonneg_right hc1_le (sq_nonneg ‖fourierCoeff f k‖)]
  · refine Summable.tsum_le_tsum (fun k ↦ ?_) hsummable_rhs (hmem_def.mul_left c₂)
    have hx : 0 ≤ (k : ℝ) ^ 2 := sq_nonneg (k : ℝ)
    have hupper : ∑ j ∈ Finset.range (m + 1), (ω ^ 2 * (k : ℝ) ^ 2) ^ j ≤
        c₂ * (1 + (k : ℝ) ^ 2) ^ m := by
      rw [one_add_sq_pow_eq_sum_choose k m, Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hjle : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hchoose : (1 : ℝ) ≤ (m.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hjle
      have hωpow : (ω ^ 2) ^ j ≤ c₂ := by
        dsimp [c₂]
        by_cases hle1 : ω ^ 2 ≤ 1
        · exact (pow_le_one₀ (by positivity) hle1).trans (le_max_left _ _)
        · have hjm : (ω ^ 2) ^ j ≤ (ω ^ 2) ^ m := pow_le_pow_right₀ (le_of_not_ge hle1) hjle
          rw [← pow_mul ω 2 m] at hjm; exact hjm.trans (le_max_right _ _)
      rw [mul_pow]
      calc
        (ω ^ 2) ^ j * ((k : ℝ) ^ 2) ^ j ≤ c₂ * ((k : ℝ) ^ 2) ^ j :=
          mul_le_mul_of_nonneg_right hωpow (pow_nonneg hx j)
        _ ≤ c₂ * (((k : ℝ) ^ 2) ^ j * (m.choose j : ℝ)) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (pow_nonneg hx j) hchoose)
            (le_trans zero_le_one (le_max_left _ _))
    nlinarith [mul_le_mul_of_nonneg_right hupper (sq_nonneg ‖fourierCoeff f k‖)]

end ParsevalDerivEquiv

section MorreyEmbedding

theorem summable_sobolevWeight_neg {s : ℝ} (hs : 1 / 2 < s) :
    Summable fun k : ℤ ↦ (1 + (k : ℝ) ^ 2) ^ (-s) := by
  have hs2 : 1 < 2 * s := by linarith
  have hnat : Summable fun n : ℕ ↦ (1 + (n : ℝ) ^ 2) ^ (-s) := by
    rw [← summable_nat_add_iff 1]
    have hp : Summable fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ (2 * s))⁻¹ :=
      (Real.summable_nat_rpow_inv.mpr hs2).comp_injective Nat.succ_injective
    refine hp.of_nonneg_of_le (fun n ↦ Real.rpow_nonneg (by positivity) _) fun n ↦ ?_
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hle := Real.rpow_le_rpow_of_nonpos (by positivity)
      (by linarith : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 1 + ((n + 1 : ℕ) : ℝ) ^ 2) (by linarith : -s ≤ 0)
    refine hle.trans_eq ?_
    rw [← Real.rpow_two ((n + 1 : ℕ) : ℝ), ← Real.rpow_mul hn_pos.le,
      show (2 : ℝ) * -s = -(2 * s) by ring, Real.rpow_neg hn_pos.le]
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨hnat, by simpa [neg_sq] using hnat⟩

private theorem half_weight_mul (s : ℝ) (k : ℤ) (v : ℝ) :
    (1 + (k : ℝ) ^ 2) ^ (-s / 2) * ((1 + (k : ℝ) ^ 2) ^ (s / 2) * v) = v := by
  rw [← mul_assoc, ← Real.rpow_add (one_add_sq_pos k), show -s / 2 + s / 2 = 0 by ring,
    Real.rpow_zero, one_mul]

private theorem half_weight_sq (s : ℝ) (k : ℤ) :
    ((1 + (k : ℝ) ^ 2) ^ (s / 2)) ^ 2 = (1 + (k : ℝ) ^ 2) ^ s := by
  rw [← Real.rpow_two, ← Real.rpow_mul (one_add_sq_pos k).le]; ring_nf

theorem summable_norm_fourierCoeff_of_periodicSobolevMem {T : ℝ} [Fact (0 < T)] {s : ℝ}
    (hs : 1 / 2 < s) {f : AddCircle T → ℂ} (hf : PeriodicSobolevMem s f) :
    Summable fun k : ℤ ↦ ‖fourierCoeff f k‖ := by
  have hsum : Summable fun k : ℤ ↦
      ((1 + (k : ℝ) ^ 2) ^ (-s) + (1 + (k : ℝ) ^ 2) ^ s * ‖fourierCoeff f k‖ ^ 2) / 2 :=
    ((summable_sobolevWeight_neg hs).add hf).div_const 2
  refine hsum.of_nonneg_of_le (fun k ↦ norm_nonneg _) fun k ↦ ?_
  let a : ℝ := (1 + (k : ℝ) ^ 2) ^ (-s / 2)
  let b : ℝ := (1 + (k : ℝ) ^ 2) ^ (s / 2) * ‖fourierCoeff f k‖
  have hab : a * b = ‖fourierCoeff f k‖ := half_weight_mul s k _
  have ha2 : a ^ 2 = (1 + (k : ℝ) ^ 2) ^ (-s) := by
    simpa [a, neg_div] using half_weight_sq (-s) k
  have hb2 : b ^ 2 = (1 + (k : ℝ) ^ 2) ^ s * ‖fourierCoeff f k‖ ^ 2 := by
    dsimp [b]; rw [mul_pow, half_weight_sq s k]
  rw [← ha2, ← hb2, ← hab]; nlinarith [sq_nonneg (a - b)]

theorem tsum_norm_fourierCoeff_le {T : ℝ} [Fact (0 < T)] {s : ℝ} (hs : 1 / 2 < s)
    {f : AddCircle T → ℂ} (hf : PeriodicSobolevMem s f) :
    ∑' k : ℤ, ‖fourierCoeff f k‖ ≤
      Real.sqrt (∑' k : ℤ, (1 + (k : ℝ) ^ 2) ^ (-s)) *
        Real.sqrt (periodicSobolevNormSq s f) := by
  have hw := summable_sobolevWeight_neg hs
  have hnorm := summable_norm_fourierCoeff_of_periodicSobolevMem hs hf
  let a : ℤ → ℝ := fun k ↦ (1 + (k : ℝ) ^ 2) ^ (-s / 2)
  let b : ℤ → ℝ := fun k ↦ (1 + (k : ℝ) ^ 2) ^ (s / 2) * ‖fourierCoeff f k‖
  refine hnorm.tsum_le_of_sum_le fun S ↦ ?_
  have hab : ∀ k : ℤ, a k * b k = ‖fourierCoeff f k‖ := fun k ↦ half_weight_mul s k _
  have ha2 : ∀ k : ℤ, (a k) ^ 2 = (1 + (k : ℝ) ^ 2) ^ (-s) := fun k ↦ by
    simpa [a, neg_div] using half_weight_sq (-s) k
  have hb2 : ∀ k : ℤ, (b k) ^ 2 = (1 + (k : ℝ) ^ 2) ^ s * ‖fourierCoeff f k‖ ^ 2 := fun k ↦ by
    dsimp [b]; rw [mul_pow, half_weight_sq s k]
  have hfin := Finset.sum_mul_sq_le_sq_mul_sq S a b
  simp_rw [hab, ha2, hb2] at hfin
  have hs1 : ∑ k ∈ S, (1 + (k : ℝ) ^ 2) ^ (-s) ≤ ∑' k : ℤ, (1 + (k : ℝ) ^ 2) ^ (-s) :=
    hw.sum_le_tsum S (fun k _ ↦ Real.rpow_nonneg (one_add_sq_pos k).le _)
  have hs2 : ∑ k ∈ S, (1 + (k : ℝ) ^ 2) ^ s * ‖fourierCoeff f k‖ ^ 2 ≤
      periodicSobolevNormSq s f := by
    rw [periodicSobolevNormSq_def]
    exact hf.sum_le_tsum S (fun k _ ↦ mul_nonneg (sobolevWeight_nonneg s k) (sq_nonneg _))
  have hprod : (∑ k ∈ S, ‖fourierCoeff f k‖) ^ 2 ≤
      (∑' k : ℤ, (1 + (k : ℝ) ^ 2) ^ (-s)) * periodicSobolevNormSq s f :=
    hfin.trans (mul_le_mul hs1 hs2
      (Finset.sum_nonneg fun k _ ↦ mul_nonneg (sobolevWeight_nonneg s k) (sq_nonneg _))
      (tsum_nonneg fun k ↦ Real.rpow_nonneg (one_add_sq_pos k).le _))
  have hsqrt := Real.sqrt_le_sqrt hprod
  rw [Real.sqrt_sq (Finset.sum_nonneg fun k _ ↦ norm_nonneg _),
    Real.sqrt_mul (tsum_nonneg fun k ↦ Real.rpow_nonneg (one_add_sq_pos k).le _)] at hsqrt
  exact hsqrt

theorem hasSum_fourier_of_periodicSobolevMem {T : ℝ} [Fact (0 < T)] {s : ℝ}
    (hs : 1 / 2 < s) (f : C(AddCircle T, ℂ)) (hf : PeriodicSobolevMem s f) :
    HasSum (fun k : ℤ ↦ fourierCoeff (f : AddCircle T → ℂ) k • fourier (T := T) k) f :=
  hasSum_fourier_series_of_summable
    ((summable_norm_fourierCoeff_of_periodicSobolevMem hs hf).of_norm)

private theorem norm_fourier_eq_one {T : ℝ} (k : ℤ) (x : AddCircle T) :
    ‖fourier (T := T) k x‖ = 1 := by
  rw [fourier_apply]
  exact Circle.norm_coe _

theorem periodicSobolev_oneDim_morrey_sup_le {T : ℝ} [Fact (0 < T)] {s : ℝ}
    (hs : 1 / 2 < s) (f : C(AddCircle T, ℂ)) (hf : PeriodicSobolevMem s f)
    (x : AddCircle T) :
    ‖f x‖ ≤ Real.sqrt (∑' k : ℤ, (1 + (k : ℝ) ^ 2) ^ (-s)) *
      Real.sqrt (periodicSobolevNormSq s f) := by
  have hsum := has_pointwise_sum_fourier_series_of_summable
    ((summable_norm_fourierCoeff_of_periodicSobolevMem hs hf).of_norm) x
  have hnorm_sum : Summable (fun k : ℤ ↦ ‖fourierCoeff (f : AddCircle T → ℂ) k •
      fourier (T := T) k x‖) := by
    simpa only [norm_smul, norm_fourier_eq_one, mul_one] using
      summable_norm_fourierCoeff_of_periodicSobolevMem hs hf
  calc
    ‖f x‖ = ‖∑' k : ℤ, fourierCoeff (f : AddCircle T → ℂ) k • fourier (T := T) k x‖ := by
      rw [hsum.tsum_eq]
    _ ≤ ∑' k : ℤ, ‖fourierCoeff (f : AddCircle T → ℂ) k • fourier (T := T) k x‖ :=
      norm_tsum_le_tsum_norm hnorm_sum
    _ = ∑' k : ℤ, ‖fourierCoeff (f : AddCircle T → ℂ) k‖ :=
      tsum_congr fun k ↦ by rw [norm_smul, norm_fourier_eq_one, mul_one]
    _ ≤ Real.sqrt (∑' k : ℤ, (1 + (k : ℝ) ^ 2) ^ (-s)) *
        Real.sqrt (periodicSobolevNormSq s f) :=
      tsum_norm_fourierCoeff_le hs hf

theorem norm_le_of_periodicSobolevMem {T : ℝ} [Fact (0 < T)] {s : ℝ}
    (hs : 1 / 2 < s) (f : C(AddCircle T, ℂ)) (hf : PeriodicSobolevMem s f) :
    ‖f‖ ≤ Real.sqrt (∑' k : ℤ, (1 + (k : ℝ) ^ 2) ^ (-s)) *
      Real.sqrt (periodicSobolevNormSq s f) := by
  rw [ContinuousMap.norm_le _ (by positivity)]
  exact fun x ↦ periodicSobolev_oneDim_morrey_sup_le hs f hf x

end MorreyEmbedding

section AbelPoissonBridge

/-- The Poisson kernel on `AddCircle T` at radius `r : ℝ`. -/
def poissonKernel (T : ℝ) (r : ℝ) (x : AddCircle T) : ℂ :=
  ∑' k : ℤ, (r ^ k.natAbs : ℂ) * fourier k x

/-- The Abel–Poisson smoothed approximation of `f : AddCircle T → ℂ` at radius `r : ℝ`. -/
def abelPoissonSmooth (T : ℝ) [Fact (0 < T)] (r : ℝ) (f : AddCircle T → ℂ)
    (x : AddCircle T) : ℂ :=
  ∑' k : ℤ, (r ^ k.natAbs : ℂ) * fourierCoeff f k * fourier k x

private theorem summable_rpow_natAbs {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun k : ℤ ↦ ‖(r ^ k.natAbs : ℂ)‖ := by
  have hnat : Summable fun n : ℕ ↦ r ^ n := summable_geometric_of_lt_one hr0 hr1
  have hnorm : (fun k : ℤ ↦ ‖(r ^ k.natAbs : ℂ)‖) = fun k : ℤ ↦ r ^ k.natAbs := funext fun k ↦ by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0]
  rw [hnorm, summable_int_iff_summable_nat_and_neg]
  exact ⟨by simpa using hnat, by simpa using hnat⟩

private theorem tsum_rpow_fourier_aux {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {z : ℂ} (hz : ‖z‖ = 1) :
    ∑' n : ℕ, ((r : ℂ) * z) ^ (n + 1) = Fourier.eulerianPosKernel 0 ((r : ℂ) * z) := by
  have hrz : ‖(r : ℂ) * z‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, hz, mul_one]; exact hr1
  rw [← Fourier.tsum_ite_pos_natCast_pow_mul_pow 0 hrz]
  have hs0 : Summable fun k : ℕ ↦ if 0 < k then (k : ℂ) ^ 0 * ((r : ℂ) * z) ^ k else 0 :=
    ((Fourier.summable_natCast_pow_mul_pow 0 hrz).indicator {k : ℕ | 0 < k}).congr fun k ↦ by
      by_cases hk : 0 < k <;> simp [hk]
  rw [hs0.tsum_eq_zero_add]
  simp only [lt_self_iff_false, ↓reduceIte, zero_add, Nat.succ_pos, pow_zero, one_mul]

private theorem fourier_int_pow_one {T : ℝ} (x : AddCircle T) (n : ℕ) :
    (fourier (T := T) 1 x) ^ n = fourier (T := T) (n : ℤ) x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, Nat.cast_succ, fourier_add]

private theorem fourier_int_pow_neg_one {T : ℝ} (x : AddCircle T) (n : ℕ) :
    (fourier (T := T) (-1) x) ^ n = fourier (T := T) (-(n : ℤ)) x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, Nat.cast_succ, neg_add, fourier_add]

theorem poissonKernel_eq_eulerianPosKernel (T : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (x : AddCircle T) :
    poissonKernel T r x =
      1 + Fourier.eulerianPosKernel 0 ((r : ℂ) * fourier 1 x) +
        Fourier.eulerianPosKernel 0 ((r : ℂ) * fourier (-1) x) := by
  have hs_int : Summable fun k : ℤ ↦ (r ^ k.natAbs : ℂ) * fourier (T := T) k x :=
    .of_norm (by simpa [norm_mul, norm_fourier_eq_one] using summable_rpow_natAbs hr0 hr1)
  have hs_pos : Summable fun n : ℕ ↦
      (r ^ ((n : ℤ) + 1).natAbs : ℂ) * fourier (T := T) ((n : ℤ) + 1) x :=
    hs_int.comp_injective fun _ _ h ↦ by omega
  have hs_neg : Summable fun n : ℕ ↦
      (r ^ (-((n : ℤ) + 1)).natAbs : ℂ) * fourier (T := T) (-((n : ℤ) + 1)) x :=
    hs_int.comp_injective fun _ _ h ↦ by omega
  rw [poissonKernel, tsum_of_add_one_of_neg_add_one
      (f := fun k : ℤ ↦ (r ^ k.natAbs : ℂ) * fourier k x) hs_pos hs_neg]
  have hp : (∑' n : ℕ, (r ^ ((n : ℤ) + 1).natAbs : ℂ) * fourier (T := T) ((n : ℤ) + 1) x) =
      Fourier.eulerianPosKernel 0 ((r : ℂ) * fourier 1 x) := by
    rw [← tsum_rpow_fourier_aux hr0 hr1 (norm_fourier_eq_one 1 x)]
    refine tsum_congr fun n ↦ ?_
    have hnat : ((n : ℤ) + 1).natAbs = n + 1 := by omega
    rw [hnat, mul_pow ((r : ℂ)) (fourier (T := T) 1 x) (n + 1),
      fourier_int_pow_one, Nat.cast_add, Nat.cast_one]
  have hn : (∑' n : ℕ, (r ^ (-((n : ℤ) + 1)).natAbs : ℂ) *
        fourier (T := T) (-((n : ℤ) + 1)) x) =
      Fourier.eulerianPosKernel 0 ((r : ℂ) * fourier (-1) x) := by
    rw [← tsum_rpow_fourier_aux hr0 hr1 (norm_fourier_eq_one (-1) x)]
    refine tsum_congr fun n ↦ ?_
    have hnat : (-((n : ℤ) + 1)).natAbs = n + 1 := by omega
    rw [hnat, mul_pow ((r : ℂ)) (fourier (T := T) (-1) x) (n + 1),
      fourier_int_pow_neg_one, Nat.cast_add, Nat.cast_one, neg_add]
  rw [hp, hn]
  simp only [Int.natAbs_zero, pow_zero, fourier_zero, mul_one]
  ring

theorem poissonKernel_eq_real_ratio (T : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (x : AddCircle T) :
    poissonKernel T r x =
      (((1 - r ^ 2) / ‖(1 : ℂ) - (r : ℂ) * fourier 1 x‖ ^ 2 : ℝ) : ℂ) := by
  rw [poissonKernel_eq_eulerianPosKernel T hr0 hr1 x,
    Fourier.eulerianPosKernel_zero, Fourier.eulerianPosKernel_zero]
  set w : ℂ := fourier (T := T) 1 x
  have hw_conj : fourier (T := T) (-1) x = conj w := by
    simpa [w] using (fourier_neg (T := T) (n := 1) (x := x))
  have hw_norm : ‖w‖ = 1 := norm_fourier_eq_one 1 x
  have hw_mul : w * conj w = 1 := by rw [Complex.mul_conj', hw_norm]; simp
  have hden1 : (1 : ℂ) - (r : ℂ) * w ≠ 0 := by
    intro h
    have hn : ‖(r : ℂ) * w‖ = 1 := by rw [(sub_eq_zero.mp h).symm]; simp
    rw [norm_mul, hw_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg hr0] at hn; linarith
  have hden2 : (1 : ℂ) - (r : ℂ) * conj w ≠ 0 := by
    intro h
    have hn : ‖(r : ℂ) * conj w‖ = 1 := by rw [(sub_eq_zero.mp h).symm]; simp
    rw [norm_mul, Complex.norm_conj, hw_norm, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr0] at hn; linarith
  have hsq : ((‖(1 : ℂ) - (r : ℂ) * w‖ ^ 2 : ℝ) : ℂ) =
      ((1 : ℂ) - (r : ℂ) * w) * ((1 : ℂ) - (r : ℂ) * conj w) := by
    have hmc := (Complex.mul_conj' ((1 : ℂ) - (r : ℂ) * w)).symm
    simpa [map_sub, map_one, map_mul, Complex.conj_ofReal] using hmc
  rw [hw_conj, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow, hsq]
  have hnum : (1 - (r : ℂ) * w) * (1 - (r : ℂ) * conj w) + (r : ℂ) * w * (1 - (r : ℂ) * conj w) +
      (r : ℂ) * conj w * (1 - (r : ℂ) * w) = 1 - (r : ℂ) ^ 2 := by
    linear_combination -(r : ℂ) ^ 2 * hw_mul
  field_simp [hden1, hden2]
  linear_combination hnum

theorem poissonKernel_im_eq_zero (T : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (x : AddCircle T) :
    (poissonKernel T r x).im = 0 := by
  rw [poissonKernel_eq_real_ratio T hr0 hr1 x, Complex.ofReal_im]

theorem poissonKernel_re_pos (T : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (x : AddCircle T) :
    0 < (poissonKernel T r x).re := by
  rw [poissonKernel_eq_real_ratio T hr0 hr1 x, Complex.ofReal_re]
  have hnum : 0 < 1 - r ^ 2 := by nlinarith
  have hden : 0 < ‖(1 : ℂ) - (r : ℂ) * fourier 1 x‖ := by
    have hnorm : ‖(r : ℂ) * fourier (T := T) 1 x‖ = r := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, norm_fourier_eq_one, mul_one]
    have htri := norm_sub_norm_le (1 : ℂ) ((r : ℂ) * fourier (T := T) 1 x)
    rw [norm_one, hnorm] at htri; linarith
  exact div_pos hnum (pow_pos hden 2)

theorem fourierCoeff_poissonKernel {T : ℝ} [Fact (0 < T)] {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (k : ℤ) :
    fourierCoeff (poissonKernel T r) k = (r ^ k.natAbs : ℂ) := by
  have heq : poissonKernel T r =
    fun x : AddCircle T ↦ ∑' j : ℤ, fourier j x • (r ^ j.natAbs : ℂ) := by
    ext x; simp only [poissonKernel, smul_eq_mul, mul_comm]
  rw [heq, fourierCoeff_tsum_fourier_smul (summable_rpow_natAbs hr0 hr1)]

private theorem norm_fourierCoeff_le_integral_norm {T : ℝ} [Fact (0 < T)]
    (f : AddCircle T → ℂ) (k : ℤ) :
    ‖fourierCoeff f k‖ ≤ ∫ t : AddCircle T, ‖f t‖ ∂haarAddCircle := by
  by_cases hf : Integrable f haarAddCircle
  · calc
      ‖fourierCoeff f k‖ = ‖∫ t : AddCircle T, fourier (-k) t • f t ∂haarAddCircle‖ := rfl
      _ ≤ ∫ t : AddCircle T, ‖fourier (-k) t • f t‖ ∂haarAddCircle :=
        norm_integral_le_integral_norm _
      _ = ∫ t : AddCircle T, ‖f t‖ ∂haarAddCircle := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
        dsimp only; rw [norm_smul, norm_fourier_eq_one, one_mul]
  · have hnot : ¬ Integrable (fun t : AddCircle T ↦ fourier (-k) t • f t) haarAddCircle := by
      intro hint; apply hf
      have heq : f = fun t : AddCircle T ↦ fourier k t • (fourier (-k) t • f t) := by
        ext t; rw [smul_smul, ← fourier_add, add_neg_cancel, fourier_zero, one_smul]
      rw [heq]; exact hint.fourier_smul k
    rw [show fourierCoeff f k = 0 from integral_undef hnot, norm_zero]
    exact integral_nonneg fun t ↦ norm_nonneg (f t)

private theorem summable_norm_rpow_mul_fourierCoeff {T : ℝ} [Fact (0 < T)]
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (f : AddCircle T → ℂ) :
    Summable fun k : ℤ ↦ ‖(r ^ k.natAbs : ℂ) * fourierCoeff f k‖ := by
  let M : ℝ := ∫ t : AddCircle T, ‖f t‖ ∂haarAddCircle
  refine ((summable_rpow_natAbs hr0 hr1).mul_right M).of_nonneg_of_le
    (fun k ↦ norm_nonneg _) fun k ↦ ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_fourierCoeff_le_integral_norm f k) (norm_nonneg _)

theorem continuous_abelPoissonSmooth {T : ℝ} [Fact (0 < T)] {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (f : AddCircle T → ℂ) :
    Continuous (abelPoissonSmooth T r f) := by
  let u : ℤ → AddCircle T → ℂ := fun k x ↦ (r ^ k.natAbs : ℂ) * fourierCoeff f k * fourier k x
  have hcont : ∀ k : ℤ, Continuous (u k) := fun k ↦ continuous_const.mul (fourier k).continuous
  have hbound : ∀ k : ℤ, ∀ x : AddCircle T,
      ‖u k x‖ ≤ ‖(r ^ k.natAbs : ℂ) * fourierCoeff f k‖ := fun k x ↦ by
    calc
      ‖u k x‖ = ‖(r ^ k.natAbs : ℂ) * fourierCoeff f k‖ * ‖fourier (T := T) k x‖ := norm_mul _ _
      _ ≤ ‖(r ^ k.natAbs : ℂ) * fourierCoeff f k‖ * 1 :=
        mul_le_mul_of_nonneg_left (norm_fourier_eq_one k x).le (norm_nonneg _)
      _ = ‖(r ^ k.natAbs : ℂ) * fourierCoeff f k‖ := mul_one _
  exact continuous_tsum hcont (summable_norm_rpow_mul_fourierCoeff hr0 hr1 f) hbound

theorem fourierCoeff_abelPoissonSmooth {T : ℝ} [Fact (0 < T)] {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (f : AddCircle T → ℂ) (k : ℤ) :
    fourierCoeff (abelPoissonSmooth T r f) k = (r ^ k.natAbs : ℂ) * fourierCoeff f k := by
  have heq : abelPoissonSmooth T r f =
      fun x : AddCircle T ↦ ∑' j : ℤ, fourier j x • ((r ^ j.natAbs : ℂ) * fourierCoeff f j) := by
    ext x; exact tsum_congr fun j ↦ by simp only [smul_eq_mul]; ring
  rw [heq, fourierCoeff_tsum_fourier_smul (summable_norm_rpow_mul_fourierCoeff hr0 hr1 f)]

theorem periodicSobolevMem_abelPoissonSmooth {T : ℝ} [Fact (0 < T)] {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) (f : AddCircle T → ℂ) (t : ℝ) :
    PeriodicSobolevMem t (abelPoissonSmooth T r f) := by
  rw [periodicSobolevMem_def]
  let M : ℝ := ∫ x : AddCircle T, ‖f x‖ ∂haarAddCircle
  let m : ℕ := Nat.ceil (max t 0)
  have hpow2 : Summable fun n : ℕ ↦ (n : ℝ) ^ (2 * m) * (r ^ 2) ^ n := by
    have hz : ‖((r ^ 2 : ℝ) : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg r)]; nlinarith
    refine (Fourier.summable_norm_natCast_pow_mul_pow (2 * m) hz).congr fun n ↦ ?_
    rw [norm_mul, norm_pow, Complex.norm_natCast, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg r)]
  have hnat_bound : Summable fun n : ℕ ↦ (1 + (n : ℝ) ^ 2) ^ m * (r ^ 2) ^ n := by
    have hcomb : Summable fun n : ℕ ↦
        (2 : ℝ) ^ m * ((r ^ 2) ^ n + (n : ℝ) ^ (2 * m) * (r ^ 2) ^ n) :=
      ((summable_geometric_of_lt_one (sq_nonneg r) (by nlinarith)).add hpow2).mul_left ((2 : ℝ) ^ m)
    refine hcomb.of_nonneg_of_le (fun n ↦ by positivity) fun n ↦ ?_
    have hpoly : (1 + (n : ℝ) ^ 2) ^ m ≤ (2 : ℝ) ^ m * (1 + (n : ℝ) ^ (2 * m)) := by
      simpa [← pow_mul, mul_comm] using one_add_pow_le_two_pow (sq_nonneg (n : ℝ)) m
    nlinarith [pow_nonneg (sq_nonneg r) n]
  have hint_bound : Summable fun k : ℤ ↦ ((1 + (k : ℝ) ^ 2) ^ m * (r ^ 2) ^ k.natAbs) * M ^ 2 := by
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨by simpa using hnat_bound.mul_right (M ^ 2),
      by simpa [Int.cast_neg, neg_sq] using hnat_bound.mul_right (M ^ 2)⟩
  refine hint_bound.of_nonneg_of_le
    (fun k ↦ mul_nonneg (Real.rpow_nonneg (one_add_sq_pos k).le _) (sq_nonneg _)) fun k ↦ ?_
  rw [fourierCoeff_abelPoissonSmooth hr0 hr1 f k, norm_mul, mul_pow,
    norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0,
    show (r ^ k.natAbs) ^ 2 = (r ^ 2) ^ k.natAbs by rw [← pow_mul, mul_comm, pow_mul]]
  have hw : (1 + (k : ℝ) ^ 2) ^ t ≤ (1 + (k : ℝ) ^ 2) ^ m := by
    simpa [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le (one_le_one_add_sq k)
      ((le_max_left t 0).trans (Nat.le_ceil _))
  have hf_le : ‖fourierCoeff f k‖ ^ 2 ≤ M ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_fourierCoeff_le_integral_norm f k) 2
  calc
    (1 + (k : ℝ) ^ 2) ^ t * ((r ^ 2) ^ k.natAbs * ‖fourierCoeff f k‖ ^ 2)
        ≤ (1 + (k : ℝ) ^ 2) ^ m * ((r ^ 2) ^ k.natAbs * M ^ 2) :=
      mul_le_mul hw (mul_le_mul_of_nonneg_left hf_le (pow_nonneg (sq_nonneg r) _))
        (by positivity) (by positivity)
    _ = (1 + (k : ℝ) ^ 2) ^ m * (r ^ 2) ^ k.natAbs * M ^ 2 := by ring

theorem periodicSobolevNormSq_abelPoissonSmooth_le {T : ℝ} [Fact (0 < T)] (s : ℝ)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {f : AddCircle T → ℂ} (hf : PeriodicSobolevMem s f) :
    periodicSobolevNormSq s (abelPoissonSmooth T r f) ≤ periodicSobolevNormSq s f := by
  rw [periodicSobolevNormSq_def, periodicSobolevNormSq_def]
  refine Summable.tsum_le_tsum (fun k ↦ ?_) (periodicSobolevMem_abelPoissonSmooth hr0 hr1 f s) hf
  rw [fourierCoeff_abelPoissonSmooth hr0 hr1 f k, norm_mul, mul_pow,
    norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0]
  have hrk : (r ^ k.natAbs) ^ 2 ≤ 1 := by
    have h1 : r ^ k.natAbs ≤ 1 := pow_le_one₀ hr0 hr1.le; nlinarith [pow_nonneg hr0 k.natAbs]
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ‖fourierCoeff f k‖])
    (sobolevWeight_nonneg s k)

private theorem one_sub_pow_le_nat_mul {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∀ n : ℕ, 1 - r ^ n ≤ (n : ℝ) * (1 - r)
  | 0 => by simp
  | n + 1 => by
      have ih := one_sub_pow_le_nat_mul hr0 hr1 n
      have h2 : r ^ n * (1 - r) ≤ 1 - r := by
        have := pow_le_one₀ hr0 hr1 (n := n); nlinarith [sub_nonneg.mpr hr1]
      rw [show 1 - r ^ (n + 1) = (1 - r ^ n) + r ^ n * (1 - r) by ring, Nat.cast_succ]; linarith

private theorem one_sub_rpow_sq_le {r t s : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hts : t ≤ s)
    (k : ℤ) :
    (1 + (k : ℝ) ^ 2) ^ t * (1 - r ^ k.natAbs) ^ 2 ≤
      (1 - r) ^ (2 * min (s - t) 1) * (1 + (k : ℝ) ^ 2) ^ s := by
  let α : ℝ := min (s - t) 1
  have hα0 : 0 ≤ α := le_min (sub_nonneg.mpr hts) zero_le_one
  have hα1 : α ≤ 1 := min_le_right _ _
  have hαst : α ≤ s - t := min_le_left _ _
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      Real.one_rpow, Int.natAbs_zero, pow_zero, sub_self, mul_zero]
    exact mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hr1.le) _) zero_le_one
  · let n : ℝ := (k.natAbs : ℝ)
    have hdiff0 : 0 ≤ 1 - r ^ k.natAbs := sub_nonneg.mpr (pow_le_one₀ hr0 hr1.le)
    have hdiff1 : 1 - r ^ k.natAbs ≤ 1 := by linarith [pow_nonneg hr0 k.natAbs]
    have hpart1 : (1 - r ^ k.natAbs) ^ (1 - α) ≤ 1 :=
      Real.rpow_le_one hdiff0 hdiff1 (sub_nonneg.mpr hα1)
    have hpart2 : (1 - r ^ k.natAbs) ^ α ≤ (n * (1 - r)) ^ α :=
      Real.rpow_le_rpow hdiff0 (one_sub_pow_le_nat_mul hr0 hr1.le k.natAbs) hα0
    have hsplit : 1 - r ^ k.natAbs = (1 - r ^ k.natAbs) ^ (1 - α) * (1 - r ^ k.natAbs) ^ α := by
      rcases eq_or_lt_of_le hdiff0 with h0 | hpos
      · rw [← h0]; by_cases hαz : α = 0
        · simp [hαz]
        · rw [Real.zero_rpow hαz, mul_zero]
      · rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
    have hbound1 : 1 - r ^ k.natAbs ≤ n ^ α * (1 - r) ^ α := by
      rw [hsplit]
      calc (1 - r ^ k.natAbs) ^ (1 - α) * (1 - r ^ k.natAbs) ^ α ≤ 1 * (n * (1 - r)) ^ α :=
            mul_le_mul hpart1 hpart2 (Real.rpow_nonneg hdiff0 _) zero_le_one
        _ = n ^ α * (1 - r) ^ α := by
            rw [one_mul, Real.mul_rpow (by positivity) (sub_nonneg.mpr hr1.le)]
    have hbound2 : (1 - r ^ k.natAbs) ^ 2 ≤ n ^ (2 * α) * (1 - r) ^ (2 * α) := by
      have hsq := pow_le_pow_left₀ hdiff0 hbound1 2
      rw [mul_pow, ← Real.rpow_natCast (n ^ α) 2, ← Real.rpow_mul (by positivity),
        ← Real.rpow_natCast ((1 - r) ^ α) 2, ← Real.rpow_mul (sub_nonneg.mpr hr1.le)] at hsq
      simpa [mul_comm] using hsq
    have hnsq : n ^ 2 = (k : ℝ) ^ 2 := by
      dsimp [n]; have h : ((k.natAbs : ℤ) : ℝ) ^ 2 = (k : ℝ) ^ 2 := by
        exact_mod_cast Int.natAbs_sq k
      exact h
    have hn2α : n ^ (2 * α) = ((k : ℝ) ^ 2) ^ α := by
      rw [Real.rpow_mul (by positivity), Real.rpow_two, hnsq]
    have hcomb : (1 - r ^ k.natAbs) ^ 2 ≤ (1 + (k : ℝ) ^ 2) ^ (s - t) * (1 - r) ^ (2 * α) := by
      refine hbound2.trans ?_; rw [hn2α]
      exact mul_le_mul_of_nonneg_right
        ((Real.rpow_le_rpow (sq_nonneg _) (by linarith) hα0).trans
          (Real.rpow_le_rpow_of_exponent_le (one_le_one_add_sq k) hαst))
        (Real.rpow_nonneg (sub_nonneg.mpr hr1.le) _)
    calc (1 + (k : ℝ) ^ 2) ^ t * (1 - r ^ k.natAbs) ^ 2
        ≤ (1 + (k : ℝ) ^ 2) ^ t * ((1 + (k : ℝ) ^ 2) ^ (s - t) * (1 - r) ^ (2 * α)) :=
          mul_le_mul_of_nonneg_left hcomb (Real.rpow_nonneg (one_add_sq_pos k).le _)
      _ = (1 - r) ^ (2 * α) * ((1 + (k : ℝ) ^ 2) ^ t * (1 + (k : ℝ) ^ 2) ^ (s - t)) := by ring
      _ = (1 - r) ^ (2 * α) * (1 + (k : ℝ) ^ 2) ^ s := by
          rw [← Real.rpow_add (one_add_sq_pos k), add_sub_cancel]

private theorem periodicSobolevMem_sub_abelPoissonSmooth {T : ℝ} [Fact (0 < T)] {t s : ℝ}
    (hts : t ≤ s) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {f : AddCircle T → ℂ}
    (hf_int : Integrable f haarAddCircle) (hf : PeriodicSobolevMem s f) :
    PeriodicSobolevMem t (fun x ↦ f x - abelPoissonSmooth T r f x) := by
  have hsm_int : Integrable (abelPoissonSmooth T r f) haarAddCircle :=
    (continuous_abelPoissonSmooth hr0 hr1 f).integrable_of_hasCompactSupport (.of_compactSpace _)
  have heq : (fun x ↦ f x - abelPoissonSmooth T r f x) =
    f + (-1 : ℂ) • abelPoissonSmooth T r f := by
    ext x; simp [sub_eq_add_neg]
  have h2 : PeriodicSobolevMem t ((-1 : ℂ) • abelPoissonSmooth T r f) := by
    change PeriodicSobolevMem t (fun x ↦ (-1 : ℂ) * abelPoissonSmooth T r f x)
    exact (periodicSobolevMem_abelPoissonSmooth hr0 hr1 f t).const_mul (-1 : ℂ)
  rw [heq]; exact (hf.mono hts).add hf_int (hsm_int.smul (-1 : ℂ)) h2

theorem abelPoisson_periodicSobolev_approx {T : ℝ} [Fact (0 < T)] {t s : ℝ} (hts : t ≤ s)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {f : AddCircle T → ℂ}
    (hf_int : Integrable f haarAddCircle) (hf : PeriodicSobolevMem s f) :
    periodicSobolevNormSq t (fun x ↦ f x - abelPoissonSmooth T r f x) ≤
      (1 - r) ^ (2 * min (s - t) 1) * periodicSobolevNormSq s f := by
  have hsm_int : Integrable (abelPoissonSmooth T r f) haarAddCircle :=
    (continuous_abelPoissonSmooth hr0 hr1 f).integrable_of_hasCompactSupport (.of_compactSpace _)
  have heq : (fun x ↦ f x - abelPoissonSmooth T r f x) =
    f + (-1 : ℂ) • abelPoissonSmooth T r f := by
    ext x; simp [sub_eq_add_neg]
  have hmem_diff := periodicSobolevMem_sub_abelPoissonSmooth hts hr0 hr1 hf_int hf
  have hcoeff : ∀ k : ℤ, fourierCoeff (fun x ↦ f x - abelPoissonSmooth T r f x) k =
      (1 - r ^ k.natAbs : ℝ) * fourierCoeff f k := fun k ↦ by
    rw [heq, fourierCoeff.add hf_int (hsm_int.smul (-1 : ℂ)), Pi.add_apply,
      fourierCoeff.const_smul, fourierCoeff_abelPoissonSmooth hr0 hr1 f k]; push_cast; ring
  rw [periodicSobolevNormSq_def, periodicSobolevNormSq_def, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun k ↦ ?_) hmem_diff (hf.mul_left _)
  rw [hcoeff k, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr (pow_le_one₀ hr0 hr1.le))]
  nlinarith [mul_le_mul_of_nonneg_right (one_sub_rpow_sq_le hr0 hr1 hts k)
    (sq_nonneg ‖fourierCoeff f k‖)]

theorem tendsto_abelPoisson_periodicSobolevNormSq {T : ℝ} [Fact (0 < T)] {t s : ℝ}
    (hts : t < s) {f : AddCircle T → ℂ} (hf_int : Integrable f haarAddCircle)
    (hf : PeriodicSobolevMem s f) :
    Tendsto (fun r : ℝ ↦ periodicSobolevNormSq t (fun x ↦ f x - abelPoissonSmooth T r f x))
      (𝓝[<] 1) (𝓝 0) := by
  let α : ℝ := 2 * min (s - t) 1
  have hα : 0 < α := by have : 0 < s - t := sub_pos.mpr hts; dsimp [α]; positivity
  have hlim_base : Tendsto (fun r : ℝ ↦ (1 - r) ^ α * periodicSobolevNormSq s f) (𝓝[<] 1)
      (𝓝 (0 * periodicSobolevNormSq s f)) := by
    have h1 : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝[<] 1) (𝓝 0) := by
      have : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝 1) (𝓝 (1 - 1)) :=
        (continuous_const.sub continuous_id).continuousAt.tendsto
      simpa using this.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun r : ℝ ↦ (1 - r) ^ α) (𝓝[<] 1) (𝓝 (0 ^ α)) :=
      h1.rpow_const (Or.inr hα.le)
    rw [Real.zero_rpow hα.ne'] at h2; exact h2.mul_const (periodicSobolevNormSq s f)
  rw [zero_mul] at hlim_base
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_base
    (Filter.Eventually.of_forall fun r ↦ periodicSobolevNormSq_nonneg t _) ?_
  filter_upwards [Ico_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with r hr
  exact abelPoisson_periodicSobolev_approx hts.le hr.1 hr.2 hf_int hf

theorem abelPoisson_uniform_approx_le {T : ℝ} [Fact (0 < T)] {t s : ℝ} (ht : 1 / 2 < t)
    (hts : t ≤ s) (f : C(AddCircle T, ℂ)) (hf : PeriodicSobolevMem s f)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (x : AddCircle T) :
    ‖f x - abelPoissonSmooth T r f x‖ ≤
      Real.sqrt (∑' k : ℤ, (1 + (k : ℝ) ^ 2) ^ (-t)) *
        (1 - r) ^ min (s - t) 1 * Real.sqrt (periodicSobolevNormSq s f) := by
  let diff : C(AddCircle T, ℂ) := ⟨fun y ↦ f y - abelPoissonSmooth T r f y,
    f.continuous.sub (continuous_abelPoissonSmooth hr0 hr1 f)⟩
  have hf_int : Integrable (f : AddCircle T → ℂ) haarAddCircle :=
    f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hmem_diff : PeriodicSobolevMem t diff :=
    periodicSobolevMem_sub_abelPoissonSmooth hts hr0 hr1 hf_int hf
  have hmorrey := periodicSobolev_oneDim_morrey_sup_le ht diff hmem_diff x
  have hsqrt := Real.sqrt_le_sqrt (abelPoisson_periodicSobolev_approx hts hr0 hr1 hf_int hf)
  have hr_nonneg : 0 ≤ (1 - r) ^ min (s - t) 1 := Real.rpow_nonneg (sub_nonneg.mpr hr1.le) _
  have h2pow : (1 - r) ^ (2 * min (s - t) 1) = ((1 - r) ^ min (s - t) 1) ^ 2 := by
    rw [mul_comm, Real.rpow_mul (sub_nonneg.mpr hr1.le), Real.rpow_two]
  rw [h2pow, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr_nonneg] at hsqrt
  calc
    ‖f x - abelPoissonSmooth T r f x‖ = ‖diff x‖ := rfl
    _ ≤ Real.sqrt (∑' k : ℤ, (1 + (k : ℝ) ^ 2) ^ (-t)) * Real.sqrt (periodicSobolevNormSq t diff) :=
      hmorrey
    _ ≤ Real.sqrt (∑' k : ℤ, (1 + (k : ℝ) ^ 2) ^ (-t)) *
        ((1 - r) ^ min (s - t) 1 * Real.sqrt (periodicSobolevNormSq s f)) :=
      mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg _)
    _ = Real.sqrt (∑' k : ℤ, (1 + (k : ℝ) ^ 2) ^ (-t)) *
        (1 - r) ^ min (s - t) 1 * Real.sqrt (periodicSobolevNormSq s f) := by ring

end AbelPoissonBridge

section WitnessesAndCircleSobolevInterop

theorem abelPoissonSmooth_fourier {T : ℝ} [Fact (0 < T)] (r : ℝ) (n : ℤ) (x : AddCircle T) :
    abelPoissonSmooth T r (fourier (T := T) n) x = (r ^ n.natAbs : ℂ) * fourier n x := by
  rw [abelPoissonSmooth]
  have hterm :
      (fun k : ℤ ↦ (r ^ k.natAbs : ℂ) * fourierCoeff (fourier (T := T) n) k * fourier k x) =
      fun k : ℤ ↦ if k = n then (r ^ n.natAbs : ℂ) * fourier n x else 0 := by
    ext k; by_cases hk : k = n <;> simp [fourierCoeff_fourier, hk]
  rw [hterm, tsum_ite_eq]

theorem periodicSobolevNormSq_fourier_sub_abelPoissonSmooth_one {T : ℝ} [Fact (0 < T)] (t r : ℝ) :
    periodicSobolevNormSq t
        (fun x ↦ fourier (T := T) 1 x - abelPoissonSmooth T r (fourier (T := T) 1) x) =
      (1 - r) ^ 2 * (2 : ℝ) ^ t := by
  have heq : (fun x ↦ fourier (T := T) 1 x - abelPoissonSmooth T r (fourier (T := T) 1) x) =
      fun x ↦ ((1 - r : ℝ) : ℂ) * fourier (T := T) 1 x := by
    ext x; rw [abelPoissonSmooth_fourier]
    simp only [Int.natAbs_one, pow_one, Complex.ofReal_sub, Complex.ofReal_one]; ring
  rw [heq, periodicSobolevNormSq_const_mul, periodicSobolevNormSq_fourier]
  have hnorm : ‖((1 - r : ℝ) : ℂ)‖ ^ 2 = (1 - r) ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hnorm]; norm_num

/-- Bridge between `TauCeti.CircleSobolev` continuous embeddings and `PeriodicSobolevMem`. -/
theorem periodicSobolevMem_circleSobolev_toContinuousMap {T : ℝ} [Fact (0 < T)]
    {s : ℝ} (hs : 1 / 2 < s) (a : TauCeti.CircleSobolev s ℂ) :
    PeriodicSobolevMem s (TauCeti.CircleSobolev.toContinuousMap T hs a) := by
  rw [periodicSobolevMem_def]
  refine (TauCeti.CircleSobolev.hasSum_norm_sq a).summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (sobolevWeight_nonneg s k) (sq_nonneg _)) fun k ↦ ?_
  rw [TauCeti.CircleSobolev.fourierCoeff_toContinuousMap, TauCeti.CircleSobolev.weight_def]
  have h1 : 1 + (k : ℝ) ^ 2 ≤ (1 + |(k : ℝ)|) ^ 2 := by
    have habs : |(k : ℝ)| ^ 2 = (k : ℝ) ^ 2 := sq_abs (k : ℝ); nlinarith [abs_nonneg (k : ℝ)]
  have hw : (1 + (k : ℝ) ^ 2) ^ s ≤ (1 + |(k : ℝ)|) ^ (2 * s) := by
    calc
      (1 + (k : ℝ) ^ 2) ^ s ≤ ((1 + |(k : ℝ)|) ^ 2) ^ s :=
        Real.rpow_le_rpow (by positivity) h1 (by linarith)
      _ = (1 + |(k : ℝ)|) ^ (2 * s) := by
        rw [← Real.rpow_natCast (1 + |(k : ℝ)|) 2, ← Real.rpow_mul (by positivity),
          Nat.cast_ofNat, mul_comm]
  exact mul_le_mul_of_nonneg_right hw (sq_nonneg _)

/-- Explicit separation witness: a continuous `L²` function on `AddCircle T` that belongs to
`H^0(AddCircle T)` (`L²`) but fails `PeriodicSobolevMem 1` (`∉ H¹`). -/
theorem exists_continuous_periodicSobolevMem_zero_not_one (T : ℝ) [Fact (0 < T)] :
    ∃ g : C(AddCircle T, ℂ), PeriodicSobolevMem 0 g ∧ ¬ PeriodicSobolevMem 1 g := by
  let c : ℤ → ℂ := fun k ↦ (((1 + |(k : ℝ)|) ^ (-5 / 4 : ℝ) : ℝ) : ℂ)
  have hnorm_c : ∀ k : ℤ, ‖c k‖ = (1 + |(k : ℝ)|) ^ (-5 / 4 : ℝ) := fun k ↦ by
    dsimp [c]; rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  have hc_sum : Summable fun k : ℤ ↦ ‖c k‖ := by
    simp_rw [hnorm_c]
    have hnat : Summable fun n : ℕ ↦ (1 + (n : ℝ)) ^ (-5 / 4 : ℝ) := by
      rw [← summable_nat_add_iff 1]
      refine ((Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 5 / 4)).comp_injective
        Nat.succ_injective).of_nonneg_of_le (fun n ↦ Real.rpow_nonneg (by positivity) _) fun n ↦ ?_
      have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
      have hle := Real.rpow_le_rpow_of_nonpos hn_pos
        (by linarith : ((n + 1 : ℕ) : ℝ) ≤ 1 + ((n + 1 : ℕ) : ℝ)) (by norm_num : -(5 / 4 : ℝ) ≤ 0)
      rw [Real.rpow_neg hn_pos.le] at hle
      simpa [show (-5 / 4 : ℝ) = -(5 / 4 : ℝ) by norm_num] using hle
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨by simpa using hnat, by simpa [abs_neg] using hnat⟩
  have hcont : Continuous fun x : AddCircle T ↦ ∑' k : ℤ, c k • fourier (T := T) k x :=
    continuous_tsum (fun k ↦ (continuous_const (y := c k)).smul (fourier k).continuous) hc_sum
      fun k x ↦ by rw [norm_smul, norm_fourier_eq_one, mul_one]
  let g : C(AddCircle T, ℂ) := ⟨fun x ↦ ∑' k : ℤ, c k • fourier (T := T) k x, hcont⟩
  have hcoeff : ∀ k : ℤ, fourierCoeff (g : AddCircle T → ℂ) k = c k := by
    have heq : (g : AddCircle T → ℂ) = fun x : AddCircle T ↦ ∑' k : ℤ, fourier k x • c k := by
      ext x; exact tsum_congr fun k ↦ by simp [smul_eq_mul, mul_comm]
    rw [heq]; exact fun k ↦ congrFun (fourierCoeff_tsum_fourier_smul hc_sum) k
  refine ⟨g, ?_, ?_⟩
  · rw [periodicSobolevMem_def]; simp_rw [Real.rpow_zero, one_mul, hcoeff, hnorm_c]
    refine hc_sum.of_nonneg_of_le (fun k ↦ sq_nonneg _) fun k ↦ ?_
    rw [hnorm_c]
    have hle1 : (1 + |(k : ℝ)|) ^ (-5 / 4 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg (k : ℝ)]) (by norm_num)
    have h0 : 0 ≤ (1 + |(k : ℝ)|) ^ (-5 / 4 : ℝ) := Real.rpow_nonneg (by positivity) _
    nlinarith
  · intro h1
    rw [periodicSobolevMem_def] at h1; simp_rw [Real.rpow_one, hcoeff, hnorm_c] at h1
    have hnat : Summable fun n : ℕ ↦
        (1 + ((n + 1 : ℕ) : ℝ) ^ 2) * ((1 + |((n + 1 : ℕ) : ℝ)|) ^ (-5 / 4 : ℝ)) ^ 2 := by
      simpa using (summable_nat_add_iff 1).mpr (h1.comp_injective Int.ofNat_injective)
    have hdiv : ¬ Summable fun n : ℕ ↦ (1 / 8 : ℝ) * (((n + 1 : ℕ) : ℝ)⁻¹) := fun hs ↦ by
      have hs' : Summable fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ) :=
        (hs.mul_left 8).congr fun n ↦ by ring
      exact Real.not_summable_one_div_natCast
        ((summable_nat_add_iff (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) 1).mp hs')
    apply hdiv
    refine hnat.of_nonneg_of_le (fun n ↦ by positivity) fun n ↦ ?_
    let m : ℝ := ((n + 1 : ℕ) : ℝ)
    have hn1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr (Nat.succ_pos n)
    have hn_pos : (0 : ℝ) < m := by linarith
    have hrpow_sq : ((1 + |m|) ^ (-5 / 4 : ℝ)) ^ 2 = (1 + m) ^ (-5 / 2 : ℝ) := by
      rw [abs_of_nonneg hn_pos.le, ← Real.rpow_natCast ((1 + m) ^ (-5 / 4 : ℝ)) 2,
        ← Real.rpow_mul (by positivity)]; norm_num
    have hlow_rpow : (2 * m) ^ (-5 / 2 : ℝ) ≤ (1 + m) ^ (-5 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
    have htwo_pow : (1 / 8 : ℝ) ≤ (2 : ℝ) ^ (-5 / 2 : ℝ) :=
      le_trans (by norm_num [Real.rpow_neg])
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (-3 : ℝ) ≤ -5 / 2))
    have hn_rpow : m⁻¹ ≤ m ^ (-1 / 2 : ℝ) := by
      simpa [Real.rpow_neg_one] using
        Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (-1 : ℝ) ≤ -1 / 2)
    change (1 / 8 : ℝ) * m⁻¹ ≤ (1 + m ^ 2) * ((1 + |m|) ^ (-5 / 4 : ℝ)) ^ 2
    rw [hrpow_sq]
    calc
      (1 / 8 : ℝ) * m⁻¹ ≤ (2 : ℝ) ^ (-5 / 2 : ℝ) * m ^ (-1 / 2 : ℝ) :=
        mul_le_mul htwo_pow hn_rpow (by positivity) (by positivity)
      _ = m ^ 2 * ((2 : ℝ) ^ (-5 / 2 : ℝ) * m ^ (-5 / 2 : ℝ)) := by
        have hpow : m ^ (-1 / 2 : ℝ) = m ^ (2 : ℝ) * m ^ (-5 / 2 : ℝ) := by
          rw [← Real.rpow_add hn_pos]; norm_num
        rw [hpow, Real.rpow_two]; ring
      _ = m ^ 2 * (2 * m) ^ (-5 / 2 : ℝ) := by rw [Real.mul_rpow (by positivity) (by positivity)]
      _ ≤ (1 + m ^ 2) * (1 + m) ^ (-5 / 2 : ℝ) :=
        mul_le_mul (by linarith) hlow_rpow (by positivity) (by positivity)

end WitnessesAndCircleSobolevInterop

end Analysis.FourierFrameInterop
