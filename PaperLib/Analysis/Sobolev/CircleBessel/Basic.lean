module

public import TauCeti.Analysis.Sobolev.Circle.Basic
public import TauCeti.Analysis.Sobolev.Circle.Lp
public import TauCeti.Analysis.Sobolev.Circle.OfContinuousMap

import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fourier.Uniqueness

/-!
# Complex and Real Bessel-Potential Sobolev Spaces on Circles

For a period `T > 0` and real regularity order `s : ℝ`, this module constructs the complex and real
Bessel-potential Sobolev Hilbert spaces `PaperLib.AddCircle.BesselSobolev T s` and
`PaperLib.AddCircle.RealBesselSobolev T s` on `AddCircle T`, normalized with respect to the physical
Lebesgue measure `volume` of total mass `T`.

Each mode `n : ℤ` carries angular wavenumber `besselFreq T n = 2 * π * n / T`, dimensionless Bessel
factor `besselFactor T s n = (1 + besselFreq T n ^ 2) ^ (s / 2)`, and physical Bessel weight
`besselWeight T s n = √T * besselFactor T s n`, so that:
- `BesselSobolev T 0` identifies isometrically with `Lp ℂ 2 (volume : Measure (AddCircle T))`;
- `BesselSobolev T s` is topologically linearly isomorphic to `TauCeti.CircleSobolev s ℂ` via
  identity on Fourier coefficients (`BesselSobolev.toCircleSobolevCLE`);
- `RealBesselSobolev T s` is the closed real Hilbert subspace of conjugate-symmetric sequences
  `u.coeff (-n) = star (u.coeff n)`, equipped with Rellich compactness, log-convex Hölder
  interpolation, isometric `Lp ℝ 2 volume` identification at `s = 0`, continuous representatives
  for `s > 1 / 2`, constants, spatial mean, and trigonometric cosine/sine modes.

## Main declarations

* `PaperLib.AddCircle.besselFreq`, `PaperLib.AddCircle.besselFactor`,
  `PaperLib.AddCircle.besselWeight`: physical Bessel frequencies, factors, and weights on
  `AddCircle T`, with two-sided comparison against `TauCeti.CircleSobolev.weight`.
* `PaperLib.AddCircle.BesselSobolev`: complex Bessel-potential Sobolev Hilbert space on
  `AddCircle T`, with isometric identification `PaperLib.AddCircle.BesselSobolev.toℓ2ₗᵢ` onto
  `ℓ²(ℤ; ℂ)`.
* `PaperLib.AddCircle.BesselSobolev.toCircleSobolevCLE`: canonical continuous linear equivalence
  with `TauCeti.CircleSobolev s ℂ`.
* `PaperLib.AddCircle.BesselSobolev.conjStarₗᵢ`: conjugate-linear isometric reality involution
  `n ↦ star (u.coeff (-n))`.
* `PaperLib.AddCircle.BesselSobolev.isCompactOperator_inclusion`: Rellich–Kondrachov compactness
  for `t < s`.
* `PaperLib.AddCircle.BesselSobolev.toLpₗᵢ` and `PaperLib.AddCircle.BesselSobolev.toContinuousMap`:
  isometric `L²` identification at `s = 0` (for `volume`) and supercritical continuous embedding
  for `s > 1 / 2`.
* `PaperLib.AddCircle.RealBesselSobolev`: real Bessel-potential Sobolev Hilbert space on
  `AddCircle T`, with `ofRealₗᵢ`, `reCLM`, `inclusion`, `isCompactOperator_inclusion`,
  `norm_inclusion_le_pow`, `toLpₗᵢ`, `toContinuousMap`, `evalCLM`, `const`, `meanCLM`, `cosMode`,
  and `sinMode`.
-/

public section

noncomputable section

open AddCircle MeasureTheory Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate Real

namespace PaperLib.AddCircle

/-! ### Physical Bessel frequencies, factors, and weights -/

/-- The angular wavenumber `2π n / T` of the `n`-th Fourier mode on `AddCircle T`. -/
def besselFreq (T : ℝ) (n : ℤ) : ℝ := 2 * Real.pi * (n : ℝ) / T

theorem besselFreq_def (T : ℝ) (n : ℤ) : besselFreq T n = 2 * Real.pi * (n : ℝ) / T := by rfl
@[simp, grind =] theorem besselFreq_zero (T : ℝ) : besselFreq T 0 = 0 := by simp [besselFreq]
@[simp, grind =] theorem besselFreq_neg (T : ℝ) (n : ℤ) : besselFreq T (-n) = -besselFreq T n := by
  simp [besselFreq]; ring
theorem besselFreq_sq_neg (T : ℝ) (n : ℤ) :
    besselFreq T (-n) ^ 2 = besselFreq T n ^ 2 := by rw [besselFreq_neg, neg_sq]

theorem one_le_one_add_besselFreq_sq (T : ℝ) (n : ℤ) : 1 ≤ 1 + besselFreq T n ^ 2 :=
  le_add_of_nonneg_right (sq_nonneg _)
theorem one_add_besselFreq_sq_pos (T : ℝ) (n : ℤ) : 0 < 1 + besselFreq T n ^ 2 :=
  zero_lt_one.trans_le (one_le_one_add_besselFreq_sq T n)

/-- The dimensionless Bessel factor `(1 + (2π n / T)²) ^ (s / 2)`. -/
def besselFactor (T : ℝ) (s : ℝ) (n : ℤ) : ℝ := (1 + besselFreq T n ^ 2) ^ (s / 2)

theorem besselFactor_def (T : ℝ) (s : ℝ) (n : ℤ) :
    besselFactor T s n = (1 + besselFreq T n ^ 2) ^ (s / 2) := by rfl
theorem besselFactor_pos (T : ℝ) (s : ℝ) (n : ℤ) : 0 < besselFactor T s n :=
  Real.rpow_pos_of_pos (one_add_besselFreq_sq_pos T n) _
theorem besselFactor_nonneg (T : ℝ) (s : ℝ) (n : ℤ) : 0 ≤ besselFactor T s n :=
  (besselFactor_pos T s n).le

@[simp, grind =] theorem besselFactor_zero_left (T : ℝ) (n : ℤ) : besselFactor T 0 n = 1 := by
  simp [besselFactor]
@[simp, grind =] theorem besselFactor_zero_right (T : ℝ) (s : ℝ) : besselFactor T s 0 = 1 := by
  simp [besselFactor]
@[simp, grind =] theorem besselFactor_neg_right (T : ℝ) (s : ℝ) (n : ℤ) :
    besselFactor T s (-n) = besselFactor T s n := by simp [besselFactor]

theorem besselFactor_add (T : ℝ) (s t : ℝ) (n : ℤ) :
    besselFactor T (s + t) n = besselFactor T s n * besselFactor T t n := by
  rw [besselFactor_def, besselFactor_def, besselFactor_def, add_div,
    Real.rpow_add (one_add_besselFreq_sq_pos T n)]

theorem besselFactor_neg (T : ℝ) (s : ℝ) (n : ℤ) :
    besselFactor T (-s) n = (besselFactor T s n)⁻¹ := by
  rw [besselFactor_def, besselFactor_def, neg_div,
    Real.rpow_neg (one_add_besselFreq_sq_pos T n).le]

theorem besselFactor_mul_besselFactor_neg (T : ℝ) (s : ℝ) (n : ℤ) :
    besselFactor T s n * besselFactor T (-s) n = 1 := by
  rw [besselFactor_neg, mul_inv_cancel₀ (besselFactor_pos T s n).ne']

theorem besselFactor_sq (T : ℝ) (s : ℝ) (n : ℤ) :
    besselFactor T s n ^ 2 = (1 + besselFreq T n ^ 2) ^ s := by
  rw [besselFactor_def, ← Real.rpow_natCast, ← Real.rpow_mul (one_add_besselFreq_sq_pos T n).le]
  ring_nf

theorem besselFactor_two_mul (T : ℝ) (s : ℝ) (n : ℤ) :
    besselFactor T (2 * s) n = (1 + besselFreq T n ^ 2) ^ s := by
  rw [besselFactor_def, mul_div_cancel_left₀ s two_ne_zero]

theorem one_le_besselFactor (T : ℝ) {s : ℝ} (hs : 0 ≤ s) (n : ℤ) : 1 ≤ besselFactor T s n :=
  Real.one_le_rpow (one_le_one_add_besselFreq_sq T n) (div_nonneg hs zero_le_two)
theorem besselFactor_le_besselFactor (T : ℝ) {s t : ℝ} (h : t ≤ s) (n : ℤ) :
    besselFactor T t n ≤ besselFactor T s n :=
  Real.rpow_le_rpow_of_exponent_le (one_le_one_add_besselFreq_sq T n)
    (div_le_div_of_nonneg_right h zero_le_two)

/-- The physical Bessel weight `√T * (1 + (2π n / T)²) ^ (s / 2)` on `AddCircle T`. -/
def besselWeight (T : ℝ) (s : ℝ) (n : ℤ) : ℝ := Real.sqrt T * besselFactor T s n

theorem besselWeight_def (T : ℝ) (s : ℝ) (n : ℤ) :
    besselWeight T s n = Real.sqrt T * besselFactor T s n := by rfl
theorem besselWeight_pos {T : ℝ} (hT : 0 < T) (s : ℝ) (n : ℤ) : 0 < besselWeight T s n :=
  mul_pos (Real.sqrt_pos.2 hT) (besselFactor_pos T s n)
theorem besselWeight_nonneg (T : ℝ) (s : ℝ) (n : ℤ) : 0 ≤ besselWeight T s n :=
  mul_nonneg (Real.sqrt_nonneg T) (besselFactor_nonneg T s n)

theorem norm_besselWeight (T : ℝ) (s : ℝ) (n : ℤ) :
    ‖besselWeight T s n‖ = besselWeight T s n := Real.norm_of_nonneg (besselWeight_nonneg T s n)
@[simp] theorem abs_besselWeight (T : ℝ) (s : ℝ) (n : ℤ) :
    |besselWeight T s n| = besselWeight T s n := abs_of_nonneg (besselWeight_nonneg T s n)
@[simp, grind =] theorem besselWeight_zero_left (T : ℝ) (n : ℤ) :
    besselWeight T 0 n = Real.sqrt T := by simp [besselWeight]
@[simp, grind =] theorem besselWeight_zero_right (T : ℝ) (s : ℝ) :
    besselWeight T s 0 = Real.sqrt T := by simp [besselWeight]
@[simp, grind =] theorem besselWeight_neg_right (T : ℝ) (s : ℝ) (n : ℤ) :
    besselWeight T s (-n) = besselWeight T s n := by simp [besselWeight]

theorem besselWeight_sq {T : ℝ} (hT : 0 ≤ T) (s : ℝ) (n : ℤ) :
    besselWeight T s n ^ 2 = T * (1 + besselFreq T n ^ 2) ^ s := by
  rw [besselWeight_def, mul_pow, Real.sq_sqrt hT, besselFactor_sq]
theorem besselWeight_mul_inv {T : ℝ} (hT : 0 < T) (s : ℝ) (n : ℤ) :
    besselWeight T s n * (besselWeight T s n)⁻¹ = 1 := mul_inv_cancel₀ (besselWeight_pos hT s n).ne'
theorem besselWeight_le_besselWeight (T : ℝ) {s t : ℝ} (h : t ≤ s) (n : ℤ) :
    besselWeight T t n ≤ besselWeight T s n :=
  mul_le_mul_of_nonneg_left (besselFactor_le_besselFactor T h n) (Real.sqrt_nonneg T)

/-- Explicit positive lower constant comparing `besselWeight T s` with
`TauCeti.CircleSobolev.weight s`. -/
def besselWeightLowerConst (T : ℝ) (s : ℝ) : ℝ :=
  Real.sqrt T * min ((min 1 (2 * Real.pi / T) / Real.sqrt 2) ^ s) ((max 1 (2 * Real.pi / T)) ^ s)

/-- Explicit positive upper constant comparing `besselWeight T s` with
`TauCeti.CircleSobolev.weight s`. -/
def besselWeightUpperConst (T : ℝ) (s : ℝ) : ℝ :=
  Real.sqrt T * max ((min 1 (2 * Real.pi / T) / Real.sqrt 2) ^ s) ((max 1 (2 * Real.pi / T)) ^ s)

theorem besselWeightLowerConst_pos {T : ℝ} (hT : 0 < T) (s : ℝ) :
    0 < besselWeightLowerConst T s := by
  have hα : 0 < min 1 (2 * Real.pi / T) / Real.sqrt 2 :=
    div_pos (lt_min zero_lt_one (div_pos Real.two_pi_pos hT)) (Real.sqrt_pos.2 zero_lt_two)
  have hβ : 0 < max 1 (2 * Real.pi / T) := zero_lt_one.trans_le (le_max_left _ _)
  exact mul_pos (Real.sqrt_pos.2 hT)
    (lt_min (Real.rpow_pos_of_pos hα s) (Real.rpow_pos_of_pos hβ s))

theorem besselWeightUpperConst_pos {T : ℝ} (hT : 0 < T) (s : ℝ) :
    0 < besselWeightUpperConst T s := by
  have hβ : 0 < max 1 (2 * Real.pi / T) := zero_lt_one.trans_le (le_max_left _ _)
  exact mul_pos (Real.sqrt_pos.2 hT) ((Real.rpow_pos_of_pos hβ s).trans_le (le_max_right _ _))

private theorem base_besselFactor_one_bounds {T : ℝ} (hT : 0 < T) (n : ℤ) :
    min 1 (2 * Real.pi / T) / Real.sqrt 2 * (1 + |(n : ℝ)|) ≤ besselFactor T 1 n ∧
      besselFactor T 1 n ≤ max 1 (2 * Real.pi / T) * (1 + |(n : ℝ)|) := by
  set α := min 1 (2 * Real.pi / T)
  set β := max 1 (2 * Real.pi / T)
  have hα0 : 0 < α := lt_min zero_lt_one (div_pos Real.two_pi_pos hT)
  have hα1 : α ≤ 1 := min_le_left _ _
  have hα2 : α ≤ 2 * Real.pi / T := min_le_right _ _
  have hβ1 : 1 ≤ β := le_max_left _ _
  have hβ2 : 2 * Real.pi / T ≤ β := le_max_right _ _
  have hfreq : besselFreq T n ^ 2 = (2 * Real.pi / T) ^ 2 * |(n : ℝ)| ^ 2 := by
    rw [sq_abs, besselFreq_def]; ring
  have hlow_sq : (α / Real.sqrt 2 * (1 + |(n : ℝ)|)) ^ 2 ≤ 1 + besselFreq T n ^ 2 := by
    have h1 : α ^ 2 ≤ 1 := by nlinarith
    have h2 : α ^ 2 ≤ (2 * Real.pi / T) ^ 2 := pow_le_pow_left₀ hα0.le hα2 2
    have h3 : α ^ 2 * |(n : ℝ)| ^ 2 ≤ (2 * Real.pi / T) ^ 2 * |(n : ℝ)| ^ 2 :=
      mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
    calc (α / Real.sqrt 2 * (1 + |(n : ℝ)|)) ^ 2
        = α ^ 2 / 2 * (1 + |(n : ℝ)|) ^ 2 := by rw [mul_pow, div_pow, Real.sq_sqrt zero_le_two]
      _ ≤ α ^ 2 * (1 + |(n : ℝ)| ^ 2) := by nlinarith [sq_nonneg (1 - |(n : ℝ)|)]
      _ ≤ 1 + (2 * Real.pi / T) ^ 2 * |(n : ℝ)| ^ 2 := by linarith
      _ = 1 + besselFreq T n ^ 2 := by rw [hfreq]
  have hhigh_sq : 1 + besselFreq T n ^ 2 ≤ (β * (1 + |(n : ℝ)|)) ^ 2 := by
    have h1 : 1 ≤ β ^ 2 := by nlinarith
    have h2 : (2 * Real.pi / T) ^ 2 ≤ β ^ 2 :=
      pow_le_pow_left₀ (div_nonneg Real.two_pi_pos.le hT.le) hβ2 2
    have h3 : (2 * Real.pi / T) ^ 2 * |(n : ℝ)| ^ 2 ≤ β ^ 2 * |(n : ℝ)| ^ 2 :=
      mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
    calc 1 + besselFreq T n ^ 2
        = 1 + (2 * Real.pi / T) ^ 2 * |(n : ℝ)| ^ 2 := by rw [hfreq]
      _ ≤ β ^ 2 + β ^ 2 * |(n : ℝ)| ^ 2 := by linarith
      _ ≤ β ^ 2 * (1 + |(n : ℝ)|) ^ 2 := by
          nlinarith [mul_nonneg (sq_nonneg β) (abs_nonneg (n : ℝ))]
      _ = (β * (1 + |(n : ℝ)|)) ^ 2 := by ring
  rw [besselFactor_def, ← Real.sqrt_eq_rpow]
  exact ⟨(Real.le_sqrt (by positivity) (one_add_besselFreq_sq_pos T n).le).2 hlow_sq,
    Real.sqrt_le_iff.2 ⟨by positivity, hhigh_sq⟩⟩

/-- Explicit two-sided comparison between `besselWeight T s n` and
`TauCeti.CircleSobolev.weight s n`. -/
theorem besselWeight_bounds {T : ℝ} (hT : 0 < T) (s : ℝ) (n : ℤ) :
    besselWeightLowerConst T s * TauCeti.CircleSobolev.weight s n ≤ besselWeight T s n ∧
      besselWeight T s n ≤ besselWeightUpperConst T s * TauCeti.CircleSobolev.weight s n := by
  obtain ⟨hlow, hhigh⟩ := base_besselFactor_one_bounds hT n
  set a := min 1 (2 * Real.pi / T) / Real.sqrt 2
  set b := max 1 (2 * Real.pi / T)
  have ha : 0 < a :=
    div_pos (lt_min zero_lt_one (div_pos Real.two_pi_pos hT)) (Real.sqrt_pos.2 zero_lt_two)
  have hb : 0 < b := zero_lt_one.trans_le (le_max_left _ _)
  have hw1 : 0 < 1 + |(n : ℝ)| := by positivity
  have hbf_s : besselFactor T s n = (besselFactor T 1 n) ^ s := by
    rw [besselFactor_def, besselFactor_def, ← Real.rpow_mul (one_add_besselFreq_sq_pos T n).le]
    ring_nf
  have h_rpow :
      min (a ^ s) (b ^ s) * TauCeti.CircleSobolev.weight s n ≤ besselFactor T s n ∧
        besselFactor T s n ≤ max (a ^ s) (b ^ s) * TauCeti.CircleSobolev.weight s n := by
    rw [hbf_s, TauCeti.CircleSobolev.weight_def]
    rcases le_or_gt 0 s with hs | hs
    · have h1 := Real.rpow_le_rpow (by positivity) hlow hs
      have h2 := Real.rpow_le_rpow (besselFactor_nonneg T 1 n) hhigh hs
      rw [Real.mul_rpow ha.le hw1.le] at h1
      rw [Real.mul_rpow hb.le hw1.le] at h2
      exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans h1,
        h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩
    · have h1 := Real.rpow_le_rpow_of_nonpos (besselFactor_pos T 1 n) hhigh hs.le
      have h2 := Real.rpow_le_rpow_of_nonpos (mul_pos ha hw1) hlow hs.le
      rw [Real.mul_rpow hb.le hw1.le] at h1
      rw [Real.mul_rpow ha.le hw1.le] at h2
      exact ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans h1,
        h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩
  refine ⟨?_, ?_⟩
  · rw [besselWeightLowerConst, mul_assoc, besselWeight_def]
    exact mul_le_mul_of_nonneg_left h_rpow.1 (Real.sqrt_nonneg T)
  · rw [besselWeightUpperConst, mul_assoc, besselWeight_def]
    exact mul_le_mul_of_nonneg_left h_rpow.2 (Real.sqrt_nonneg T)

theorem exists_besselWeight_bounds {T : ℝ} (hT : 0 < T) (s : ℝ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ n : ℤ,
      c₁ * TauCeti.CircleSobolev.weight s n ≤ besselWeight T s n ∧
        besselWeight T s n ≤ c₂ * TauCeti.CircleSobolev.weight s n :=
  ⟨besselWeightLowerConst T s, besselWeightUpperConst T s,
    besselWeightLowerConst_pos hT s, besselWeightUpperConst_pos hT s, besselWeight_bounds hT s⟩

/-! ### Complex Bessel-potential Sobolev space -/

/-- The complex Bessel-potential Sobolev space `H^s(AddCircle T; ℂ)`, consisting of Fourier
coefficient sequences `coeff : ℤ → ℂ` with `(besselWeight T s n : ℂ) * coeff n ∈ ℓ²(ℤ)`. -/
@[ext]
structure BesselSobolev (T : ℝ) [Fact (0 < T)] (s : ℝ) where
  /-- The `n`-th Fourier coefficient. -/
  coeff : ℤ → ℂ
  /-- Square-summability of the physical Bessel-weighted Fourier coefficients. -/
  memℓp_besselWeight : Memℓp (fun n ↦ (besselWeight T s n : ℂ) * coeff n) 2

namespace BesselSobolev

variable {T : ℝ} [hT : Fact (0 < T)] {s t : ℝ}

/-- Elements of `BesselSobolev T s` are uniquely determined by their Fourier coefficients. -/
theorem coeff_injective : Function.Injective (coeff : BesselSobolev T s → ℤ → ℂ) :=
  fun _ _ ↦ BesselSobolev.ext

instance : Zero (BesselSobolev T s) :=
  ⟨⟨0, by simp only [Pi.zero_apply, mul_zero]; exact zero_memℓp⟩⟩
instance : Add (BesselSobolev T s) :=
  ⟨fun u v ↦ ⟨u.coeff + v.coeff, by
    convert u.memℓp_besselWeight.add v.memℓp_besselWeight using 1; ext n; simp [mul_add]⟩⟩
instance : Neg (BesselSobolev T s) :=
  ⟨fun u ↦ ⟨-u.coeff, by convert u.memℓp_besselWeight.neg using 1; ext n; simp⟩⟩
instance : Sub (BesselSobolev T s) :=
  ⟨fun u v ↦ ⟨u.coeff - v.coeff, by
    convert u.memℓp_besselWeight.sub v.memℓp_besselWeight using 1; ext n; simp [mul_sub]⟩⟩
instance : SMul ℂ (BesselSobolev T s) :=
  ⟨fun c u ↦ ⟨c • u.coeff, by
    convert u.memℓp_besselWeight.const_smul c using 1; ext n; simp [mul_left_comm]⟩⟩
instance : SMul ℕ (BesselSobolev T s) := ⟨fun k u ↦ (k : ℂ) • u⟩
instance : SMul ℤ (BesselSobolev T s) := ⟨fun k u ↦ (k : ℂ) • u⟩

@[simp, grind =] theorem coeff_zero : (0 : BesselSobolev T s).coeff = 0 := by rfl
@[simp, grind =] theorem coeff_add (u v : BesselSobolev T s) : (u + v).coeff = u.coeff + v.coeff :=
  by rfl
@[simp, grind =] theorem coeff_neg (u : BesselSobolev T s) : (-u).coeff = -u.coeff := by rfl
@[simp, grind =] theorem coeff_sub (u v : BesselSobolev T s) : (u - v).coeff = u.coeff - v.coeff :=
  by rfl
@[simp, grind =] theorem coeff_smul (c : ℂ) (u : BesselSobolev T s) :
    (c • u).coeff = c • u.coeff := by rfl

instance : AddCommGroup (BesselSobolev T s) :=
  coeff_injective.addCommGroup _ coeff_zero coeff_add coeff_neg coeff_sub
    (fun u k ↦ funext fun n ↦ Nat.cast_smul_eq_nsmul ℂ k (u.coeff n))
    (fun u k ↦ funext fun n ↦ Int.cast_smul_eq_zsmul ℂ k (u.coeff n))

instance : Module ℂ (BesselSobolev T s) :=
  coeff_injective.module ℂ ⟨⟨coeff, coeff_zero⟩, coeff_add⟩ coeff_smul

/-- Linear map sending a `BesselSobolev` element to its coefficient sequence. -/
def coeffₗ : BesselSobolev T s →ₗ[ℂ] ℤ → ℂ := ⟨⟨coeff, coeff_add⟩, coeff_smul⟩

@[simp] theorem coeffₗ_apply (u : BesselSobolev T s) : coeffₗ u = u.coeff := by rfl

/-- Inverse map from `ℓ²(ℤ; ℂ)` dividing the `n`-th coordinate by `besselWeight T s n`. -/
def ofℓ2 (f : lp (fun _ : ℤ ↦ ℂ) 2) : BesselSobolev T s where
  coeff n := ((besselWeight T s n)⁻¹ : ℝ) * f n
  memℓp_besselWeight := by
    convert lp.memℓp f using 1; ext n
    have hw := Complex.ofReal_ne_zero.2 (besselWeight_pos hT.out s n).ne'
    push_cast; field_simp [hw]

@[simp, grind =] theorem coeff_ofℓ2 (f : lp (fun _ : ℤ ↦ ℂ) 2) (n : ℤ) :
    (ofℓ2 (T := T) (s := s) f).coeff n = ((besselWeight T s n)⁻¹ : ℝ) * f n := by rfl

/-- Linear equivalence with `ℓ²(ℤ; ℂ)` multiplying mode `n` by `besselWeight T s n`. -/
def toℓ2 : BesselSobolev T s ≃ₗ[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 where
  toFun u := ⟨fun n ↦ (besselWeight T s n : ℂ) * u.coeff n, u.memℓp_besselWeight⟩
  map_add' u v := by
    ext n
    change (besselWeight T s n : ℂ) * (u + v).coeff n =
      (besselWeight T s n : ℂ) * u.coeff n + (besselWeight T s n : ℂ) * v.coeff n
    rw [coeff_add, Pi.add_apply, mul_add]
  map_smul' c u := by
    ext n
    change (besselWeight T s n : ℂ) * (c • u).coeff n = c * ((besselWeight T s n : ℂ) * u.coeff n)
    rw [coeff_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm]
  invFun := ofℓ2
  left_inv u := by
    ext n
    have hw := Complex.ofReal_ne_zero.2 (besselWeight_pos hT.out s n).ne'
    simp only [coeff_ofℓ2, Complex.ofReal_inv]; field_simp [hw]
  right_inv f := by
    ext n
    have hw := Complex.ofReal_ne_zero.2 (besselWeight_pos hT.out s n).ne'
    change (besselWeight T s n : ℂ) * (((besselWeight T s n)⁻¹ : ℝ) * f n) = f n
    push_cast; field_simp [hw]

@[simp, grind =] theorem toℓ2_apply (u : BesselSobolev T s) (n : ℤ) :
    toℓ2 u n = (besselWeight T s n : ℂ) * u.coeff n := by rfl
@[simp] theorem toℓ2_symm_apply (f : lp (fun _ : ℤ ↦ ℂ) 2) :
    (toℓ2 (T := T) (s := s)).symm f = ofℓ2 f := by rfl

omit hT in
theorem memℓp_besselWeight_iff (c : ℤ → ℂ) :
    Memℓp (fun n ↦ (besselWeight T s n : ℂ) * c n) 2 ↔
      Summable fun n ↦ (besselWeight T s n * ‖c n‖) ^ 2 := by
  rw [memℓp_gen_iff (by norm_num)]; simp [abs_of_nonneg (besselWeight_nonneg T s _)]

instance : NormedAddCommGroup (BesselSobolev T s) :=
  NormedAddCommGroup.induced _ _ (toℓ2 : BesselSobolev T s ≃ₗ[ℂ] _) toℓ2.injective
instance : NormedSpace ℂ (BesselSobolev T s) :=
  NormedSpace.induced ℂ _ _ (toℓ2 : BesselSobolev T s ≃ₗ[ℂ] _)
instance : InnerProductSpace ℂ (BesselSobolev T s) :=
  InnerProductSpace.induced (toℓ2 : BesselSobolev T s ≃ₗ[ℂ] _)

@[simp, grind =] theorem coeff_real_smul (r : ℝ) (u : BesselSobolev T s) :
    (r • u).coeff = r • u.coeff := by
  rw [← Complex.coe_smul, coeff_smul]; exact funext fun n ↦ Complex.coe_smul r (u.coeff n)

@[simp] theorem norm_toℓ2 (u : BesselSobolev T s) : ‖toℓ2 u‖ = ‖u‖ := by rfl
@[simp] theorem inner_toℓ2 (u v : BesselSobolev T s) :
    inner ℂ (toℓ2 u) (toℓ2 v) = inner ℂ u v := by rfl

/-- The linear isometric equivalence `H^s(AddCircle T; ℂ) ≃ₗᵢ[ℂ] ℓ²(ℤ; ℂ)` given by multiplication
by `besselWeight T s`. -/
def toℓ2ₗᵢ : BesselSobolev T s ≃ₗᵢ[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 := { toℓ2 with norm_map' := norm_toℓ2 }

@[simp] theorem coe_toℓ2ₗᵢ : ⇑(toℓ2ₗᵢ : BesselSobolev T s ≃ₗᵢ[ℂ] _) = toℓ2 := by rfl
@[simp] theorem coe_toℓ2ₗᵢ_symm : ⇑(toℓ2ₗᵢ : BesselSobolev T s ≃ₗᵢ[ℂ] _).symm = toℓ2.symm := by rfl

instance : CompleteSpace (BesselSobolev T s) :=
  (toℓ2ₗᵢ (T := T) (s := s)).toIsometryEquiv.completeSpace_iff.2 inferInstance

/-- Series representation of the inner product on `BesselSobolev T s`. -/
theorem hasSum_inner (u v : BesselSobolev T s) :
    HasSum (fun n ↦ ((T * (1 + besselFreq T n ^ 2) ^ s : ℝ) : ℂ) * (star (u.coeff n) * v.coeff n))
      (inner ℂ u v) := by
  have h := lp.hasSum_inner (𝕜 := ℂ) (toℓ2 u) (toℓ2 v)
  rw [inner_toℓ2] at h
  refine h.congr_fun fun n ↦ ?_
  have hc : (besselWeight T s n : ℂ) * (besselWeight T s n : ℂ) =
      ((T * (1 + besselFreq T n ^ 2) ^ s : ℝ) : ℂ) := by
    exact_mod_cast (sq (besselWeight T s n)).symm.trans (besselWeight_sq hT.out.le s n)
  simp only [toℓ2_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal, ← RCLike.star_def]
  symm
  calc (besselWeight T s n : ℂ) * v.coeff n * ((besselWeight T s n : ℂ) * star (u.coeff n))
      = ((besselWeight T s n : ℂ) * (besselWeight T s n : ℂ)) * (star (u.coeff n) * v.coeff n) :=
        by ring
    _ = ((T * (1 + besselFreq T n ^ 2) ^ s : ℝ) : ℂ) * (star (u.coeff n) * v.coeff n) := by
        rw [hc]

theorem inner_eq_tsum (u v : BesselSobolev T s) :
    inner ℂ u v =
      ∑' n, ((T * (1 + besselFreq T n ^ 2) ^ s : ℝ) : ℂ) * (star (u.coeff n) * v.coeff n) :=
  (hasSum_inner u v).tsum_eq.symm

theorem hasSum_sq_besselWeight_mul_norm_coeff (u : BesselSobolev T s) :
    HasSum (fun n ↦ (besselWeight T s n * ‖u.coeff n‖) ^ 2) (‖u‖ ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) (toℓ2 u)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, toℓ2_apply, norm_mul, Complex.norm_real,
    norm_besselWeight, norm_toℓ2] using h

/-- Series representation of the squared norm on `BesselSobolev T s`. -/
theorem hasSum_norm_sq (u : BesselSobolev T s) :
    HasSum (fun n ↦ T * (1 + besselFreq T n ^ 2) ^ s * ‖u.coeff n‖ ^ 2) (‖u‖ ^ 2) := by
  convert hasSum_sq_besselWeight_mul_norm_coeff u using 2 with n
  rw [mul_pow, besselWeight_sq hT.out.le]

theorem norm_sq_eq_tsum (u : BesselSobolev T s) :
    ‖u‖ ^ 2 = ∑' n, T * (1 + besselFreq T n ^ 2) ^ s * ‖u.coeff n‖ ^ 2 :=
  (hasSum_norm_sq u).tsum_eq.symm

theorem norm_le_of_forall_le {u : BesselSobolev T s} {v : BesselSobolev T t} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ n, besselWeight T t n * ‖v.coeff n‖ ≤ C * (besselWeight T s n * ‖u.coeff n‖)) :
    ‖v‖ ≤ C * ‖u‖ := by
  have hle : ‖v‖ ^ 2 ≤ (C * ‖u‖) ^ 2 := by
    rw [mul_pow]
    refine hasSum_le (fun n ↦ ?_) (hasSum_sq_besselWeight_mul_norm_coeff v)
      ((hasSum_sq_besselWeight_mul_norm_coeff u).mul_left (C ^ 2))
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (besselWeight_nonneg T t n) (norm_nonneg _)) (h n) 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _)) two_ne_zero).1 hle

theorem memℓp_of_forall_le {u : BesselSobolev T s} {c : ℤ → ℂ} {C : ℝ}
    (h : ∀ n, besselWeight T t n * ‖c n‖ ≤ C * (besselWeight T s n * ‖u.coeff n‖)) :
    Memℓp (fun n ↦ (besselWeight T t n : ℂ) * c n) 2 := by
  refine (u.memℓp_besselWeight.const_smul C).mono' fun n ↦ ?_
  simp only [Pi.smul_apply, norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (besselWeight_nonneg T t n), abs_of_nonneg (besselWeight_nonneg T s n)]
  exact (h n).trans (mul_le_mul_of_nonneg_right (le_abs_self C)
    (mul_nonneg (besselWeight_nonneg T s n) (norm_nonneg _)))

theorem norm_coeff_le (u : BesselSobolev T s) (n : ℤ) :
    ‖u.coeff n‖ ≤ (besselWeight T s n)⁻¹ * ‖u‖ := by
  have h := lp.norm_apply_le_norm (by norm_num) (toℓ2 u) n
  rw [toℓ2_apply, norm_mul, Complex.norm_real, norm_besselWeight, norm_toℓ2] at h
  exact (le_inv_mul_iff₀ (besselWeight_pos hT.out s n)).2 h

/-- Continuous linear evaluation of the `n`-th Fourier coefficient on `BesselSobolev T s`. -/
def coeffCLM (n : ℤ) : BesselSobolev T s →L[ℂ] ℂ :=
  (LinearMap.proj n ∘ₗ coeffₗ).mkContinuous (besselWeight T s n)⁻¹ fun u ↦ by
    simpa using norm_coeff_le u n

@[simp, grind =] theorem coeffCLM_apply (n : ℤ) (u : BesselSobolev T s) :
    coeffCLM n u = u.coeff n := by rfl

omit hT in
private theorem besselWeight_mul_piSingle (n m : ℤ) (c : ℂ) :
    (besselWeight T s m : ℂ) * Pi.single (M := fun _ : ℤ ↦ ℂ) n c m =
      lp.single (E := fun _ : ℤ ↦ ℂ) 2 n ((besselWeight T s n : ℂ) * c) m := by
  rcases eq_or_ne m n with rfl | hm <;> simp [*]

/-- The single Fourier mode `c e^{2π i n x / T}` in `BesselSobolev T s`. -/
def single (n : ℤ) (c : ℂ) : BesselSobolev T s where
  coeff := Pi.single n c
  memℓp_besselWeight := by
    convert lp.memℓp (lp.single (E := fun _ : ℤ ↦ ℂ) 2 n ((besselWeight T s n : ℂ) * c)) using 1
    exact funext fun m ↦ besselWeight_mul_piSingle n m c

@[simp, grind =] theorem coeff_single (n : ℤ) (c : ℂ) :
    (single (T := T) (s := s) n c).coeff = Pi.single n c := by rfl

@[simp] theorem toℓ2_single (n : ℤ) (c : ℂ) :
    toℓ2 (single (T := T) (s := s) n c) = lp.single 2 n ((besselWeight T s n : ℂ) * c) :=
  lp.ext <| funext fun m ↦ besselWeight_mul_piSingle n m c

@[simp] theorem norm_single (n : ℤ) (c : ℂ) :
    ‖single (T := T) (s := s) n c‖ = besselWeight T s n * ‖c‖ := by
  rw [← norm_toℓ2, toℓ2_single, lp.norm_single (by norm_num), norm_mul, Complex.norm_real,
    norm_besselWeight]

/-! ### Canonical bridge with `TauCeti.CircleSobolev` -/

section CircleSobolevBridge

private theorem weight_mul_norm_le_besselWeight (s : ℝ) (u : BesselSobolev T s) (n : ℤ) :
    (TauCeti.CircleSobolev.weight s n * ‖u.coeff n‖) ^ 2 ≤
      (besselWeightLowerConst T s)⁻¹ ^ 2 * (besselWeight T s n * ‖u.coeff n‖) ^ 2 := by
  have hpos := besselWeightLowerConst_pos hT.out s
  have hpt : TauCeti.CircleSobolev.weight s n * ‖u.coeff n‖ ≤
      (besselWeightLowerConst T s)⁻¹ * (besselWeight T s n * ‖u.coeff n‖) := by
    rw [le_inv_mul_iff₀ hpos, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (besselWeight_bounds hT.out s n).1 (norm_nonneg _)
  rw [← mul_pow]
  exact pow_le_pow_left₀
    (mul_nonneg (TauCeti.CircleSobolev.weight_nonneg s n) (norm_nonneg _)) hpt 2

private def toCircleSobolevFun (s : ℝ) (u : BesselSobolev T s) :
    TauCeti.CircleSobolev s ℂ where
  coeff := u.coeff
  memℓp_weight_smul_coeff :=
    (TauCeti.CircleSobolev.memℓp_weight_smul_iff _).2 <|
      Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
        (weight_mul_norm_le_besselWeight (T := T) s u)
        ((hasSum_sq_besselWeight_mul_norm_coeff u).summable.mul_left _)

private def toCircleSobolevCLM (s : ℝ) :
    BesselSobolev T s →L[ℂ] TauCeti.CircleSobolev s ℂ :=
  LinearMap.mkContinuous
    { toFun := toCircleSobolevFun (T := T) s
      map_add' u v := TauCeti.CircleSobolev.ext (coeff_add u v)
      map_smul' c u := TauCeti.CircleSobolev.ext (coeff_smul c u) }
    (besselWeightLowerConst T s)⁻¹
    (fun u ↦ by
      have hpos := besselWeightLowerConst_pos hT.out s
      have hle : ‖toCircleSobolevFun (T := T) s u‖ ^ 2 ≤
          ((besselWeightLowerConst T s)⁻¹ * ‖u‖) ^ 2 := by
        rw [mul_pow]
        exact hasSum_le (weight_mul_norm_le_besselWeight (T := T) s u)
          (TauCeti.CircleSobolev.hasSum_sq_weight_mul_norm_coeff (toCircleSobolevFun (T := T) s u))
          ((hasSum_sq_besselWeight_mul_norm_coeff u).mul_left _)
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hle)

private theorem besselWeight_mul_norm_le_weight (s : ℝ)
    (a : TauCeti.CircleSobolev s ℂ) (n : ℤ) :
    (besselWeight T s n * ‖a.coeff n‖) ^ 2 ≤
      besselWeightUpperConst T s ^ 2 * (TauCeti.CircleSobolev.weight s n * ‖a.coeff n‖) ^ 2 := by
  have hpt : besselWeight T s n * ‖a.coeff n‖ ≤
      besselWeightUpperConst T s * (TauCeti.CircleSobolev.weight s n * ‖a.coeff n‖) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (besselWeight_bounds hT.out s n).2 (norm_nonneg _)
  rw [← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (besselWeight_nonneg T s n) (norm_nonneg _)) hpt 2

private def ofCircleSobolevFun (s : ℝ) (a : TauCeti.CircleSobolev s ℂ) :
    BesselSobolev T s where
  coeff := a.coeff
  memℓp_besselWeight :=
    (memℓp_besselWeight_iff _).2 <|
      Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
        (besselWeight_mul_norm_le_weight (T := T) s a)
        ((TauCeti.CircleSobolev.hasSum_sq_weight_mul_norm_coeff a).summable.mul_left _)

private def ofCircleSobolevCLM (s : ℝ) :
    TauCeti.CircleSobolev s ℂ →L[ℂ] BesselSobolev T s :=
  LinearMap.mkContinuous
    { toFun := ofCircleSobolevFun (T := T) s
      map_add' _ _ := BesselSobolev.ext rfl
      map_smul' _ _ := BesselSobolev.ext rfl }
    (besselWeightUpperConst T s)
    (fun a ↦ by
      have hpos := besselWeightUpperConst_pos hT.out s
      have hle : ‖ofCircleSobolevFun (T := T) s a‖ ^ 2 ≤
          (besselWeightUpperConst T s * ‖a‖) ^ 2 := by
        rw [mul_pow]
        exact hasSum_le (besselWeight_mul_norm_le_weight (T := T) s a)
          (hasSum_sq_besselWeight_mul_norm_coeff (ofCircleSobolevFun (T := T) s a))
          ((TauCeti.CircleSobolev.hasSum_sq_weight_mul_norm_coeff a).mul_left _)
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hle)

variable (T) in
/-- Canonical continuous linear equivalence between `BesselSobolev T s` and
`TauCeti.CircleSobolev s ℂ` acting as the identity on Fourier coefficients. -/
def toCircleSobolevCLE (s : ℝ) :
    BesselSobolev T s ≃L[ℂ] TauCeti.CircleSobolev s ℂ :=
  ContinuousLinearEquiv.equivOfInverse (toCircleSobolevCLM (T := T) s)
    (ofCircleSobolevCLM (T := T) s)
    (fun _ ↦ BesselSobolev.ext rfl) (fun _ ↦ TauCeti.CircleSobolev.ext rfl)

end CircleSobolevBridge

@[simp, grind =] theorem coeff_toCircleSobolevCLE (u : BesselSobolev T s) (n : ℤ) :
    (toCircleSobolevCLE T s u).coeff n = u.coeff n := by rfl

@[simp, grind =] theorem coeff_toCircleSobolevCLE_symm (a : TauCeti.CircleSobolev s ℂ) (n : ℤ) :
    ((toCircleSobolevCLE T s).symm a).coeff n = a.coeff n := by rfl

/-! ### Conjugate-linear reality involution -/

private theorem hasSum_sq_conj_neg (u : BesselSobolev T s) :
    HasSum (fun n ↦ (besselWeight T s n * ‖star (u.coeff (-n))‖) ^ 2) (‖u‖ ^ 2) := by
  have h := (Equiv.neg ℤ).hasSum_iff.2 (hasSum_sq_besselWeight_mul_norm_coeff u)
  simpa only [Function.comp_def, Equiv.neg_apply, besselWeight_neg_right, norm_star] using h

private def conjStarFun (u : BesselSobolev T s) : BesselSobolev T s where
  coeff n := star (u.coeff (-n))
  memℓp_besselWeight := (memℓp_besselWeight_iff _).2 (hasSum_sq_conj_neg u).summable

/-- Conjugate-linear isometric involution `(conjStarₗᵢ u).coeff n = star (u.coeff (-n))`
corresponding to pointwise complex conjugation of functions on `AddCircle T`. -/
def conjStarₗᵢ : BesselSobolev T s ≃ₗᵢ⋆[ℂ] BesselSobolev T s where
  toFun := conjStarFun
  invFun := conjStarFun
  map_add' u v := BesselSobolev.ext <| funext fun n ↦ by simp [conjStarFun]
  map_smul' c u := BesselSobolev.ext <| funext fun n ↦ by simp [conjStarFun, RCLike.star_def]
  left_inv u := BesselSobolev.ext <| funext fun n ↦ by simp [conjStarFun]
  right_inv u := BesselSobolev.ext <| funext fun n ↦ by simp [conjStarFun]
  norm_map' u := by
    have h := (hasSum_sq_besselWeight_mul_norm_coeff (conjStarFun u)).unique (hasSum_sq_conj_neg u)
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

@[simp, grind =] theorem coeff_conjStarₗᵢ (u : BesselSobolev T s) (n : ℤ) :
    (conjStarₗᵢ u).coeff n = star (u.coeff (-n)) := by rfl

@[simp] theorem conjStarₗᵢ_conjStarₗᵢ (u : BesselSobolev T s) : conjStarₗᵢ (conjStarₗᵢ u) = u :=
  conjStarₗᵢ.left_inv u

@[simp] theorem conjStarₗᵢ_symm :
    (conjStarₗᵢ : BesselSobolev T s ≃ₗᵢ⋆[ℂ] BesselSobolev T s).symm = conjStarₗᵢ :=
  LinearIsometryEquiv.ext fun _ ↦ rfl

theorem inner_conjStarₗᵢ (u v : BesselSobolev T s) :
    inner ℂ (conjStarₗᵢ u) (conjStarₗᵢ v) = star (inner ℂ u v) := by
  have h1 := ((Equiv.neg ℤ).hasSum_iff.2 (hasSum_inner u v)).star
  refine (hasSum_inner (conjStarₗᵢ u) (conjStarₗᵢ v)).unique (h1.congr_fun fun n ↦ ?_)
  simp only [Function.comp_def, Equiv.neg_apply, besselFreq_sq_neg, coeff_conjStarₗᵢ,
    star_mul', Complex.star_def, Complex.conj_ofReal]

/-! ### Continuous inclusions, Rellich compactness, and Hölder interpolation -/

private theorem besselWeight_mul_norm_le_of_le (h : t ≤ s) (u : BesselSobolev T s) (n : ℤ) :
    besselWeight T t n * ‖u.coeff n‖ ≤ 1 * (besselWeight T s n * ‖u.coeff n‖) := by
  rw [one_mul]
  exact mul_le_mul_of_nonneg_right (besselWeight_le_besselWeight T h n) (norm_nonneg _)

/-- Contractive inclusion `BesselSobolev T s →L[ℂ] BesselSobolev T t` for `t ≤ s`. -/
def inclusion (h : t ≤ s) : BesselSobolev T s →L[ℂ] BesselSobolev T t :=
  LinearMap.mkContinuous
    { toFun u := ⟨u.coeff, memℓp_of_forall_le (besselWeight_mul_norm_le_of_le h u)⟩
      map_add' _ _ := BesselSobolev.ext rfl
      map_smul' _ _ := BesselSobolev.ext rfl }
    1 fun u ↦ norm_le_of_forall_le zero_le_one (besselWeight_mul_norm_le_of_le h u)

@[simp, grind =] theorem coeff_inclusion (h : t ≤ s) (u : BesselSobolev T s) (n : ℤ) :
    (inclusion h u).coeff n = u.coeff n := by rfl

@[simp] theorem inclusion_refl (u : BesselSobolev T s) : inclusion le_rfl u = u :=
  BesselSobolev.ext (funext fun _ ↦ coeff_inclusion le_rfl u _)

@[simp] theorem inclusion_inclusion {r : ℝ} (h₁ : r ≤ t) (h₂ : t ≤ s) (u : BesselSobolev T s) :
    inclusion h₁ (inclusion h₂ u) = inclusion (h₁.trans h₂) u :=
  BesselSobolev.ext (funext fun _ ↦ by simp)

theorem inclusion_injective (h : t ≤ s) : Function.Injective (inclusion (T := T) h) :=
  fun _ _ hab ↦ BesselSobolev.ext <| funext fun n ↦ by simpa using congrArg (·.coeff n) hab

theorem norm_inclusion_le (h : t ≤ s) (u : BesselSobolev T s) : ‖inclusion h u‖ ≤ ‖u‖ := by
  simpa using norm_le_of_forall_le zero_le_one (fun n ↦ by
    simpa [coeff_inclusion] using besselWeight_mul_norm_le_of_le h u n)

/-- **Rellich–Kondrachov compactness**: for `t < s`, the inclusion
`BesselSobolev T s →L[ℂ] BesselSobolev T t` is a compact operator. -/
theorem isCompactOperator_inclusion (h : t < s) :
    IsCompactOperator (inclusion (T := T) h.le) := by
  have hcomp : ⇑(inclusion (T := T) h.le) =
      ⇑(toCircleSobolevCLE T t).symm.toContinuousLinearMap ∘
        ⇑(TauCeti.CircleSobolev.inclusion (E := ℂ) h.le) ∘
        ⇑(toCircleSobolevCLE T s).toContinuousLinearMap := by
    funext u; ext n; simp
  rw [hcomp]
  exact ((TauCeti.CircleSobolev.isCompactOperator_inclusion (E := ℂ) h).comp_clm
    (toCircleSobolevCLE T s).toContinuousLinearMap).clm_comp
    (toCircleSobolevCLE T t).symm.toContinuousLinearMap

/-- **Logarithmic convexity (Hölder interpolation)** on `BesselSobolev`. -/
theorem norm_inclusion_le_pow {s₀ s s₁ θ : ℝ} (hs₀ : s₀ ≤ s) (hs₁ : s ≤ s₁)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (hs : s = (1 - θ) * s₀ + θ * s₁) (u : BesselSobolev T s₁) :
    ‖inclusion hs₁ u‖ ≤ ‖inclusion (hs₀.trans hs₁) u‖ ^ (1 - θ) * ‖u‖ ^ θ := by
  rcases eq_or_lt_of_le hθ₀ with rfl | hθ₀_pos
  · have hs' : s = s₀ := by linarith
    subst hs'; simp
  rcases eq_or_lt_of_le hθ₁ with rfl | hθ₁_lt
  · have hs' : s = s₁ := by linarith
    subst hs'; simp
  have h1θ_pos : 0 < 1 - θ := sub_pos.2 hθ₁_lt
  have hpq : (1 / (1 - θ)).HolderConjugate (1 / θ) := by
    rw [Real.holderConjugate_iff]
    exact ⟨by rw [lt_div_iff₀ h1θ_pos]; linarith, by field_simp; ring⟩
  set w := fun r (n : ℤ) ↦ (besselWeight T r n * ‖u.coeff n‖) ^ 2
  have hw0 (r : ℝ) (n : ℤ) : 0 ≤ w r n := sq_nonneg _
  have hf_sum : Summable fun n ↦ (w s₀ n ^ (1 - θ)) ^ (1 / (1 - θ)) := by
    refine ((hasSum_sq_besselWeight_mul_norm_coeff
      (inclusion (hs₀.trans hs₁) u)).summable).congr fun n ↦ ?_
    simp only [coeff_inclusion, ← Real.rpow_mul (hw0 s₀ n), mul_one_div_cancel h1θ_pos.ne',
      Real.rpow_one, w]
  have hg_sum : Summable fun n ↦ (w s₁ n ^ θ) ^ (1 / θ) := by
    refine (hasSum_sq_besselWeight_mul_norm_coeff u).summable.congr fun n ↦ ?_
    simp only [← Real.rpow_mul (hw0 s₁ n), mul_one_div_cancel hθ₀_pos.ne', Real.rpow_one, w]
  obtain ⟨_, hholder⟩ := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg hpq
    (fun n ↦ Real.rpow_nonneg (hw0 s₀ n) _) (fun n ↦ Real.rpow_nonneg (hw0 s₁ n) _) hf_sum hg_sum
  have hfg (n : ℤ) : w s₀ n ^ (1 - θ) * w s₁ n ^ θ = w s n := by
    dsimp only [w]
    rcases eq_or_lt_of_le (norm_nonneg (u.coeff n)) with h0 | hpos
    · simp [← h0, Real.zero_rpow h1θ_pos.ne']
    · have hb (r : ℝ) : (besselWeight T r n * ‖u.coeff n‖) ^ 2 =
          T * (1 + besselFreq T n ^ 2) ^ r * ‖u.coeff n‖ ^ 2 := by
        rw [mul_pow, besselWeight_sq hT.out.le]
      rw [hb s₀, hb s₁, hb s]
      have hbase := one_add_besselFreq_sq_pos T n
      have hu2 : 0 < ‖u.coeff n‖ ^ 2 := sq_pos_of_pos hpos
      rw [Real.mul_rpow (by positivity [hT.out.le]) hu2.le,
        Real.mul_rpow hT.out.le (Real.rpow_nonneg hbase.le s₀),
        Real.mul_rpow (by positivity [hT.out.le]) hu2.le,
        Real.mul_rpow hT.out.le (Real.rpow_nonneg hbase.le s₁)]
      have hT1 : T ^ (1 - θ) * T ^ θ = T := by
        rw [← Real.rpow_add hT.out]; ring_nf; exact Real.rpow_one T
      have hW : ((1 + besselFreq T n ^ 2) ^ s₀) ^ (1 - θ) *
          ((1 + besselFreq T n ^ 2) ^ s₁) ^ θ = (1 + besselFreq T n ^ 2) ^ s := by
        rw [← Real.rpow_mul hbase.le, ← Real.rpow_mul hbase.le, ← Real.rpow_add hbase, hs]; ring_nf
      have hU : (‖u.coeff n‖ ^ 2) ^ (1 - θ) * (‖u.coeff n‖ ^ 2) ^ θ = ‖u.coeff n‖ ^ 2 := by
        rw [← Real.rpow_add hu2]; ring_nf; exact Real.rpow_one _
      calc T ^ (1 - θ) * ((1 + besselFreq T n ^ 2) ^ s₀) ^ (1 - θ) * (‖u.coeff n‖ ^ 2) ^ (1 - θ) *
            (T ^ θ * ((1 + besselFreq T n ^ 2) ^ s₁) ^ θ * (‖u.coeff n‖ ^ 2) ^ θ)
          = (T ^ (1 - θ) * T ^ θ) *
              (((1 + besselFreq T n ^ 2) ^ s₀) ^ (1 - θ) * ((1 + besselFreq T n ^ 2) ^ s₁) ^ θ) *
              ((‖u.coeff n‖ ^ 2) ^ (1 - θ) * (‖u.coeff n‖ ^ 2) ^ θ) := by ring
        _ = T * (1 + besselFreq T n ^ 2) ^ s * ‖u.coeff n‖ ^ 2 := by rw [hT1, hW, hU]
  have hsq : ‖inclusion hs₁ u‖ ^ 2 ≤ (‖inclusion (hs₀.trans hs₁) u‖ ^ (1 - θ) * ‖u‖ ^ θ) ^ 2 := by
    rw [← (hasSum_sq_besselWeight_mul_norm_coeff (inclusion hs₁ u)).tsum_eq]
    have hlhs : (∑' n, (besselWeight T s n * ‖(inclusion hs₁ u).coeff n‖) ^ 2) =
        ∑' n, w s₀ n ^ (1 - θ) * w s₁ n ^ θ :=
      tsum_congr fun n ↦ by rw [coeff_inclusion, hfg]
    rw [hlhs]
    refine hholder.trans_eq ?_
    have ht0 : (∑' n, (w s₀ n ^ (1 - θ)) ^ (1 / (1 - θ))) = ‖inclusion (hs₀.trans hs₁) u‖ ^ 2 := by
      rw [← (hasSum_sq_besselWeight_mul_norm_coeff (inclusion (hs₀.trans hs₁) u)).tsum_eq]
      refine tsum_congr fun n ↦ ?_
      rw [← Real.rpow_mul (hw0 s₀ n), mul_one_div_cancel h1θ_pos.ne', Real.rpow_one,
        coeff_inclusion]
    have ht1 : (∑' n, (w s₁ n ^ θ) ^ (1 / θ)) = ‖u‖ ^ 2 := by
      rw [← (hasSum_sq_besselWeight_mul_norm_coeff u).tsum_eq]
      exact tsum_congr fun n ↦ by
        rw [← Real.rpow_mul (hw0 s₁ n), mul_one_div_cancel hθ₀_pos.ne', Real.rpow_one]
    rw [ht0, ht1, one_div_one_div, one_div_one_div, mul_pow,
      ← Real.rpow_natCast (‖inclusion (hs₀.trans hs₁) u‖ ^ (1 - θ)) 2,
      ← Real.rpow_natCast (‖u‖ ^ θ) 2, ← Real.rpow_natCast ‖inclusion (hs₀.trans hs₁) u‖ 2,
      ← Real.rpow_natCast ‖u‖ 2, ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _),
      ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _)]
    ring_nf
  exact (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))
    two_ne_zero).1 hsq

/-! ### Isometric identification with `L²(AddCircle T, volume)` at `s = 0` -/

private theorem eventually_haar_iff_volume {P : AddCircle T → Prop} :
    (∀ᵐ x ∂(haarAddCircle (T := T)), P x) ↔ ∀ᵐ x ∂(volume : Measure (AddCircle T)), P x := by
  have hsmul : (volume : Measure (AddCircle T)) = Real.toNNReal T • haarAddCircle := by
    rw [volume_eq_smul_haarAddCircle, ENNReal.ofReal]; rfl
  rw [hsmul]
  exact (Measure.ae_smul_measure_iff (R := ℝ≥0) (Real.toNNReal_pos.2 hT.out).ne').symm

private theorem memLp_volume_of_haar {𝕜 : Type*} [RCLike 𝕜] {f : AddCircle T → 𝕜}
    (hf : MemLp f 2 (haarAddCircle (T := T))) :
    MemLp f 2 (volume : Measure (AddCircle T)) := by
  rw [volume_eq_smul_haarAddCircle]; exact hf.smul_measure ENNReal.ofReal_ne_top

private theorem memLp_haar_of_volume {𝕜 : Type*} [RCLike 𝕜] {f : AddCircle T → 𝕜}
    (hf : MemLp f 2 (volume : Measure (AddCircle T))) :
    MemLp f 2 (haarAddCircle (T := T)) := by
  rw [volume_eq_smul_haarAddCircle] at hf
  have h := hf.smul_measure (c := (ENNReal.ofReal T)⁻¹)
    (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hT.out).ne')
  rwa [smul_smul, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hT.out).ne'
    ENNReal.ofReal_ne_top, one_smul] at h

private theorem eLpNorm_volume_eq_sqrt_mul_haar {𝕜 : Type*} [RCLike 𝕜] (f : AddCircle T → 𝕜) :
    eLpNorm f 2 (volume : Measure (AddCircle T)) =
      ENNReal.ofReal (Real.sqrt T) * eLpNorm f 2 (haarAddCircle (T := T)) := by
  rw [volume_eq_smul_haarAddCircle,
    eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_pos.2 hT.out).ne', smul_eq_mul]
  congr 1
  have hexp : ((1 : ℝ≥0∞) / 2).toReal = (1 / 2 : ℝ) := by simp
  rw [hexp, Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg hT.out.le (by positivity)]

private def haarToVolumeLpEquiv (𝕜 : Type*) [RCLike 𝕜] :
    Lp 𝕜 2 (haarAddCircle (T := T)) ≃ₗ[𝕜] Lp 𝕜 2 (volume : Measure (AddCircle T)) where
  toFun f := (memLp_volume_of_haar (Lp.memLp f)).toLp f
  invFun g := (memLp_haar_of_volume (Lp.memLp g)).toLp g
  map_add' f g := Lp.ext <| by
    filter_upwards [(memLp_volume_of_haar (Lp.memLp (f + g))).coeFn_toLp,
      eventually_haar_iff_volume.1 (Lp.coeFn_add f g),
      (memLp_volume_of_haar (Lp.memLp f)).coeFn_toLp,
      (memLp_volume_of_haar (Lp.memLp g)).coeFn_toLp,
      Lp.coeFn_add ((memLp_volume_of_haar (Lp.memLp f)).toLp f)
        ((memLp_volume_of_haar (Lp.memLp g)).toLp g)] with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h5, Pi.add_apply, h3, h4]
  map_smul' c f := Lp.ext <| by
    filter_upwards [(memLp_volume_of_haar (Lp.memLp (c • f))).coeFn_toLp,
      eventually_haar_iff_volume.1 (Lp.coeFn_smul c f),
      (memLp_volume_of_haar (Lp.memLp f)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_volume_of_haar (Lp.memLp f)).toLp f)] with x h1 h2 h3 h4
    simp only [RingHom.id_apply]
    rw [h1, h2, Pi.smul_apply, h4, Pi.smul_apply, h3]
  left_inv f := Lp.ext <| by
    set fv := (memLp_volume_of_haar (Lp.memLp f)).toLp f
    exact (memLp_haar_of_volume (Lp.memLp fv)).coeFn_toLp.trans
      (eventually_haar_iff_volume.2 (memLp_volume_of_haar (Lp.memLp f)).coeFn_toLp)
  right_inv g := Lp.ext <| by
    set gh := (memLp_haar_of_volume (Lp.memLp g)).toLp g
    exact (memLp_volume_of_haar (Lp.memLp gh)).coeFn_toLp.trans
      (eventually_haar_iff_volume.1 (memLp_haar_of_volume (Lp.memLp g)).coeFn_toLp)

private theorem coeFn_haarToVolumeLpEquiv {𝕜 : Type*} [RCLike 𝕜]
    (f : Lp 𝕜 2 (haarAddCircle (T := T))) :
    (haarToVolumeLpEquiv (T := T) 𝕜 f : AddCircle T → 𝕜) =ᵐ[haarAddCircle] f := by
  have hv : (haarToVolumeLpEquiv (T := T) 𝕜 f : AddCircle T → 𝕜) =ᵐ[volume] f :=
    (memLp_volume_of_haar (Lp.memLp f)).coeFn_toLp
  exact eventually_haar_iff_volume.2 hv

private theorem coeFn_haarToVolumeLpEquiv_symm {𝕜 : Type*} [RCLike 𝕜]
    (g : Lp 𝕜 2 (volume : Measure (AddCircle T))) :
    ((haarToVolumeLpEquiv (T := T) 𝕜).symm g : AddCircle T → 𝕜) =ᵐ[haarAddCircle] g :=
  (memLp_haar_of_volume (Lp.memLp g)).coeFn_toLp

private theorem norm_haarToVolumeLpEquiv {𝕜 : Type*} [RCLike 𝕜]
    (f : Lp 𝕜 2 (haarAddCircle (T := T))) :
    ‖haarToVolumeLpEquiv (T := T) 𝕜 f‖ = Real.sqrt T * ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  have hae : (haarToVolumeLpEquiv (T := T) 𝕜 f : AddCircle T → 𝕜) =ᵐ[volume] f :=
    (memLp_volume_of_haar (Lp.memLp f)).coeFn_toLp
  rw [eLpNorm_congr_ae hae, eLpNorm_volume_eq_sqrt_mul_haar, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg T)]

/-- Linear isometric isomorphism between `BesselSobolev T 0` and
`Lp ℂ 2 (volume : Measure (AddCircle T))`, sending `u` to the `L²` sum of its Fourier series. -/
def toLpₗᵢ : BesselSobolev T 0 ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (AddCircle T)) where
  toLinearEquiv :=
    (toCircleSobolevCLE T 0).toLinearEquiv.trans
      ((TauCeti.CircleSobolev.toLpₗᵢ T).toLinearEquiv.trans (haarToVolumeLpEquiv ℂ))
  norm_map' u := by
    dsimp only [LinearEquiv.trans_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
      LinearIsometryEquiv.coe_toLinearEquiv]
    rw [norm_haarToVolumeLpEquiv, LinearIsometryEquiv.norm_map]
    have hsq : (Real.sqrt T * ‖toCircleSobolevCLE T 0 u‖) ^ 2 = ‖u‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hT.out.le]
      refine ((TauCeti.CircleSobolev.hasSum_norm_sq (toCircleSobolevCLE T 0 u)).mul_left T).unique
        ?_
      convert hasSum_norm_sq u using 2 with n
      simp [coeff_toCircleSobolevCLE]
    exact (pow_left_inj₀ (by positivity) (norm_nonneg _) two_ne_zero).1 hsq

@[simp, grind =] theorem fourierCoeff_toLpₗᵢ (u : BesselSobolev T 0) (n : ℤ) :
    fourierCoeff (toLpₗᵢ u) n = u.coeff n := by
  have hae := coeFn_haarToVolumeLpEquiv
    (TauCeti.CircleSobolev.toLpₗᵢ T (toCircleSobolevCLE T 0 u))
  rw [toLpₗᵢ, LinearIsometryEquiv.coe_mk, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    ContinuousLinearEquiv.coe_toLinearEquiv, LinearIsometryEquiv.coe_toLinearEquiv,
    fourierCoeff_congr_ae hae, TauCeti.CircleSobolev.fourierCoeff_toLpₗᵢ,
    coeff_toCircleSobolevCLE]

@[simp, grind =] theorem coeff_toLpₗᵢ_symm (f : Lp ℂ 2 (volume : Measure (AddCircle T))) (n : ℤ) :
    (toLpₗᵢ.symm f).coeff n = fourierCoeff f n := by
  rw [← fourierCoeff_toLpₗᵢ (toLpₗᵢ.symm f) n, LinearIsometryEquiv.apply_symm_apply]

theorem norm_toLpₗᵢ (u : BesselSobolev T 0) : ‖toLpₗᵢ u‖ = ‖u‖ := toLpₗᵢ.norm_map u

/-! ### Supercritical continuous representatives for `s > 1 / 2` -/

/-- Continuous embedding `BesselSobolev T s →L[ℂ] C(AddCircle T, ℂ)` for `s > 1 / 2` via the
uniformly convergent Fourier series. -/
def toContinuousMap (hs : 1 / 2 < s) : BesselSobolev T s →L[ℂ] C(AddCircle T, ℂ) :=
  (TauCeti.CircleSobolev.toContinuousMap T hs).comp (toCircleSobolevCLE T s).toContinuousLinearMap

theorem toContinuousMap_def (hs : 1 / 2 < s) :
    toContinuousMap (T := T) hs =
      (TauCeti.CircleSobolev.toContinuousMap T hs).comp
        (toCircleSobolevCLE T s).toContinuousLinearMap := by rfl

theorem hasSum_toContinuousMap_apply (hs : 1 / 2 < s) (u : BesselSobolev T s) (x : AddCircle T) :
    HasSum (fun n ↦ fourier n x * u.coeff n) (toContinuousMap hs u x) := by
  have h := (TauCeti.CircleSobolev.hasSum_toContinuousMap T hs (toCircleSobolevCLE T s u)).mapL
    (ContinuousMap.evalCLM ℂ x)
  exact h.congr_fun fun n ↦ by simp

theorem toContinuousMap_apply (hs : 1 / 2 < s) (u : BesselSobolev T s) (x : AddCircle T) :
    toContinuousMap hs u x = ∑' n, fourier n x * u.coeff n :=
  (hasSum_toContinuousMap_apply hs u x).tsum_eq.symm

@[simp, grind =] theorem fourierCoeff_toContinuousMap (hs : 1 / 2 < s) (u : BesselSobolev T s)
    (n : ℤ) : fourierCoeff (toContinuousMap hs u) n = u.coeff n := by simp [toContinuousMap]

theorem toContinuousMap_injective (hs : 1 / 2 < s) :
    Function.Injective (toContinuousMap (T := T) hs) :=
  (TauCeti.CircleSobolev.toContinuousMap_injective T hs).comp (toCircleSobolevCLE T s).injective

@[simp] theorem toContinuousMap_single (hs : 1 / 2 < s) (n : ℤ) (c : ℂ) (x : AddCircle T) :
    toContinuousMap hs (single n c) x = fourier n x * c := by
  have h : toCircleSobolevCLE T s (single n c) = TauCeti.CircleSobolev.single n c :=
    TauCeti.CircleSobolev.ext <| funext fun m ↦ by simp
  simp [toContinuousMap, h]

/-- Compatibility between `toLpₗᵢ` and `toContinuousMap` for `s > 1 / 2`: the `L²(volume)`
element of `u` agrees almost everywhere with `toContinuousMap hs u`. -/
theorem toLpₗᵢ_inclusion_ae_eq_toContinuousMap (hs : 1 / 2 < s) (u : BesselSobolev T s) :
    (toLpₗᵢ (inclusion (by linarith : (0 : ℝ) ≤ s) u) : AddCircle T → ℂ) =ᵐ[volume]
      toContinuousMap hs u := by
  have hcircle : toCircleSobolevCLE T 0 (inclusion (by linarith : (0 : ℝ) ≤ s) u) =
      TauCeti.CircleSobolev.inclusion (by linarith : (0 : ℝ) ≤ s) (toCircleSobolevCLE T s u) :=
    TauCeti.CircleSobolev.ext <| funext fun m ↦ by simp
  have hhaar : (TauCeti.CircleSobolev.toLpₗᵢ T
        (toCircleSobolevCLE T 0 (inclusion (by linarith : (0 : ℝ) ≤ s) u)) : AddCircle T → ℂ)
      =ᵐ[haarAddCircle] toContinuousMap hs u := by
    rw [hcircle, TauCeti.CircleSobolev.toLpₗᵢ_inclusion_eq_toLp_toContinuousMap T hs]
    exact ContinuousMap.coeFn_toLp (p := 2) haarAddCircle (toContinuousMap hs u)
  exact eventually_haar_iff_volume.1 ((coeFn_haarToVolumeLpEquiv _).trans hhaar)

end BesselSobolev

/-! ### Real Bessel-potential Sobolev space -/

/-- The real Bessel-potential Sobolev space `H^s(AddCircle T; ℝ)`, realized as the closed real
Hilbert subspace of `BesselSobolev T s` consisting of conjugate-symmetric Fourier sequences
`toComplex.coeff (-n) = star (toComplex.coeff n)`. -/
@[ext]
structure RealBesselSobolev (T : ℝ) [Fact (0 < T)] (s : ℝ) where
  /-- Underlying complex Bessel-Sobolev element. -/
  toComplex : BesselSobolev T s
  /-- Reality condition `u_{-n} = conj(u_n)` on Fourier modes. -/
  coeff_neg : ∀ n : ℤ, toComplex.coeff (-n) = star (toComplex.coeff n)

namespace RealBesselSobolev

variable {T : ℝ} [hT : Fact (0 < T)] {s t : ℝ}

/-- The `n`-th complex Fourier coefficient of a `RealBesselSobolev` element. -/
def coeff (u : RealBesselSobolev T s) (n : ℤ) : ℂ := u.toComplex.coeff n

theorem coeff_def (u : RealBesselSobolev T s) (n : ℤ) : u.coeff n = u.toComplex.coeff n := by rfl

@[simp] theorem coeff_neg_eq_star (u : RealBesselSobolev T s) (n : ℤ) :
    u.coeff (-n) = star (u.coeff n) := u.coeff_neg n

theorem star_coeff (u : RealBesselSobolev T s) (n : ℤ) :
    star (u.coeff n) = u.coeff (-n) := (u.coeff_neg n).symm

@[simp] theorem coeff_zero_im (u : RealBesselSobolev T s) : (u.coeff 0).im = 0 := by
  have h := congrArg Complex.im (u.coeff_neg 0)
  simp only [neg_zero, Complex.star_def, Complex.conj_im] at h
  rw [coeff_def]; linarith

theorem coeff_zero_eq_ofReal_re (u : RealBesselSobolev T s) :
    u.coeff 0 = ((u.coeff 0).re : ℂ) := by apply Complex.ext <;> simp

theorem toComplex_injective :
    Function.Injective (toComplex : RealBesselSobolev T s → BesselSobolev T s) :=
  fun _ _ ↦ RealBesselSobolev.ext

theorem coeff_injective : Function.Injective (coeff : RealBesselSobolev T s → ℤ → ℂ) :=
  fun _ _ h ↦ toComplex_injective (BesselSobolev.ext h)

@[simp] theorem conjStarₗᵢ_toComplex (u : RealBesselSobolev T s) :
    BesselSobolev.conjStarₗᵢ u.toComplex = u.toComplex := by
  ext n
  have h := congrArg star (u.coeff_neg n)
  rw [star_star] at h
  exact h

instance : Zero (RealBesselSobolev T s) := ⟨⟨0, fun _ ↦ by simp⟩⟩
instance : Add (RealBesselSobolev T s) :=
  ⟨fun u v ↦ ⟨u.toComplex + v.toComplex, fun n ↦ by simp [u.coeff_neg n, v.coeff_neg n]⟩⟩
instance : Neg (RealBesselSobolev T s) :=
  ⟨fun u ↦ ⟨-u.toComplex, fun n ↦ by simp [u.coeff_neg n]⟩⟩
instance : Sub (RealBesselSobolev T s) :=
  ⟨fun u v ↦ ⟨u.toComplex - v.toComplex, fun n ↦ by simp [u.coeff_neg n, v.coeff_neg n]⟩⟩
instance : SMul ℝ (RealBesselSobolev T s) :=
  ⟨fun r u ↦ ⟨r • u.toComplex, fun n ↦ by simp [Complex.real_smul, u.coeff_neg n, RCLike.star_def]⟩⟩
instance : SMul ℕ (RealBesselSobolev T s) := ⟨fun k u ↦ (k : ℝ) • u⟩
instance : SMul ℤ (RealBesselSobolev T s) := ⟨fun k u ↦ (k : ℝ) • u⟩

@[simp, grind =] theorem toComplex_zero : (0 : RealBesselSobolev T s).toComplex = 0 := by rfl
@[simp, grind =] theorem toComplex_add (u v : RealBesselSobolev T s) :
    (u + v).toComplex = u.toComplex + v.toComplex := by rfl
@[simp, grind =] theorem toComplex_neg (u : RealBesselSobolev T s) :
    (-u).toComplex = -u.toComplex := by rfl
@[simp, grind =] theorem toComplex_sub (u v : RealBesselSobolev T s) :
    (u - v).toComplex = u.toComplex - v.toComplex := by rfl
@[simp, grind =] theorem toComplex_smul (r : ℝ) (u : RealBesselSobolev T s) :
    (r • u).toComplex = r • u.toComplex := by rfl

@[simp, grind =] theorem coeff_zero (n : ℤ) : (0 : RealBesselSobolev T s).coeff n = 0 := by rfl
@[simp, grind =] theorem coeff_add (u v : RealBesselSobolev T s) (n : ℤ) :
    (u + v).coeff n = u.coeff n + v.coeff n := by rfl
@[simp, grind =] theorem coeff_neg' (u : RealBesselSobolev T s) (n : ℤ) :
    (-u).coeff n = -u.coeff n := by rfl
@[simp, grind =] theorem coeff_sub (u v : RealBesselSobolev T s) (n : ℤ) :
    (u - v).coeff n = u.coeff n - v.coeff n := by rfl
@[simp, grind =] theorem coeff_smul (r : ℝ) (u : RealBesselSobolev T s) (n : ℤ) :
    (r • u).coeff n = (r : ℂ) * u.coeff n := by simp [coeff_def, Complex.real_smul]

instance : AddCommGroup (RealBesselSobolev T s) :=
  toComplex_injective.addCommGroup _ toComplex_zero toComplex_add toComplex_neg toComplex_sub
    (fun u k ↦ (toComplex_smul (k : ℝ) u).trans (Nat.cast_smul_eq_nsmul ℝ k u.toComplex))
    (fun u k ↦ (toComplex_smul (k : ℝ) u).trans (Int.cast_smul_eq_zsmul ℝ k u.toComplex))

instance : Module ℝ (RealBesselSobolev T s) :=
  toComplex_injective.module ℝ ⟨⟨toComplex, toComplex_zero⟩, toComplex_add⟩ toComplex_smul

/-- Linear map embedding `RealBesselSobolev T s` into `BesselSobolev T s`. -/
def toComplexₗ : RealBesselSobolev T s →ₗ[ℝ] BesselSobolev T s where
  toFun := toComplex
  map_add' := toComplex_add
  map_smul' := toComplex_smul

@[simp] theorem toComplexₗ_apply (u : RealBesselSobolev T s) : toComplexₗ u = u.toComplex := by rfl

theorem toComplexₗ_injective :
    Function.Injective (toComplexₗ : RealBesselSobolev T s →ₗ[ℝ] BesselSobolev T s) :=
  toComplex_injective

instance : NormedAddCommGroup (RealBesselSobolev T s) :=
  NormedAddCommGroup.induced _ _ toComplexₗ toComplexₗ_injective

instance : NormedSpace ℝ (RealBesselSobolev T s) :=
  NormedSpace.induced ℝ _ _ toComplexₗ

@[simp] theorem norm_toComplex (u : RealBesselSobolev T s) : ‖u.toComplex‖ = ‖u‖ := by rfl

/-- Isometric ℝ-linear embedding of `RealBesselSobolev T s` into `BesselSobolev T s`. -/
def ofRealₗᵢ : RealBesselSobolev T s →ₗᵢ[ℝ] BesselSobolev T s where
  toLinearMap := toComplexₗ
  norm_map' := norm_toComplex

@[simp, grind =] theorem ofRealₗᵢ_apply (u : RealBesselSobolev T s) : ofRealₗᵢ u = u.toComplex :=
  by rfl

/-- The complex inner product of two `RealBesselSobolev` elements has zero imaginary part. -/
theorem im_inner_toComplex_eq_zero (u v : RealBesselSobolev T s) :
    (inner ℂ u.toComplex v.toComplex).im = 0 := by
  have h := BesselSobolev.inner_conjStarₗᵢ u.toComplex v.toComplex
  rw [conjStarₗᵢ_toComplex, conjStarₗᵢ_toComplex] at h
  have him := congrArg Complex.im h
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

instance : Inner ℝ (RealBesselSobolev T s) where
  inner u v := (inner ℂ u.toComplex v.toComplex).re

theorem inner_eq_re_inner_toComplex (u v : RealBesselSobolev T s) :
    inner ℝ u v = (inner ℂ u.toComplex v.toComplex).re := by rfl

theorem ofReal_inner_eq_inner_toComplex (u v : RealBesselSobolev T s) :
    (inner ℝ u v : ℂ) = inner ℂ u.toComplex v.toComplex :=
  Complex.ext (by rfl) (by simp [im_inner_toComplex_eq_zero])

instance : InnerProductSpace ℝ (RealBesselSobolev T s) where
  norm_sq_eq_re_inner u := by
    rw [RCLike.re_to_real, inner_eq_re_inner_toComplex, ← norm_toComplex]
    exact norm_sq_eq_re_inner (𝕜 := ℂ) u.toComplex
  conj_inner_symm u v := by
    rw [starRingEnd_apply, star_trivial, inner_eq_re_inner_toComplex, inner_eq_re_inner_toComplex]
    simpa only [Complex.conj_re] using congrArg Complex.re (inner_conj_symm u.toComplex v.toComplex)
  add_left u v w := by
    rw [inner_eq_re_inner_toComplex, inner_eq_re_inner_toComplex, inner_eq_re_inner_toComplex,
      toComplex_add, inner_add_left, Complex.add_re]
  smul_left u v r := by
    rw [starRingEnd_apply, star_trivial, inner_eq_re_inner_toComplex, inner_eq_re_inner_toComplex,
      toComplex_smul, ← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private def reFun (u : BesselSobolev T s) : RealBesselSobolev T s where
  toComplex := (2⁻¹ : ℝ) • (u + BesselSobolev.conjStarₗᵢ u)
  coeff_neg n := by
    simp only [BesselSobolev.coeff_real_smul, BesselSobolev.coeff_add,
      BesselSobolev.coeff_conjStarₗᵢ, Pi.smul_apply, Pi.add_apply, neg_neg, Complex.real_smul,
      star_mul', star_add]
    have hstar : star (star (u.coeff (-n))) = u.coeff (-n) := star_star _
    rw [hstar, RCLike.star_def, Complex.conj_ofReal, add_comm]

/-- Continuous ℝ-linear retraction `u ↦ (u + conjStarₗᵢ u) / 2` from `BesselSobolev T s` onto
`RealBesselSobolev T s`. -/
def reCLM : BesselSobolev T s →L[ℝ] RealBesselSobolev T s :=
  LinearMap.mkContinuous
    { toFun := reFun
      map_add' u v := RealBesselSobolev.ext <| by simp only [reFun, toComplex_add, map_add]; module
      map_smul' r u := RealBesselSobolev.ext <| by
        simp only [reFun, RingHom.id_apply, toComplex_smul]
        have hcs : BesselSobolev.conjStarₗᵢ (r • u) = r • BesselSobolev.conjStarₗᵢ u := by
          rw [← Complex.coe_smul, map_smulₛₗ, Complex.conj_ofReal, Complex.coe_smul]
        rw [hcs, ← smul_add, smul_comm] }
    1 fun u ↦ by
      change ‖(2⁻¹ : ℝ) • (u + BesselSobolev.conjStarₗᵢ u)‖ ≤ 1 * ‖u‖
      rw [norm_smul, Real.norm_of_nonneg (by positivity), one_mul]
      have h1 := norm_add_le u (BesselSobolev.conjStarₗᵢ u)
      rw [BesselSobolev.conjStarₗᵢ.norm_map] at h1
      linarith

@[simp, grind =] theorem toComplex_reCLM (u : BesselSobolev T s) :
    (reCLM u).toComplex = (2⁻¹ : ℝ) • (u + BesselSobolev.conjStarₗᵢ u) := by rfl

@[simp, grind =] theorem coeff_reCLM (u : BesselSobolev T s) (n : ℤ) :
    (reCLM u).coeff n = ((u.coeff n + star (u.coeff (-n))) / 2 : ℂ) := by
  simp [coeff_def, toComplex_reCLM, Complex.real_smul]; ring

theorem reCLM_ofRealₗᵢ (u : RealBesselSobolev T s) : reCLM (ofRealₗᵢ u) = u := by
  apply RealBesselSobolev.ext
  rw [toComplex_reCLM, ofRealₗᵢ_apply, conjStarₗᵢ_toComplex, ← two_smul ℝ u.toComplex, smul_smul]
  norm_num

@[simp, grind =] theorem reCLM_toComplex (u : RealBesselSobolev T s) :
    reCLM u.toComplex = u := by simpa [ofRealₗᵢ_apply] using reCLM_ofRealₗᵢ u

instance : CompleteSpace (RealBesselSobolev T s) := by
  rw [completeSpace_iff_isComplete_range (ofRealₗᵢ (T := T) (s := s)).isometry.isUniformInducing]
  have hset : Set.range (ofRealₗᵢ : RealBesselSobolev T s →ₗᵢ[ℝ] BesselSobolev T s) =
      {w : BesselSobolev T s | ofRealₗᵢ (reCLM w) = w} := by
    ext w
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    exact ⟨fun ⟨u, hu⟩ ↦ by rw [← hu, reCLM_ofRealₗᵢ], fun hw ↦ ⟨reCLM w, hw⟩⟩
  rw [hset]
  exact (isClosed_eq (ofRealₗᵢ.continuous.comp reCLM.continuous) continuous_id).isComplete

theorem hasSum_norm_sq (u : RealBesselSobolev T s) :
    HasSum (fun n ↦ T * (1 + besselFreq T n ^ 2) ^ s * ‖u.coeff n‖ ^ 2) (‖u‖ ^ 2) := by
  rw [← norm_toComplex]; exact BesselSobolev.hasSum_norm_sq u.toComplex

theorem norm_sq_eq_tsum (u : RealBesselSobolev T s) :
    ‖u‖ ^ 2 = ∑' n, T * (1 + besselFreq T n ^ 2) ^ s * ‖u.coeff n‖ ^ 2 :=
  (hasSum_norm_sq u).tsum_eq.symm

/-! ### Continuous inclusions, Rellich compactness, and Hölder interpolation -/

/-- Contractive ℝ-linear inclusion `RealBesselSobolev T s →L[ℝ] RealBesselSobolev T t` for
`t ≤ s`. -/
def inclusion (h : t ≤ s) : RealBesselSobolev T s →L[ℝ] RealBesselSobolev T t :=
  reCLM.comp
    (((BesselSobolev.inclusion (T := T) h).restrictScalars ℝ).comp
      ofRealₗᵢ.toContinuousLinearMap)

@[simp, grind =] theorem toComplex_inclusion (h : t ≤ s) (u : RealBesselSobolev T s) :
    (inclusion h u).toComplex = BesselSobolev.inclusion h u.toComplex := by
  have hreal : ∀ n : ℤ,
      (BesselSobolev.inclusion h u.toComplex).coeff (-n) =
        star ((BesselSobolev.inclusion h u.toComplex).coeff n) := fun n ↦ by simp [u.coeff_neg n]
  simpa [inclusion] using
    congrArg toComplex (reCLM_ofRealₗᵢ (⟨BesselSobolev.inclusion h u.toComplex, hreal⟩))

@[simp, grind =] theorem coeff_inclusion (h : t ≤ s) (u : RealBesselSobolev T s) (n : ℤ) :
    (inclusion h u).coeff n = u.coeff n := by
  rw [coeff_def, toComplex_inclusion, BesselSobolev.coeff_inclusion, coeff_def]

@[simp] theorem inclusion_refl (u : RealBesselSobolev T s) : inclusion le_rfl u = u :=
  RealBesselSobolev.ext (by simp)

@[simp] theorem inclusion_inclusion {r : ℝ} (h₁ : r ≤ t) (h₂ : t ≤ s) (u : RealBesselSobolev T s) :
    inclusion h₁ (inclusion h₂ u) = inclusion (h₁.trans h₂) u :=
  RealBesselSobolev.ext (by simp)

theorem inclusion_injective (h : t ≤ s) : Function.Injective (inclusion (T := T) h) :=
  fun _ _ hab ↦ coeff_injective <| funext fun n ↦ by simpa using congrArg (·.coeff n) hab

theorem norm_inclusion_le (h : t ≤ s) (u : RealBesselSobolev T s) : ‖inclusion h u‖ ≤ ‖u‖ := by
  rw [← norm_toComplex, toComplex_inclusion, ← norm_toComplex]
  exact BesselSobolev.norm_inclusion_le h u.toComplex

/-- **Rellich–Kondrachov compactness** on `RealBesselSobolev`: for `t < s`, the inclusion
`RealBesselSobolev T s →L[ℝ] RealBesselSobolev T t` is a compact operator. -/
theorem isCompactOperator_inclusion (h : t < s) :
    IsCompactOperator (inclusion (T := T) h.le) := by
  have hc : IsCompactOperator ((BesselSobolev.inclusion (T := T) h.le).restrictScalars ℝ) :=
    BesselSobolev.isCompactOperator_inclusion (T := T) h
  exact (hc.clm_comp reCLM).comp_clm ofRealₗᵢ.toContinuousLinearMap

/-- **Logarithmic convexity (Hölder interpolation)** on `RealBesselSobolev`: if `s₀ ≤ s ≤ s₁` and
`s = (1 - θ) * s₀ + θ * s₁` with `θ ∈ [0, 1]`, then
`‖u‖_{H^s} ≤ ‖u‖_{H^{s₀}} ^ (1 - θ) * ‖u‖_{H^{s₁}} ^ θ`. -/
theorem norm_inclusion_le_pow {s₀ s s₁ θ : ℝ} (hs₀ : s₀ ≤ s) (hs₁ : s ≤ s₁)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (hs : s = (1 - θ) * s₀ + θ * s₁) (u : RealBesselSobolev T s₁) :
    ‖inclusion hs₁ u‖ ≤ ‖inclusion (hs₀.trans hs₁) u‖ ^ (1 - θ) * ‖u‖ ^ θ := by
  simpa only [← norm_toComplex, toComplex_inclusion] using
    BesselSobolev.norm_inclusion_le_pow hs₀ hs₁ hθ₀ hθ₁ hs u.toComplex

/-! ### Isometric identification with `L²(AddCircle T, volume; ℝ)` at `s = 0` -/

private theorem fourierCoeff_star_fn (f : AddCircle T → ℂ) (n : ℤ) :
    fourierCoeff (fun x ↦ star (f x)) n = star (fourierCoeff f (-n)) := by
  rw [fourierCoeff, fourierCoeff, RCLike.star_def, ← integral_conj]
  congr 1 with x
  simp only [neg_neg, smul_eq_mul, map_mul, fourier_neg]

private theorem toLpₗᵢ_conjStarₗᵢ (u : BesselSobolev T 0) :
    BesselSobolev.toLpₗᵢ (BesselSobolev.conjStarₗᵢ u) = star (BesselSobolev.toLpₗᵢ u) := by
  set uc := BesselSobolev.toLpₗᵢ u
  have hae_star : ((star uc : Lp ℂ 2 volume) : AddCircle T → ℂ) =ᵐ[haarAddCircle]
      fun x ↦ star (uc x) :=
    BesselSobolev.eventually_haar_iff_volume.2 (Lp.coeFn_star uc)
  apply BesselSobolev.toLpₗᵢ.symm.injective
  rw [LinearIsometryEquiv.symm_apply_apply]
  ext n
  rw [BesselSobolev.coeff_toLpₗᵢ_symm, BesselSobolev.coeff_conjStarₗᵢ,
    fourierCoeff_congr_ae hae_star, fourierCoeff_star_fn, BesselSobolev.fourierCoeff_toLpₗᵢ]

private theorem ae_im_toLpₗᵢ_eq_zero (u : RealBesselSobolev T 0) :
    ∀ᵐ x ∂(volume : Measure (AddCircle T)), (BesselSobolev.toLpₗᵢ u.toComplex x).im = 0 := by
  have hstar : star (BesselSobolev.toLpₗᵢ u.toComplex) = BesselSobolev.toLpₗᵢ u.toComplex := by
    rw [← toLpₗᵢ_conjStarₗᵢ, conjStarₗᵢ_toComplex]
  have hae := Lp.coeFn_star (BesselSobolev.toLpₗᵢ u.toComplex)
  rw [hstar] at hae
  filter_upwards [hae] with x hx
  have him := congrArg Complex.im hx
  simp only [Pi.star_apply, Complex.star_def, Complex.conj_im] at him
  linarith

private def ofLpReal (g : Lp ℝ 2 (volume : Measure (AddCircle T))) : RealBesselSobolev T 0 where
  toComplex := BesselSobolev.toLpₗᵢ.symm
    (Complex.ofRealCLM.compLpL 2 (volume : Measure (AddCircle T)) g)
  coeff_neg n := by
    set gc : Lp ℂ 2 (volume : Measure (AddCircle T)) :=
      Complex.ofRealCLM.compLpL 2 (volume : Measure (AddCircle T)) g
    have hae_conj : (fun x ↦ star (gc x)) =ᵐ[haarAddCircle] (gc : AddCircle T → ℂ) := by
      refine BesselSobolev.eventually_haar_iff_volume.2 ?_
      filter_upwards [Complex.ofRealCLM.coeFn_compLpL g] with x hx
      rw [hx, Complex.ofRealCLM_apply, Complex.star_def, Complex.conj_ofReal]
    rw [BesselSobolev.coeff_toLpₗᵢ_symm, BesselSobolev.coeff_toLpₗᵢ_symm,
      ← fourierCoeff_congr_ae hae_conj, fourierCoeff_star_fn, neg_neg,
      fourierCoeff_congr_ae hae_conj]

/-- Isometric ℝ-linear isomorphism between `RealBesselSobolev T 0` and
`Lp ℝ 2 (volume : Measure (AddCircle T))`. -/
def toLpₗᵢ : RealBesselSobolev T 0 ≃ₗᵢ[ℝ] Lp ℝ 2 (volume : Measure (AddCircle T)) where
  toFun u := Complex.reCLM.compLpL 2 (volume : Measure (AddCircle T))
    (BesselSobolev.toLpₗᵢ u.toComplex)
  map_add' u v := by rw [toComplex_add, map_add, map_add]
  map_smul' r u := by
    simp only [RingHom.id_apply, toComplex_smul, ← Complex.coe_smul, LinearIsometryEquiv.map_smul]
    set uc := BesselSobolev.toLpₗᵢ u.toComplex
    apply Lp.ext
    filter_upwards [Complex.reCLM.coeFn_compLpL ((r : ℂ) • uc),
      Complex.reCLM.coeFn_compLpL uc, Lp.coeFn_smul (r : ℂ) uc,
      Lp.coeFn_smul r (Complex.reCLM.compLpL 2 (volume : Measure (AddCircle T)) uc)]
      with x h1 h2 h3 h4
    rw [h1, h4, Pi.smul_apply, h2, h3, Pi.smul_apply, Complex.reCLM_apply,
      Complex.reCLM_apply, smul_eq_mul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  invFun := ofLpReal
  left_inv u := by
    apply toComplex_injective
    apply BesselSobolev.toLpₗᵢ.injective
    simp only [ofLpReal, LinearIsometryEquiv.apply_symm_apply]
    apply Lp.ext
    set uc := BesselSobolev.toLpₗᵢ u.toComplex
    set ur := Complex.reCLM.compLpL 2 (volume : Measure (AddCircle T)) uc
    filter_upwards [Complex.ofRealCLM.coeFn_compLpL ur, Complex.reCLM.coeFn_compLpL uc,
      ae_im_toLpₗᵢ_eq_zero u] with x hx1 hx2 hxim
    rw [hx1, hx2, Complex.ofRealCLM_apply, Complex.reCLM_apply]
    exact Complex.ext rfl (Complex.ofReal_im _ |>.trans hxim.symm)
  right_inv g := by
    dsimp only [ofLpReal]
    rw [LinearIsometryEquiv.apply_symm_apply]
    apply Lp.ext
    set gc := Complex.ofRealCLM.compLpL 2 (volume : Measure (AddCircle T)) g
    filter_upwards [Complex.reCLM.coeFn_compLpL gc, Complex.ofRealCLM.coeFn_compLpL g]
      with x hx1 hx2
    rw [hx1, hx2, Complex.reCLM_apply, Complex.ofRealCLM_apply, Complex.ofReal_re]
  norm_map' u := by
    set uc := BesselSobolev.toLpₗᵢ u.toComplex
    set ur := Complex.reCLM.compLpL 2 (volume : Measure (AddCircle T)) uc
    change ‖ur‖ = ‖u‖
    have hae : ∀ᵐ x ∂(volume : Measure (AddCircle T)), ‖ur x‖ₑ = ‖uc x‖ₑ := by
      filter_upwards [Complex.reCLM.coeFn_compLpL uc, ae_im_toLpₗᵢ_eq_zero u] with x hx hxim
      dsimp only [ur]; rw [hx, Complex.reCLM_apply]
      have hre : uc x = ((uc x).re : ℂ) := Complex.ext rfl (hxim.trans (Complex.ofReal_im _).symm)
      conv_rhs => rw [hre]
      simp [eNorm_eq_nnNorm]
    rw [Lp.norm_def,
      eLpNorm_congr_eNorm_ae (Lp.aestronglyMeasurable ur) (Lp.aestronglyMeasurable uc) hae,
      ← Lp.norm_def, BesselSobolev.toLpₗᵢ.norm_map u.toComplex, norm_toComplex]

/-- The complexification of `RealBesselSobolev.toLpₗᵢ u` agrees almost everywhere with
`BesselSobolev.toLpₗᵢ u.toComplex`. -/
theorem coe_toLpₗᵢ_ae_eq (u : RealBesselSobolev T 0) :
    (fun x ↦ (toLpₗᵢ u x : ℂ)) =ᵐ[volume] BesselSobolev.toLpₗᵢ u.toComplex := by
  set uc := BesselSobolev.toLpₗᵢ u.toComplex
  filter_upwards [Complex.reCLM.coeFn_compLpL uc, ae_im_toLpₗᵢ_eq_zero u] with x hx hxim
  have hdef : toLpₗᵢ u = Complex.reCLM.compLpL 2 (volume : Measure (AddCircle T)) uc := rfl
  rw [hdef, hx, Complex.reCLM_apply]
  exact Complex.ext rfl (Complex.ofReal_im _ |>.trans hxim.symm)

@[simp] theorem fourierCoeff_ofReal_comp_toLpₗᵢ (u : RealBesselSobolev T 0) (n : ℤ) :
    fourierCoeff (fun x ↦ (toLpₗᵢ u x : ℂ)) n = u.coeff n := by
  rw [fourierCoeff_congr_ae (BesselSobolev.eventually_haar_iff_volume.2 (coe_toLpₗᵢ_ae_eq u)),
    BesselSobolev.fourierCoeff_toLpₗᵢ, coeff_def]

/-! ### Supercritical real continuous representatives and point evaluation (`s > 1 / 2`) -/

/-- For `s > 1 / 2` and `u : RealBesselSobolev T s`, the complex continuous representative
`BesselSobolev.toContinuousMap hs u.toComplex` has zero imaginary part on `AddCircle T`. -/
theorem im_toContinuousMap_toComplex_eq_zero (hs : 1 / 2 < s) (u : RealBesselSobolev T s)
    (x : AddCircle T) : (BesselSobolev.toContinuousMap hs u.toComplex x).im = 0 := by
  have h1 := BesselSobolev.hasSum_toContinuousMap_apply hs u.toComplex x
  have h2 := ((Equiv.neg ℤ).hasSum_iff.2 h1).star
  have h3 : HasSum (fun n ↦ fourier n x * u.toComplex.coeff n)
      (star (BesselSobolev.toContinuousMap hs u.toComplex x)) :=
    h2.congr_fun fun n ↦ by
      simp only [Function.comp_def, Equiv.neg_apply, star_mul', u.coeff_neg n, star_star]
      have hf : star (fourier (-n) x) = fourier n x := by simp [RCLike.star_def]
      rw [hf]
  have him := congrArg Complex.im (h1.unique h3)
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

/-- Continuous ℝ-linear map `RealBesselSobolev T s →L[ℝ] C(AddCircle T, ℝ)` (`s > 1 / 2`). -/
def toContinuousMap (hs : 1 / 2 < s) : RealBesselSobolev T s →L[ℝ] C(AddCircle T, ℝ) :=
  (ContinuousLinearMap.compLeftContinuous ℝ (AddCircle T) Complex.reCLM).comp
    (((BesselSobolev.toContinuousMap (T := T) hs).restrictScalars ℝ).comp
      ofRealₗᵢ.toContinuousLinearMap)

theorem toContinuousMap_apply_re (hs : 1 / 2 < s) (u : RealBesselSobolev T s) (x : AddCircle T) :
    toContinuousMap hs u x = (BesselSobolev.toContinuousMap hs u.toComplex x).re := by rfl

@[simp, grind =] theorem ofReal_toContinuousMap_apply (hs : 1 / 2 < s) (u : RealBesselSobolev T s)
    (x : AddCircle T) :
    (toContinuousMap hs u x : ℂ) = BesselSobolev.toContinuousMap hs u.toComplex x :=
  Complex.ext (by simp [toContinuousMap_apply_re])
    (by simpa using (im_toContinuousMap_toComplex_eq_zero hs u x).symm)

theorem toContinuousMap_injective (hs : 1 / 2 < s) :
    Function.Injective (toContinuousMap (T := T) hs) := fun u v huv ↦
  toComplex_injective <| BesselSobolev.toContinuousMap_injective hs <| ContinuousMap.ext fun x ↦ by
    rw [← ofReal_toContinuousMap_apply, ← ofReal_toContinuousMap_apply, huv]

/-- Compatibility between `RealBesselSobolev.toLpₗᵢ` and `RealBesselSobolev.toContinuousMap` for
`s > 1 / 2`. -/
theorem toLpₗᵢ_inclusion_ae_eq_toContinuousMap (hs : 1 / 2 < s) (u : RealBesselSobolev T s) :
    (toLpₗᵢ (inclusion (by linarith : (0 : ℝ) ≤ s) u) : AddCircle T → ℝ) =ᵐ[volume]
      toContinuousMap hs u := by
  have hc := BesselSobolev.toLpₗᵢ_inclusion_ae_eq_toContinuousMap hs u.toComplex
  rw [← toComplex_inclusion (by linarith : (0 : ℝ) ≤ s) u] at hc
  filter_upwards [coe_toLpₗᵢ_ae_eq (inclusion (by linarith : (0 : ℝ) ≤ s) u), hc] with x hx1 hx2
  exact Complex.ofReal_injective (by rw [hx1, hx2, ofReal_toContinuousMap_apply])

/-- Continuous point-evaluation functional `u ↦ toContinuousMap hs u x` on
`RealBesselSobolev T s` (`s > 1 / 2`). -/
def evalCLM (hs : 1 / 2 < s) (x : AddCircle T) : RealBesselSobolev T s →L[ℝ] ℝ :=
  (ContinuousMap.evalCLM ℝ x).comp (toContinuousMap hs)

@[simp, grind =] theorem evalCLM_apply (hs : 1 / 2 < s) (x : AddCircle T)
    (u : RealBesselSobolev T s) : evalCLM hs x u = toContinuousMap hs u x := by rfl

/-! ### Constants, spatial mean, trigonometric modes, and non-vacuity witness -/

/-- The constant function `c : ℝ` as an element of `RealBesselSobolev T s`. -/
def const (c : ℝ) : RealBesselSobolev T s where
  toComplex := BesselSobolev.single 0 (c : ℂ)
  coeff_neg n := by
    rcases eq_or_ne n 0 with rfl | hn; · simp
    simp [Pi.single_eq_of_ne hn, Pi.single_eq_of_ne (neg_ne_zero.2 hn)]

@[simp, grind =] theorem coeff_const (c : ℝ) (n : ℤ) :
    (const (T := T) (s := s) c).coeff n = Pi.single (M := fun _ : ℤ ↦ ℂ) 0 (c : ℂ) n := by rfl

@[simp] theorem norm_const (c : ℝ) : ‖const (T := T) (s := s) c‖ = Real.sqrt T * |c| := by
  rw [← norm_toComplex, const, BesselSobolev.norm_single, besselWeight_zero_right,
    Complex.norm_real, Real.norm_eq_abs]

@[simp] theorem toContinuousMap_const (hs : 1 / 2 < s) (c : ℝ) (x : AddCircle T) :
    toContinuousMap hs (const c) x = c :=
  Complex.ofReal_injective <| by
    rw [ofReal_toContinuousMap_apply, const, BesselSobolev.toContinuousMap_single,
      fourier_zero, one_mul]

/-- Continuous spatial-mean functional `u ↦ (u.coeff 0).re` on `RealBesselSobolev T s`. -/
def meanCLM : RealBesselSobolev T s →L[ℝ] ℝ :=
  Complex.reCLM.comp
    (((BesselSobolev.coeffCLM (T := T) (s := s) 0).restrictScalars ℝ).comp
      ofRealₗᵢ.toContinuousLinearMap)

@[simp, grind =] theorem meanCLM_apply (u : RealBesselSobolev T s) : meanCLM u = (u.coeff 0).re :=
  by rfl

theorem meanCLM_const (c : ℝ) : meanCLM (const (T := T) (s := s) c) = c := by simp

/-- For `s ≥ 0`, `meanCLM u` equals the normalized spatial integral
`T⁻¹ * ∫ x : AddCircle T, toLpₗᵢ (inclusion hs u) x`. -/
theorem meanCLM_eq_inv_mul_integral {s : ℝ} (hs : 0 ≤ s) (u : RealBesselSobolev T s) :
    meanCLM u = T⁻¹ * ∫ x : AddCircle T, toLpₗᵢ (inclusion hs u) x := by
  set u₀ := inclusion hs u
  have hc0 : fourierCoeff (fun x ↦ (toLpₗᵢ u₀ x : ℂ)) 0 = u.coeff 0 := by
    rw [fourierCoeff_ofReal_comp_toLpₗᵢ, coeff_inclusion]
  rw [fourierCoeff, neg_zero] at hc0
  have h1 : (∫ x : AddCircle T, fourier 0 x • (toLpₗᵢ u₀ x : ℂ) ∂haarAddCircle) =
      ∫ x : AddCircle T, (toLpₗᵢ u₀ x : ℂ) ∂haarAddCircle := by
    congr 1 with x; rw [fourier_zero, one_smul]
  have h2 : (∫ t : AddCircle T, ((toLpₗᵢ u₀ t : ℝ) : ℂ)) =
      (((∫ t : AddCircle T, toLpₗᵢ u₀ t) : ℝ) : ℂ) := integral_ofReal
  rw [h1, integral_haarAddCircle, h2] at hc0
  have hre := congrArg Complex.re hc0
  simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero] at hre
  rw [meanCLM_apply, ← hre]

private def realPairMode (c : ℂ) (k : ℕ) : RealBesselSobolev T s where
  toComplex := BesselSobolev.single (k : ℤ) c + BesselSobolev.single (-(k : ℤ)) (star c)
  coeff_neg n := by
    simp only [BesselSobolev.coeff_add, BesselSobolev.coeff_single, Pi.add_apply, star_add]
    have h1 : star (Pi.single (M := fun _ : ℤ ↦ ℂ) (k : ℤ) c n) =
        Pi.single (M := fun _ : ℤ ↦ ℂ) (-(k : ℤ)) (star c) (-n) := by
      rcases eq_or_ne n (k : ℤ) with rfl | hn; · simp
      have hnn : -n ≠ -(k : ℤ) := by omega
      simp [Pi.single_eq_of_ne hn, Pi.single_eq_of_ne hnn]
    have h2 : star (Pi.single (M := fun _ : ℤ ↦ ℂ) (-(k : ℤ)) (star c) n) =
        Pi.single (M := fun _ : ℤ ↦ ℂ) (k : ℤ) c (-n) := by
      rcases eq_or_ne n (-(k : ℤ)) with rfl | hn; · simp
      have hnn : -n ≠ (k : ℤ) := by omega
      simp [Pi.single_eq_of_ne hn, Pi.single_eq_of_ne hnn]
    rw [h1, h2, add_comm]

/-- Real cosine mode `cos(2π k x / T)` in `RealBesselSobolev T s` (`k : ℕ`). -/
def cosMode (k : ℕ) : RealBesselSobolev T s := realPairMode (1 / 2 : ℂ) k
/-- Real sine mode `sin(2π k x / T)` in `RealBesselSobolev T s` (`k : ℕ`). -/
def sinMode (k : ℕ) : RealBesselSobolev T s := realPairMode (1 / (2 * Complex.I)) k

@[simp] theorem toContinuousMap_cosMode (hs : 1 / 2 < s) (k : ℕ) (x : ℝ) :
    toContinuousMap hs (cosMode (T := T) (s := s) k) (x : AddCircle T) =
      Real.cos (2 * Real.pi * k * x / T) := by
  apply Complex.ofReal_injective
  rw [ofReal_toContinuousMap_apply, cosMode, realPairMode, ContinuousLinearMap.map_add,
    ContinuousMap.add_apply, BesselSobolev.toContinuousMap_single,
    BesselSobolev.toContinuousMap_single, fourier_coe_apply, fourier_coe_apply]
  have h1 : 2 * (Real.pi : ℂ) * Complex.I * (k : ℤ) * x / T =
      ((2 * Real.pi * k * x / T : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have h2 : 2 * (Real.pi : ℂ) * Complex.I * (-(k : ℤ) : ℤ) * x / T =
      -((2 * Real.pi * k * x / T : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h1, h2, Complex.ofReal_cos, Complex.cos]; simp; ring

@[simp] theorem toContinuousMap_sinMode (hs : 1 / 2 < s) (k : ℕ) (x : ℝ) :
    toContinuousMap hs (sinMode (T := T) (s := s) k) (x : AddCircle T) =
      Real.sin (2 * Real.pi * k * x / T) := by
  apply Complex.ofReal_injective
  rw [ofReal_toContinuousMap_apply, sinMode, realPairMode, ContinuousLinearMap.map_add,
    ContinuousMap.add_apply, BesselSobolev.toContinuousMap_single,
    BesselSobolev.toContinuousMap_single, fourier_coe_apply, fourier_coe_apply]
  set θ : ℂ := ((2 * Real.pi * k * x / T : ℝ) : ℂ)
  have h1 : 2 * (Real.pi : ℂ) * Complex.I * (k : ℤ) * x / T = θ * Complex.I := by
    dsimp [θ]; push_cast; ring
  have h2 : 2 * (Real.pi : ℂ) * Complex.I * (-(k : ℤ) : ℤ) * x / T = -(θ * Complex.I) := by
    dsimp [θ]; push_cast; ring
  rw [h1, h2, Complex.ofReal_sin]
  change cexp (θ * Complex.I) * (1 / (2 * Complex.I)) +
      cexp (-(θ * Complex.I)) * star (1 / (2 * Complex.I)) = Complex.sin θ
  have hstar : star (1 / (2 * Complex.I) : ℂ) = -1 / (2 * Complex.I) := by
    simp only [map_div₀, map_one, map_mul, map_ofNat, Complex.star_def, Complex.conj_I]
    field_simp [Complex.I_ne_zero]
  rw [hstar, Complex.sin, neg_mul]; field_simp [Complex.I_ne_zero]
  linear_combination (cexp (θ * Complex.I) - cexp (-(θ * Complex.I))) * Complex.I_sq

theorem norm_sq_cosMode {k : ℕ} (hk : 0 < k) :
    ‖cosMode (T := T) (s := s) k‖ ^ 2 = (T / 2) * (1 + besselFreq T k ^ 2) ^ s := by
  have hne : (k : ℤ) ≠ -(k : ℤ) := by omega
  rw [norm_sq_eq_tsum, tsum_eq_sum (s := {(k : ℤ), -(k : ℤ)}) fun n hn ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    simp [cosMode, realPairMode, coeff_def, Pi.single_eq_of_ne hn.1, Pi.single_eq_of_ne hn.2]]
  rw [Finset.sum_pair hne]
  have hck : (cosMode (T := T) (s := s) k).coeff (k : ℤ) = (1 / 2 : ℂ) := by
    simp [cosMode, realPairMode, coeff_def, Pi.single_eq_of_ne hne]
  have hcnk : (cosMode (T := T) (s := s) k).coeff (-(k : ℤ)) = (1 / 2 : ℂ) := by
    simp [cosMode, realPairMode, coeff_def, Pi.single_eq_of_ne hne.symm]
  rw [hck, hcnk, besselFreq_sq_neg]; norm_num; ring

theorem cosMode_ne_zero {k : ℕ} (hk : 0 < k) : cosMode (T := T) (s := s) k ≠ 0 := by
  intro h0
  have hsq := norm_sq_cosMode (T := T) (s := s) hk; rw [h0] at hsq
  have h0sq : ‖(0 : RealBesselSobolev T s)‖ ^ 2 = 0 := by simp
  rw [h0sq] at hsq
  linarith [mul_pos (div_pos hT.out zero_lt_two)
    (Real.rpow_pos_of_pos (one_add_besselFreq_sq_pos T k) s)]

/-- Concrete non-vacuity witness: on `AddCircle (2 * π)` at order `s = 1`, the first cosine mode
`cosMode 1` is nonzero with squared norm `2 * π` and value `1` at `0`. -/
private theorem nonvacuity_cosMode_one_two_pi :
    let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    let u := cosMode (T := 2 * Real.pi) (s := 1) 1
    u ≠ 0 ∧ ‖u‖ ^ 2 = 2 * Real.pi ∧ evalCLM (by norm_num : (1 / 2 : ℝ) < 1) (0 : ℝ) u = 1 := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  refine ⟨cosMode_ne_zero Nat.one_pos, ?_, by rw [evalCLM_apply, toContinuousMap_cosMode]; simp⟩
  rw [norm_sq_cosMode Nat.one_pos]
  have hf : besselFreq (2 * Real.pi) ((1 : ℕ) : ℤ) = 1 := by
    rw [besselFreq_def]; push_cast; field_simp [Real.two_pi_pos.ne']
  rw [hf]; norm_num; ring

end RealBesselSobolev

end PaperLib.AddCircle
