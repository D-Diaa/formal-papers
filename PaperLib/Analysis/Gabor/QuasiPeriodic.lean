module

public import PaperLib.Analysis.Gabor.Ambiguity
public import PaperLib.Analysis.Gabor.ShortTimeFourier
public import PaperLib.Analysis.Gabor.WienerAmalgam

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Function.Floor

/-!
# Quasi-Periodic Signal Spaces, Feichtinger's Algebra, and Zak Periodization

This module develops the Hilbert space theory of $\nu$-quasi-periodic functions on $\mathbb{R}$,
Feichtinger's Segal algebra $S_0(\mathbb{R})$, and the Zak-type quasi-periodization operator
$\Sigma_\nu$ on the Wiener shift space $W(L^\infty, \ell^1)$:

1. **Quasi-periodic characters, functions, and canonical extension**: the character
   `Gabor.quasiPeriodicChar ν k = exp(2π i k ν)`, the functional-equation predicate
   `Gabor.IsQuasiPeriodic ν f`, periodic shift-invariance of inner-product integrands
   `f₁(t) * conj(f₂(t))`, and canonical extension `Gabor.quasiPeriodicExtend ν f` from `[0, 1)`.
2. **The Hilbert space `Gabor.QuasiPeriodicL2 ν` and its Fourier Hilbert basis**: complete complex
   inner-product structure on $L^2_\nu(0, 1)$, everywhere $\nu$-quasi-periodic evaluation
   `QuasiPeriodicL2.evalFun`, lifting `QuasiPeriodicL2.ofQuasiPeriodic` with whole-line Lebesgue
   almost-everywhere agreement, and the orthonormal Hilbert basis `Gabor.quasiPeriodicBasis ν` of
   shifted Fourier modes $e_{k,\nu}(t) = e^{2\pi i t (\nu + k)}$.
3. **Feichtinger's algebra $S_0(\mathbb{R})$ and Zak quasi-periodization $\Sigma_\nu$**: the space
   `Gabor.MemFeichtingerAlgebra`, its Bargmann--Fock $L^1$ characterization, time-frequency shift
   invariance, continuous STFT inversion embedding $S_0(\mathbb{R}) \subseteq W_0(\mathbb{R})$, the
   operator `Gabor.quasiPeriodize ν g`, and the fundamental
   $L^2_\nu(0, 1) \leftrightarrow L^2(\mathbb{R})$ duality identity
   `Gabor.inner_quasiPeriodizeL2_right`.

## Main declarations

- Characters and quasi-periodicity (`Gabor`): `quasiPeriodicChar`, `IsQuasiPeriodic`,
  `quasiPeriodicExtend`, `isQuasiPeriodic_quasiPeriodicExtend`,
  `IsQuasiPeriodic.periodic_mul_star`, `IsQuasiPeriodic.setIntegral_mul_star_add_int`.
- Quasi-periodic Hilbert space and basis (`Gabor`): `unitIntervalMeasure`, `QuasiPeriodicL2`,
  `QuasiPeriodicL2.evalFun`, `QuasiPeriodicL2.ofFun`,
  `QuasiPeriodicL2.evalFun_ofFun_ae_eq_volume`, `quasiPeriodicModeFun`,
  `quasiPeriodicMode`, `orthonormal_quasiPeriodicMode`, `quasiPeriodicBasis`.
- Feichtinger's algebra and periodization (`Gabor`): `MemFeichtingerAlgebra`,
  `memFeichtingerAlgebra_iff_bargmann_integrable`, `MemFeichtingerAlgebra.memWienerShiftSpace`,
  `MemFeichtingerAlgebra.memWienerAmalgamCont`, `memFeichtingerAlgebra_gaussianWindow`,
  `quasiPeriodize`, `quasiPeriodize_eq_zakTransform`, `quasiPeriodizeL2`,
  `inner_quasiPeriodizeL2_right`, `inner_quasiPeriodizeL2_left`.

## Source correspondence

- `\label{def:qp-char-space}`: `quasiPeriodicChar`, `IsQuasiPeriodic`, `quasiPeriodicExtend`,
  `unitIntervalMeasure`, `QuasiPeriodicL2`, `QuasiPeriodicL2.evalFun`,
  `QuasiPeriodicL2.ofFun`, `QuasiPeriodicL2.evalFun_ofFun_ae_eq_volume`.
- `\label{thm:qp-hilbert-basis}`: `quasiPeriodicModeFun`, `quasiPeriodicMode`,
  `orthonormal_quasiPeriodicMode`, `quasiPeriodicBasis`.
- `\label{thm:qp-feichtinger-periodize}`: `MemFeichtingerAlgebra`,
  `memFeichtingerAlgebra_iff_bargmann_integrable`, `MemFeichtingerAlgebra.memWienerShiftSpace`,
  `MemFeichtingerAlgebra.memWienerAmalgamCont`, `memFeichtingerAlgebra_gaussianWindow`,
  `quasiPeriodize`, `quasiPeriodizeL2`, `inner_quasiPeriodizeL2_right`,
  `inner_quasiPeriodizeL2_left`.
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate

namespace Gabor

/-! ### Quasi-periodic characters, functions, and canonical extension -/

/-- Unimodular character `χ_ν(k) = exp(2π i k ν)` on `ℤ` parameterized by `ν ∈ ℝ`. -/
def quasiPeriodicChar (ν : ℝ) (k : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (ν : ℂ))

theorem quasiPeriodicChar_def (ν : ℝ) (k : ℤ) :
    quasiPeriodicChar ν k = Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (ν : ℂ)) := by rfl

@[simp, grind =]
theorem quasiPeriodicChar_apply (ν : ℝ) (k : ℤ) :
    quasiPeriodicChar ν k = Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (ν : ℂ)) := by rfl

theorem quasiPeriodicChar_zero (ν : ℝ) : quasiPeriodicChar ν 0 = 1 := by
  simp

/-- Multiplicativity of `quasiPeriodicChar ν` with respect to integer addition. -/
theorem quasiPeriodicChar_add (ν : ℝ) (k m : ℤ) :
    quasiPeriodicChar ν (k + m) = quasiPeriodicChar ν k * quasiPeriodicChar ν m := by
  rw [quasiPeriodicChar_def, quasiPeriodicChar_def, quasiPeriodicChar_def, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- Negation formula for `quasiPeriodicChar ν`. -/
theorem quasiPeriodicChar_neg (ν : ℝ) (k : ℤ) :
    quasiPeriodicChar ν (-k) = (quasiPeriodicChar ν k)⁻¹ := by
  rw [quasiPeriodicChar_def, quasiPeriodicChar_def, ← Complex.exp_neg]
  congr 1; push_cast; ring

/-- Subtraction formula for `quasiPeriodicChar ν`. -/
theorem quasiPeriodicChar_sub (ν : ℝ) (k m : ℤ) :
    quasiPeriodicChar ν (k - m) = quasiPeriodicChar ν k * (quasiPeriodicChar ν m)⁻¹ := by
  rw [sub_eq_add_neg, quasiPeriodicChar_add, quasiPeriodicChar_neg]

theorem star_quasiPeriodicChar (ν : ℝ) (k : ℤ) :
    star (quasiPeriodicChar ν k) = quasiPeriodicChar ν (-k) := by
  rw [quasiPeriodicChar_def, quasiPeriodicChar_def, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast, Int.cast_neg]
  ring

theorem norm_quasiPeriodicChar (ν : ℝ) (k : ℤ) : ‖quasiPeriodicChar ν k‖ = 1 := by
  rw [quasiPeriodicChar_def,
    show 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (ν : ℂ) =
      ((2 * Real.pi * (k : ℝ) * ν : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- A function `f : ℝ → ℂ` is `ν`-quasi-periodic if `f (t + k) = exp(2π i k ν) * f t` for all
`k ∈ ℤ` and `t ∈ ℝ`. -/
def IsQuasiPeriodic (ν : ℝ) (f : ℝ → ℂ) : Prop :=
  ∀ (k : ℤ) (t : ℝ), f (t + k) = quasiPeriodicChar ν k * f t

theorem isQuasiPeriodic_def (ν : ℝ) (f : ℝ → ℂ) :
    IsQuasiPeriodic ν f = ∀ (k : ℤ) (t : ℝ), f (t + k) = quasiPeriodicChar ν k * f t := by rfl

@[simp, grind =]
theorem isQuasiPeriodic_iff {ν : ℝ} {f : ℝ → ℂ} :
    IsQuasiPeriodic ν f ↔ ∀ (k : ℤ) (t : ℝ), f (t + k) = quasiPeriodicChar ν k * f t := by rfl

/-- The identically zero function is `ν`-quasi-periodic. -/
theorem isQuasiPeriodic_zero (ν : ℝ) : IsQuasiPeriodic ν 0 := fun _ _ ↦ by simp

/-- Pointwise sum of two `ν`-quasi-periodic functions is `ν`-quasi-periodic. -/
theorem IsQuasiPeriodic.add {ν : ℝ} {f g : ℝ → ℂ} (hf : IsQuasiPeriodic ν f)
    (hg : IsQuasiPeriodic ν g) : IsQuasiPeriodic ν (fun t ↦ f t + g t) := fun k t ↦ by
  dsimp only
  rw [hf k t, hg k t, mul_add]

/-- Pointwise negation preserves `ν`-quasi-periodicity. -/
theorem IsQuasiPeriodic.neg {ν : ℝ} {f : ℝ → ℂ} (hf : IsQuasiPeriodic ν f) :
    IsQuasiPeriodic ν (fun t ↦ -f t) := fun k t ↦ by
  dsimp only
  rw [hf k t, mul_neg]

/-- Pointwise subtraction of `ν`-quasi-periodic functions is `ν`-quasi-periodic. -/
theorem IsQuasiPeriodic.sub {ν : ℝ} {f g : ℝ → ℂ} (hf : IsQuasiPeriodic ν f)
    (hg : IsQuasiPeriodic ν g) : IsQuasiPeriodic ν (fun t ↦ f t - g t) := fun k t ↦ by
  dsimp only
  rw [hf k t, hg k t, mul_sub]

/-- Scalar multiplication preserves `ν`-quasi-periodicity. -/
theorem IsQuasiPeriodic.const_mul {ν : ℝ} {f : ℝ → ℂ} (hf : IsQuasiPeriodic ν f) (c : ℂ) :
    IsQuasiPeriodic ν (fun t ↦ c * f t) := fun k t ↦ by
  dsimp only
  rw [hf k t, mul_left_comm]

/-- Subtraction shift formula `f (t - k) = χ_ν(-k) * f t` for `ν`-quasi-periodic functions. -/
theorem IsQuasiPeriodic.sub_int {ν : ℝ} {f : ℝ → ℂ} (hf : IsQuasiPeriodic ν f) (k : ℤ) (t : ℝ) :
    f (t - k) = quasiPeriodicChar ν (-k) * f t := by
  simpa only [Int.cast_neg, ← sub_eq_add_neg] using hf (-k) t

/-- If `f₁` and `f₂` are `ν`-quasi-periodic, then `t ↦ f₁ t * star (f₂ t)` is `1`-periodic. -/
theorem IsQuasiPeriodic.periodic_mul_star {ν : ℝ} {f₁ f₂ : ℝ → ℂ} (hf₁ : IsQuasiPeriodic ν f₁)
    (hf₂ : IsQuasiPeriodic ν f₂) : Function.Periodic (fun t : ℝ ↦ f₁ t * star (f₂ t)) 1 := by
  intro t
  dsimp only
  have h1 := hf₁ 1 t
  have h2 := hf₂ 1 t
  simp only [Int.cast_one] at h1 h2
  rw [h1, h2, star_mul', star_quasiPeriodicChar, quasiPeriodicChar_neg]
  have hne : quasiPeriodicChar ν 1 ≠ 0 := by
    intro h0; have := norm_quasiPeriodicChar ν 1; rw [h0, norm_zero] at this; exact zero_ne_one this
  calc (quasiPeriodicChar ν 1 * f₁ t) * ((quasiPeriodicChar ν 1)⁻¹ * star (f₂ t))
      = (quasiPeriodicChar ν 1 * (quasiPeriodicChar ν 1)⁻¹) * (f₁ t * star (f₂ t)) := by ring
    _ = f₁ t * star (f₂ t) := by rw [mul_inv_cancel₀ hne, one_mul]

/-- Shift invariance of unit-interval integrals `∫ t in [k, k + 1), f₁ t * star (f₂ t)` for
`ν`-quasi-periodic functions. -/
theorem IsQuasiPeriodic.setIntegral_mul_star_add_int {ν : ℝ} {f₁ f₂ : ℝ → ℂ}
    (hf₁ : IsQuasiPeriodic ν f₁) (hf₂ : IsQuasiPeriodic ν f₂) (k : ℤ) :
    (∫ t in Set.Ico (k : ℝ) ((k : ℝ) + 1), f₁ t * star (f₂ t)) =
      ∫ t in Set.Ico (0 : ℝ) 1, f₁ t * star (f₂ t) := by
  have hpre : (fun t : ℝ ↦ t + (k : ℝ)) ⁻¹' Set.Ico (k : ℝ) ((k : ℝ) + 1) = Set.Ico (0 : ℝ) 1 := by
    ext t; simp only [mem_preimage, mem_Ico]
    constructor <;> intro ⟨_, _⟩ <;> constructor <;> linarith
  have hmp := measurePreserving_add_right (volume : Measure ℝ) (k : ℝ)
  rw [← hmp.setIntegral_preimage_emb (measurableEmbedding_addRight (k : ℝ)), hpre]
  refine setIntegral_congr_fun measurableSet_Ico fun t _ ↦ ?_
  rw [hf₁ k t, hf₂ k t, star_mul', star_quasiPeriodicChar, quasiPeriodicChar_neg]
  have hne : quasiPeriodicChar ν k ≠ 0 := by
    intro h0; have := norm_quasiPeriodicChar ν k; rw [h0, norm_zero] at this; exact zero_ne_one this
  calc (quasiPeriodicChar ν k * f₁ t) * ((quasiPeriodicChar ν k)⁻¹ * star (f₂ t))
      = (quasiPeriodicChar ν k * (quasiPeriodicChar ν k)⁻¹) * (f₁ t * star (f₂ t)) := by ring
    _ = f₁ t * star (f₂ t) := by rw [mul_inv_cancel₀ hne, one_mul]

/-- Canonical `ν`-quasi-periodic extension of a function `f : ℝ → ℂ` from `[0, 1)` to all of `ℝ`,
defined by `quasiPeriodicExtend ν f t = χ_ν(⌊t⌋) * f (Int.fract t)`. -/
def quasiPeriodicExtend (ν : ℝ) (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  quasiPeriodicChar ν ⌊t⌋ * f (Int.fract t)

theorem quasiPeriodicExtend_def (ν : ℝ) (f : ℝ → ℂ) (t : ℝ) :
    quasiPeriodicExtend ν f t = quasiPeriodicChar ν ⌊t⌋ * f (Int.fract t) := by rfl

@[simp, grind =]
theorem quasiPeriodicExtend_apply (ν : ℝ) (f : ℝ → ℂ) (t : ℝ) :
    quasiPeriodicExtend ν f t = quasiPeriodicChar ν ⌊t⌋ * f (Int.fract t) := by rfl

/-- On `[0, 1)`, `quasiPeriodicExtend ν f` agrees identically with `f`. -/
theorem quasiPeriodicExtend_of_mem_Ico (ν : ℝ) (f : ℝ → ℂ) {t : ℝ}
    (ht : t ∈ Set.Ico (0 : ℝ) 1) : quasiPeriodicExtend ν f t = f t := by
  rw [quasiPeriodicExtend_def, Int.floor_eq_zero_iff.mpr ht, Int.fract_eq_self.mpr ht,
    quasiPeriodicChar_zero, one_mul]

/-- `quasiPeriodicExtend ν f` is `ν`-quasi-periodic on `ℝ` for every `f : ℝ → ℂ`. -/
theorem isQuasiPeriodic_quasiPeriodicExtend (ν : ℝ) (f : ℝ → ℂ) :
    IsQuasiPeriodic ν (quasiPeriodicExtend ν f) := by
  intro k t
  rw [quasiPeriodicExtend_def, quasiPeriodicExtend_def, Int.floor_add_intCast,
    Int.fract_add_intCast, quasiPeriodicChar_add, mul_comm (quasiPeriodicChar ν ⌊t⌋), mul_assoc]

/-- Every `ν`-quasi-periodic function equals its canonical extension from `[0, 1)`. -/
theorem IsQuasiPeriodic.quasiPeriodicExtend_eq {ν : ℝ} {f : ℝ → ℂ} (hf : IsQuasiPeriodic ν f) :
    quasiPeriodicExtend ν f = f := by
  funext t
  rw [quasiPeriodicExtend_def, ← hf ⌊t⌋ (Int.fract t), Int.fract_add_floor]

/-! ### The Hilbert space `QuasiPeriodicL2 ν` and its Fourier Hilbert basis -/

/-- Lebesgue measure restricted to the fundamental unit interval `[0, 1) ⊆ ℝ`. -/
def unitIntervalMeasure : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)

theorem unitIntervalMeasure_def :
    unitIntervalMeasure = (volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1) := by rfl

/-- Finiteness of `unitIntervalMeasure`. -/
theorem isFiniteMeasure_unitIntervalMeasure : IsFiniteMeasure unitIntervalMeasure :=
  ⟨by rw [unitIntervalMeasure_def, Measure.restrict_apply_univ, Real.volume_Ico]
      exact ENNReal.ofReal_lt_top⟩

/-- The complex Hilbert space `L²_ν(0, 1)` of measurable `ν`-quasi-periodic signals
square-integrable over `[0, 1)`, represented via its restriction `toUnitLp` in `L²([0, 1), ℂ)`
paired with the everywhere `ν`-quasi-periodic extension `QuasiPeriodicL2.evalFun`. -/
@[ext]
structure QuasiPeriodicL2 (ν : ℝ) where
  /-- Restriction of the `ν`-quasi-periodic class to `L²([0, 1), ℂ)`. -/
  toUnitLp : Lp ℂ 2 unitIntervalMeasure

namespace QuasiPeriodicL2

/-- Equivalence between `QuasiPeriodicL2 ν` and `Lp ℂ 2 unitIntervalMeasure`. -/
def equivUnitLp (ν : ℝ) : QuasiPeriodicL2 ν ≃ Lp ℂ 2 unitIntervalMeasure where
  toFun := toUnitLp
  invFun := mk
  left_inv f := by cases f; rfl
  right_inv _ := rfl

instance (ν : ℝ) : Zero (QuasiPeriodicL2 ν) := ⟨⟨0⟩⟩

instance (ν : ℝ) : Add (QuasiPeriodicL2 ν) := ⟨fun f g ↦ ⟨f.1 + g.1⟩⟩

instance (ν : ℝ) : Neg (QuasiPeriodicL2 ν) := ⟨fun f ↦ ⟨-f.1⟩⟩

instance (ν : ℝ) : Sub (QuasiPeriodicL2 ν) := ⟨fun f g ↦ ⟨f.1 - g.1⟩⟩

instance (ν : ℝ) : SMul ℕ (QuasiPeriodicL2 ν) := ⟨fun n f ↦ ⟨n • f.1⟩⟩

instance (ν : ℝ) : SMul ℤ (QuasiPeriodicL2 ν) := ⟨fun n f ↦ ⟨n • f.1⟩⟩

instance (ν : ℝ) {R : Type*} [SMul R (Lp ℂ 2 unitIntervalMeasure)] :
    SMul R (QuasiPeriodicL2 ν) := ⟨fun c f ↦ ⟨c • f.1⟩⟩

@[simp] theorem toUnitLp_zero (ν : ℝ) : (0 : QuasiPeriodicL2 ν).toUnitLp = 0 := by rfl

@[simp] theorem toUnitLp_add (ν : ℝ) (f g : QuasiPeriodicL2 ν) :
    (f + g).toUnitLp = f.toUnitLp + g.toUnitLp := by rfl

@[simp] theorem toUnitLp_neg (ν : ℝ) (f : QuasiPeriodicL2 ν) :
    (-f).toUnitLp = -f.toUnitLp := by rfl

@[simp] theorem toUnitLp_sub (ν : ℝ) (f g : QuasiPeriodicL2 ν) :
    (f - g).toUnitLp = f.toUnitLp - g.toUnitLp := by rfl

@[simp] theorem toUnitLp_smul (ν : ℝ) {R : Type*} [SMul R (Lp ℂ 2 unitIntervalMeasure)]
    (c : R) (f : QuasiPeriodicL2 ν) : (c • f).toUnitLp = c • f.toUnitLp := by rfl

/-- Injectivity of `toUnitLp`. -/
theorem toUnitLp_injective (ν : ℝ) : Function.Injective (toUnitLp (ν := ν)) :=
  fun _ _ h ↦ QuasiPeriodicL2.ext h

instance (ν : ℝ) : AddCommGroup (QuasiPeriodicL2 ν) :=
  (toUnitLp_injective ν).addCommGroup _ (toUnitLp_zero ν) (toUnitLp_add ν) (toUnitLp_neg ν)
    (toUnitLp_sub ν) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Additive monoid homomorphism sending `f : QuasiPeriodicL2 ν` to `f.toUnitLp`. -/
@[expose]
def toUnitLpAddMonoidHom (ν : ℝ) : QuasiPeriodicL2 ν →+ Lp ℂ 2 unitIntervalMeasure where
  toFun := toUnitLp
  map_zero' := rfl
  map_add' _ _ := rfl

instance (ν : ℝ) : NormedAddCommGroup (QuasiPeriodicL2 ν) :=
  NormedAddCommGroup.induced (QuasiPeriodicL2 ν) (Lp ℂ 2 unitIntervalMeasure)
    (toUnitLpAddMonoidHom ν) (fun _ _ h ↦ toUnitLp_injective ν h)

@[simp] theorem norm_toUnitLp (ν : ℝ) (f : QuasiPeriodicL2 ν) : ‖f.toUnitLp‖ = ‖f‖ := by rfl

@[simp] theorem dist_toUnitLp (ν : ℝ) (f g : QuasiPeriodicL2 ν) :
    dist f.toUnitLp g.toUnitLp = dist f g := by rfl

/-- Complex vector space structure on `QuasiPeriodicL2 ν`. -/
instance (ν : ℝ) : Module ℂ (QuasiPeriodicL2 ν) :=
  Function.Injective.module ℂ (toUnitLpAddMonoidHom ν) (fun _ _ h ↦ toUnitLp_injective ν h)
    fun _ _ ↦ rfl

instance (ν : ℝ) : NormedSpace ℂ (QuasiPeriodicL2 ν) where
  norm_smul_le c f := by simpa only [← norm_toUnitLp, toUnitLp_smul] using norm_smul_le c f.toUnitLp

instance (ν : ℝ) : Inner ℂ (QuasiPeriodicL2 ν) :=
  ⟨fun f g ↦ ⟪f.toUnitLp, g.toUnitLp⟫_ℂ⟩

@[simp] theorem inner_toUnitLp (ν : ℝ) (f g : QuasiPeriodicL2 ν) :
    ⟪f.toUnitLp, g.toUnitLp⟫_ℂ = ⟪f, g⟫_ℂ := by rfl

instance (ν : ℝ) : InnerProductSpace ℂ (QuasiPeriodicL2 ν) where
  norm_sq_eq_re_inner f := by
    simpa only [← norm_toUnitLp, ← inner_toUnitLp] using norm_sq_eq_re_inner (𝕜 := ℂ) f.toUnitLp
  conj_inner_symm f g := by
    simpa only [← inner_toUnitLp] using inner_conj_symm f.toUnitLp g.toUnitLp
  add_left f g h := by
    simpa only [← inner_toUnitLp, toUnitLp_add] using
      inner_add_left f.toUnitLp g.toUnitLp h.toUnitLp
  smul_left f g c := by
    simpa only [← inner_toUnitLp, toUnitLp_smul] using inner_smul_left f.toUnitLp g.toUnitLp c

/-- Linear isometric equivalence between `QuasiPeriodicL2 ν` and `Lp ℂ 2 unitIntervalMeasure`. -/
def linearIsometryEquivUnitLp (ν : ℝ) :
    QuasiPeriodicL2 ν ≃ₗᵢ[ℂ] Lp ℂ 2 unitIntervalMeasure where
  toFun := toUnitLp
  invFun := mk
  left_inv f := by cases f; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := by simp
  norm_map' _ := rfl

instance (ν : ℝ) : CompleteSpace (QuasiPeriodicL2 ν) :=
  Metric.complete_of_cauchySeq_tendsto fun u hu ↦ by
    have hu_lp : CauchySeq (fun n ↦ (u n).toUnitLp) :=
      Metric.cauchySeq_iff.mpr fun ε hε ↦ by
        obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
        exact ⟨N, fun m hm n hn ↦ by simpa only [dist_toUnitLp] using hN m hm n hn⟩
    obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hu_lp
    refine ⟨⟨v⟩, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
    simpa only [← dist_toUnitLp] using tendsto_iff_dist_tendsto_zero.mp hv

/-- Canonical everywhere `ν`-quasi-periodic representative `evalFun f : ℝ → ℂ` of
`f ∈ L²_ν(0, 1)`. -/
def evalFun {ν : ℝ} (f : QuasiPeriodicL2 ν) : ℝ → ℂ :=
  quasiPeriodicExtend ν (f.toUnitLp : ℝ → ℂ)

theorem evalFun_def {ν : ℝ} (f : QuasiPeriodicL2 ν) :
    f.evalFun = quasiPeriodicExtend ν (f.toUnitLp : ℝ → ℂ) := by rfl

/-- For every `f : QuasiPeriodicL2 ν`, `f.evalFun` satisfies the `ν`-quasi-periodic functional
equation at every point of `ℝ`. -/
theorem isQuasiPeriodic_evalFun {ν : ℝ} (f : QuasiPeriodicL2 ν) :
    IsQuasiPeriodic ν f.evalFun :=
  isQuasiPeriodic_quasiPeriodicExtend ν (f.toUnitLp : ℝ → ℂ)

/-- On `[0, 1)`, `f.evalFun` agrees almost everywhere with `f.toUnitLp`. -/
theorem evalFun_ae_eq_toUnitLp {ν : ℝ} (f : QuasiPeriodicL2 ν) :
    f.evalFun =ᵐ[unitIntervalMeasure] (f.toUnitLp : ℝ → ℂ) := by
  change ∀ᵐ t ∂(volume.restrict (Set.Ico (0 : ℝ) 1)), f.evalFun t = (f.toUnitLp : ℝ → ℂ) t
  rw [ae_restrict_iff' measurableSet_Ico]
  exact .of_forall fun t ht ↦ quasiPeriodicExtend_of_mem_Ico ν (f.toUnitLp : ℝ → ℂ) ht

private lemma huniv_Ico_int : (⋃ k : ℤ, Set.Ico (k : ℝ) ((k : ℝ) + 1)) = Set.univ := by
  ext x; exact ⟨fun _ ↦ trivial,
    fun _ ↦ mem_iUnion.mpr ⟨⌊x⌋, Int.floor_le x, Int.lt_floor_add_one x⟩⟩

/-- `f.evalFun` is Lebesgue almost everywhere strongly measurable on all of `ℝ`. -/
theorem aestronglyMeasurable_evalFun {ν : ℝ} (f : QuasiPeriodicL2 ν) :
    AEStronglyMeasurable f.evalFun (volume : Measure ℝ) := by
  obtain ⟨u₀, hu₀_meas, hu₀_ae⟩ := Lp.aestronglyMeasurable f.toUnitLp
  have hmeas_ext : StronglyMeasurable (quasiPeriodicExtend ν u₀) := by
    refine StronglyMeasurable.mul ?_ (hu₀_meas.comp_measurable measurable_fract)
    have hcont : Continuous (fun n : ℤ ↦ quasiPeriodicChar ν n) := continuous_of_discreteTopology
    exact (hcont.measurable.comp Int.measurable_floor).stronglyMeasurable
  refine hmeas_ext.aestronglyMeasurable.congr ?_
  change ∀ᵐ x ∂volume, quasiPeriodicExtend ν u₀ x = f.evalFun x
  rw [← Measure.restrict_univ (μ := volume), ← huniv_Ico_int, ae_restrict_iUnion_iff]
  intro k
  have hae_Ico : ∀ᵐ t ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      (f.toUnitLp : ℝ → ℂ) t = u₀ t := hu₀_ae
  rw [ae_restrict_iff' measurableSet_Ico] at hae_Ico ⊢
  have hshift :=
    (measurePreserving_sub_right (volume : Measure ℝ) (k : ℝ)).quasiMeasurePreserving.ae hae_Ico
  filter_upwards [hshift] with x hx hxk
  have hmem0 : x - (k : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by
    simp only [mem_Ico] at hxk ⊢; constructor <;> linarith
  have heq0 : (f.toUnitLp : ℝ → ℂ) (x - k) = u₀ (x - k) := hx hmem0
  have hfl : ⌊x⌋ = k := Int.floor_eq_iff.mpr hxk
  have hfr : Int.fract x = x - k := by rw [Int.fract, hfl]
  rw [quasiPeriodicExtend_def, evalFun_def, quasiPeriodicExtend_def, hfr, heq0]

/-- Squared norm on `QuasiPeriodicL2 ν` as the Lebesgue integral over `[0, 1)`. -/
theorem norm_sq_eq_integral {ν : ℝ} (f : QuasiPeriodicL2 ν) :
    ‖f‖ ^ 2 = ∫ t in Set.Ico (0 : ℝ) 1, ‖f.evalFun t‖ ^ 2 := by
  have hu : MemLp (f.toUnitLp : ℝ → ℂ) 2 unitIntervalMeasure := Lp.memLp f.toUnitLp
  have hint : Integrable (fun t : ℝ ↦ ‖(f.toUnitLp : ℝ → ℂ) t‖ ^ 2) unitIntervalMeasure :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f.toUnitLp)).mp hu
  have hnorm : ‖f.toUnitLp‖ ^ 2 = ∫ t, ‖(f.toUnitLp : ℝ → ℂ) t‖ ^ 2 ∂unitIntervalMeasure := by
    have hto : hu.toLp (f.toUnitLp : ℝ → ℂ) = f.toUnitLp := Lp.ext hu.coeFn_toLp
    have h2 : eLpNorm (f.toUnitLp : ℝ → ℂ) 2 unitIntervalMeasure =
        ENNReal.ofReal ‖f.toUnitLp‖ := by
      have hn := Lp.norm_toLp (f := (f.toUnitLp : ℝ → ℂ)) hu
      rw [hto] at hn
      rw [hn, ENNReal.ofReal_toReal hu.eLpNorm_lt_top.ne]
    have hl : (eLpNorm (f.toUnitLp : ℝ → ℂ) 2 unitIntervalMeasure) ^ (2 : ℝ) =
        ∫⁻ t, ‖(f.toUnitLp : ℝ → ℂ) t‖ₑ ^ (2 : ℝ) ∂unitIntervalMeasure := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        hu.aestronglyMeasurable]
      simp only [ENNReal.toReal_ofNat, one_div]
      rw [← ENNReal.rpow_mul, inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one]
    have hpow : ENNReal.ofReal (‖f.toUnitLp‖ ^ 2) =
        (eLpNorm (f.toUnitLp : ℝ → ℂ) 2 unitIntervalMeasure) ^ (2 : ℝ) := by
      rw [h2, ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _)]
    have hof : ENNReal.ofReal (‖f.toUnitLp‖ ^ 2) =
        ENNReal.ofReal (∫ t, ‖(f.toUnitLp : ℝ → ℂ) t‖ ^ 2 ∂unitIntervalMeasure) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _), hpow, hl]
      refine lintegral_congr fun t ↦ ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two]
    exact (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _)
      (integral_nonneg fun _ ↦ sq_nonneg _)).mp hof
  rw [← norm_toUnitLp, hnorm, ← unitIntervalMeasure_def]
  exact integral_congr_ae (f.evalFun_ae_eq_toUnitLp.symm.mono fun t ht ↦ by dsimp only; rw [ht])

/-- Inner product on `QuasiPeriodicL2 ν` as the Lebesgue integral over `[0, 1)`. -/
theorem inner_eq_integral {ν : ℝ} (f g : QuasiPeriodicL2 ν) :
    ⟪f, g⟫_ℂ = ∫ t in Set.Ico (0 : ℝ) 1, star (f.evalFun t) * g.evalFun t := by
  rw [← inner_toUnitLp, L2.inner_def, ← unitIntervalMeasure_def]
  refine integral_congr_ae ?_
  filter_upwards [f.evalFun_ae_eq_toUnitLp, g.evalFun_ae_eq_toUnitLp] with t hf hg
  rw [hf, hg, RCLike.inner_apply, starRingEnd_apply, mul_comm]

/-- Lift any function `f : ℝ → ℂ` with `MemLp f 2 unitIntervalMeasure` to `QuasiPeriodicL2 ν`. -/
def ofFun (ν : ℝ) {f : ℝ → ℂ} (hf : MemLp f 2 unitIntervalMeasure) : QuasiPeriodicL2 ν :=
  ⟨hf.toLp f⟩

theorem ofFun_def (ν : ℝ) {f : ℝ → ℂ} (hf : MemLp f 2 unitIntervalMeasure) :
    ofFun ν hf = ⟨hf.toLp f⟩ := by rfl

/-- When `f` is `ν`-quasi-periodic and square-integrable on `[0, 1)`, the canonical representative
`(ofFun ν hf_mem).evalFun` agrees with `f` almost everywhere on the entire real line. -/
theorem evalFun_ofFun_ae_eq_volume {ν : ℝ} {f : ℝ → ℂ} (hf_qp : IsQuasiPeriodic ν f)
    (hf_mem : MemLp f 2 unitIntervalMeasure) :
    (ofFun ν hf_mem).evalFun =ᵐ[volume] f := by
  change ∀ᵐ x ∂volume, (ofFun ν hf_mem).evalFun x = f x
  rw [← Measure.restrict_univ (μ := volume), ← huniv_Ico_int, ae_restrict_iUnion_iff]
  intro k
  have hae0 : ∀ᵐ t ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      ((ofFun ν hf_mem).toUnitLp : ℝ → ℂ) t = f t := hf_mem.coeFn_toLp
  rw [ae_restrict_iff' measurableSet_Ico] at hae0 ⊢
  have hshift :=
    (measurePreserving_sub_right (volume : Measure ℝ) (k : ℝ)).quasiMeasurePreserving.ae hae0
  filter_upwards [hshift] with x hx hxk
  have hmem0 : x - (k : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by
    simp only [mem_Ico] at hxk ⊢; constructor <;> linarith
  have hfl : ⌊x⌋ = k := Int.floor_eq_iff.mpr hxk
  have hfr : Int.fract x = x - k := by rw [Int.fract, hfl]
  rw [evalFun_def, quasiPeriodicExtend_def, hfr, hx hmem0, ← hfr, ← hf_qp ⌊x⌋ (Int.fract x),
    Int.fract_add_floor]

end QuasiPeriodicL2

/-- Shifted complex exponential mode `e_{k,ν}(t) = exp(2π i t (ν + k))`. -/
def quasiPeriodicModeFun (ν : ℝ) (k : ℤ) (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * ((ν : ℂ) + (k : ℂ)))

theorem quasiPeriodicModeFun_def (ν : ℝ) (k : ℤ) (t : ℝ) :
    quasiPeriodicModeFun ν k t =
      Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * ((ν : ℂ) + (k : ℂ))) := by rfl

@[simp, grind =]
theorem quasiPeriodicModeFun_apply (ν : ℝ) (k : ℤ) (t : ℝ) :
    quasiPeriodicModeFun ν k t =
      Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * ((ν : ℂ) + (k : ℂ))) := by rfl

theorem norm_quasiPeriodicModeFun (ν : ℝ) (k : ℤ) (t : ℝ) :
    ‖quasiPeriodicModeFun ν k t‖ = 1 := by
  rw [quasiPeriodicModeFun_def,
    show 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * ((ν : ℂ) + (k : ℂ)) =
      ((2 * Real.pi * t * (ν + k) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- Every shifted exponential mode `quasiPeriodicModeFun ν k` is `ν`-quasi-periodic on `ℝ`. -/
theorem isQuasiPeriodic_quasiPeriodicModeFun (ν : ℝ) (k : ℤ) :
    IsQuasiPeriodic ν (quasiPeriodicModeFun ν k) := by
  intro m t
  rw [quasiPeriodicModeFun_def, quasiPeriodicModeFun_def, quasiPeriodicChar_def, ← Complex.exp_add]
  have hexp : 2 * (Real.pi : ℂ) * Complex.I * ((t + (m : ℝ) : ℝ) : ℂ) * ((ν : ℂ) + (k : ℂ)) =
      (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (ν : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * ((ν : ℂ) + (k : ℂ))) +
        ((m * k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- `quasiPeriodicModeFun ν k` belongs to `L²([0, 1), ℂ)`. -/
theorem memLp_quasiPeriodicModeFun (ν : ℝ) (k : ℤ) :
    MemLp (quasiPeriodicModeFun ν k) 2 unitIntervalMeasure := by
  have := isFiniteMeasure_unitIntervalMeasure
  exact MemLp.of_bound (by unfold quasiPeriodicModeFun; fun_prop :
    Continuous (quasiPeriodicModeFun ν k)).aestronglyMeasurable 1
    (.of_forall fun t ↦ (norm_quasiPeriodicModeFun ν k t).le)

/-- The `k`-th shifted exponential mode `e_{k,ν}` as an element of `QuasiPeriodicL2 ν`. -/
def quasiPeriodicMode (ν : ℝ) (k : ℤ) : QuasiPeriodicL2 ν :=
  QuasiPeriodicL2.ofFun ν (memLp_quasiPeriodicModeFun ν k)

theorem quasiPeriodicMode_def (ν : ℝ) (k : ℤ) :
    quasiPeriodicMode ν k = QuasiPeriodicL2.ofFun ν (memLp_quasiPeriodicModeFun ν k) := by rfl

/-- `(quasiPeriodicMode ν k).evalFun` agrees with `quasiPeriodicModeFun ν k` a.e. on `ℝ`. -/
theorem evalFun_quasiPeriodicMode_ae_eq (ν : ℝ) (k : ℤ) :
    (quasiPeriodicMode ν k).evalFun =ᵐ[volume] quasiPeriodicModeFun ν k :=
  QuasiPeriodicL2.evalFun_ofFun_ae_eq_volume (isQuasiPeriodic_quasiPeriodicModeFun ν k)
    (memLp_quasiPeriodicModeFun ν k)

/-- Integral over `[0, 1)` of an integer complex exponential `exp(2π i m t)`. -/
theorem integral_Ico_exp_int (m : ℤ) :
    (∫ t in Set.Ico (0 : ℝ) 1, Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ))) =
      if m = 0 then 1 else 0 := by
  rw [Measure.restrict_congr_set Ico_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  by_cases hm : m = 0
  · subst hm; simp
  · simp only [hm, ↓reduceIte]
    have hc_ne : (2 * Real.pi * Complex.I * (m : ℂ)) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero, hm]
    have hderiv : ∀ x : ℝ, HasDerivAt
        (fun t : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) /
          (2 * Real.pi * Complex.I * (m : ℂ)))
        (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ))) x := fun x ↦ by
      have hd1 : HasDerivAt (fun t : ℝ ↦ (2 * Real.pi * Complex.I * (m : ℂ)) * (t : ℂ))
          (2 * Real.pi * Complex.I * (m : ℂ)) x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul
          (2 * Real.pi * Complex.I * (m : ℂ))
      simpa [mul_div_cancel_right₀ _ hc_ne] using (hd1.cexp).div_const
        (2 * Real.pi * Complex.I * (m : ℂ))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
      ((by fun_prop : Continuous fun t : ℝ ↦
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ))).intervalIntegrable 0 1)]
    have hexp1 : Complex.exp (2 * Real.pi * Complex.I * (m : ℂ)) = 1 := by
      simpa [mul_comm] using Complex.exp_int_mul_two_pi_mul_I m
    rw [Complex.ofReal_one, mul_one, hexp1, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      sub_self]

/-- The family `quasiPeriodicMode ν` is orthonormal in `QuasiPeriodicL2 ν`. -/
theorem orthonormal_quasiPeriodicMode (ν : ℝ) : Orthonormal ℂ (quasiPeriodicMode ν) := by
  rw [orthonormal_iff_ite]; intro k m
  rw [QuasiPeriodicL2.inner_eq_integral]
  have hae_k : ∀ᵐ t ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      (quasiPeriodicMode ν k).evalFun t = quasiPeriodicModeFun ν k t :=
    ae_restrict_of_ae (evalFun_quasiPeriodicMode_ae_eq ν k)
  have hae_m : ∀ᵐ t ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      (quasiPeriodicMode ν m).evalFun t = quasiPeriodicModeFun ν m t :=
    ae_restrict_of_ae (evalFun_quasiPeriodicMode_ae_eq ν m)
  have hcongr : (∫ t in Set.Ico (0 : ℝ) 1,
      star ((quasiPeriodicMode ν k).evalFun t) * (quasiPeriodicMode ν m).evalFun t) =
      ∫ t in Set.Ico (0 : ℝ) 1,
        Complex.exp (2 * Real.pi * Complex.I * ((m - k : ℤ) : ℂ) * (t : ℂ)) := by
    refine integral_congr_ae ?_
    filter_upwards [hae_k, hae_m] with t htk htm
    rw [htk, htm, quasiPeriodicModeFun_def, quasiPeriodicModeFun_def, Complex.star_def,
      ← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_mul, map_add, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast]
    push_cast; ring
  rw [hcongr, integral_Ico_exp_int]
  by_cases hkm : k = m
  · subst hkm; simp
  · simp [sub_eq_zero, Ne.symm hkm, hkm]

/-- Nontriviality of `QuasiPeriodicL2 ν`. -/
instance (ν : ℝ) : Nontrivial (QuasiPeriodicL2 ν) :=
  ⟨⟨0, quasiPeriodicMode ν 0, fun h ↦ by
    have hnorm := (orthonormal_quasiPeriodicMode ν).norm_eq_one 0
    rw [← h, norm_zero] at hnorm
    exact zero_ne_one hnorm⟩⟩

/-- The complete orthonormal Hilbert basis `(e_{k,ν})_{k ∈ ℤ}` of `QuasiPeriodicL2 ν`. -/
def quasiPeriodicBasis (ν : ℝ) : HilbertBasis ℤ ℂ (QuasiPeriodicL2 ν) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_quasiPeriodicMode ν) <| by
    rw [Submodule.eq_bot_iff]; intro f hf
    let g : ℝ → ℂ := fun t ↦ Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (ν : ℂ)) *
      (f.toUnitLp : ℝ → ℂ) t
    have := isFiniteMeasure_unitIntervalMeasure
    have hg_mem : MemLp g 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
      rw [← Measure.restrict_congr_set Ico_ae_eq_Ioc, ← unitIntervalMeasure_def]
      refine (Lp.memLp f.toUnitLp).norm.mono'
        ((by fun_prop : Continuous fun t : ℝ ↦
          Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (ν : ℂ))).aestronglyMeasurable.mul
          (Lp.aestronglyMeasurable f.toUnitLp)) (.of_forall fun t ↦ ?_)
      dsimp only [g]
      rw [norm_mul, show -2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (ν : ℂ) =
        ((-2 * Real.pi * t * ν : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
    have hcoeff : ∀ k : ℤ, fourierCoeffOn (zero_lt_one : (0 : ℝ) < 1) g k = 0 := fun k ↦ by
      have hk0 : ⟪quasiPeriodicMode ν k, f⟫_ℂ = 0 :=
        hf (quasiPeriodicMode ν k) (Submodule.subset_span ⟨k, rfl⟩)
      rw [fourierCoeffOn_eq_integral, sub_zero, one_div_one, one_smul,
        intervalIntegral.integral_of_le zero_le_one,
        ← Measure.restrict_congr_set Ico_ae_eq_Ioc, ← hk0, QuasiPeriodicL2.inner_eq_integral]
      have hae_k : ∀ᵐ t ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
          (quasiPeriodicMode ν k).evalFun t = quasiPeriodicModeFun ν k t :=
        ae_restrict_of_ae (evalFun_quasiPeriodicMode_ae_eq ν k)
      have hae_f : ∀ᵐ t ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
          f.evalFun t = (f.toUnitLp : ℝ → ℂ) t := f.evalFun_ae_eq_toUnitLp
      refine integral_congr_ae ?_
      filter_upwards [hae_k, hae_f] with t htk htf
      dsimp only [g]
      rw [htk, htf, fourier_coe_apply, smul_eq_mul, quasiPeriodicModeFun_def, Complex.star_def,
        ← Complex.exp_conj, ← mul_assoc, ← Complex.exp_add]
      congr 2
      simp only [map_mul, map_add, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast]
      push_cast; ring
    have hP := hasSum_sq_fourierCoeffOn (zero_lt_one : (0 : ℝ) < 1) hg_mem
    simp only [sub_zero, inv_one, one_smul, hcoeff, norm_zero, zero_pow two_ne_zero] at hP
    rw [intervalIntegral.integral_of_le zero_le_one,
      ← Measure.restrict_congr_set Ico_ae_eq_Ioc] at hP
    have hg_sq : Integrable (fun t : ℝ ↦ ‖g t‖ ^ 2) (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
      rwa [Measure.restrict_congr_set Ico_ae_eq_Ioc,
        ← memLp_two_iff_integrable_sq_norm hg_mem.aestronglyMeasurable]
    have hzero_ae : (f.toUnitLp : ℝ → ℂ) =ᵐ[unitIntervalMeasure] 0 :=
      ((integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
        hg_sq).mp (hasSum_zero.unique hP).symm).mono fun t ht ↦ by
          have hgt : g t = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp ht)
          exact (mul_eq_zero.mp hgt).resolve_left (Complex.exp_ne_zero _)
    exact QuasiPeriodicL2.ext (Lp.ext (hzero_ae.trans (Lp.coeFn_zero ℂ 2 unitIntervalMeasure).symm))

@[simp]
theorem coe_quasiPeriodicBasis (ν : ℝ) : ⇑(quasiPeriodicBasis ν) = quasiPeriodicMode ν := by
  ext k : 1
  simp [quasiPeriodicBasis]

/-! ### Feichtinger's Segal algebra `S₀(ℝ)` and the quasi-periodization operator `Σ_ν` -/

/-- A function `g : ℝ → ℂ` belongs to Feichtinger's Segal algebra `S₀(ℝ)` if `g` is continuous,
square-integrable on `ℝ`, and its Gaussian-window short-time Fourier transform `V_{h₀} g` is
Lebesgue integrable over phase space `ℝ × ℝ`. -/
def MemFeichtingerAlgebra (g : ℝ → ℂ) : Prop :=
  Continuous g ∧ ∃ hg : MemLp g 2 (volume : Measure ℝ),
    Integrable (fun p : ℝ × ℝ ↦ stft gaussianWindowLp (hg.toLp g) p.1 p.2)
      (volume : Measure (ℝ × ℝ))

theorem memFeichtingerAlgebra_def (g : ℝ → ℂ) :
    MemFeichtingerAlgebra g = (Continuous g ∧ ∃ hg : MemLp g 2 (volume : Measure ℝ),
      Integrable (fun p : ℝ × ℝ ↦ stft gaussianWindowLp (hg.toLp g) p.1 p.2)
        (volume : Measure (ℝ × ℝ))) := by rfl

@[simp, grind =]
theorem memFeichtingerAlgebra_iff {g : ℝ → ℂ} :
    MemFeichtingerAlgebra g ↔ Continuous g ∧ ∃ hg : MemLp g 2 (volume : Measure ℝ),
      Integrable (fun p : ℝ × ℝ ↦ stft gaussianWindowLp (hg.toLp g) p.1 p.2)
        (volume : Measure (ℝ × ℝ)) := by rfl

/-- Continuity of elements of `S₀(ℝ)`. -/
theorem MemFeichtingerAlgebra.continuous {g : ℝ → ℂ} (hg : MemFeichtingerAlgebra g) :
    Continuous g := hg.1

/-- `L²(ℝ)` membership of elements of `S₀(ℝ)`. -/
theorem MemFeichtingerAlgebra.memLp_two {g : ℝ → ℂ} (hg : MemFeichtingerAlgebra g) :
    MemLp g 2 (volume : Measure ℝ) := hg.2.choose

/-- Phase-space `L¹(ℝ × ℝ)` integrability of `V_{h₀} g` for `g ∈ S₀(ℝ)`. -/
theorem MemFeichtingerAlgebra.integrable_stft_gaussianWindow {g : ℝ → ℂ}
    (hg : MemFeichtingerAlgebra g) :
    Integrable (fun p : ℝ × ℝ ↦ stft gaussianWindowLp (hg.memLp_two.toLp g) p.1 p.2)
      (volume : Measure (ℝ × ℝ)) := hg.2.choose_spec

/-- Equivalence between `MemFeichtingerAlgebra g` and `L¹`-Fock integrability
`∫ z : ℂ, ‖B_π g(z)‖ * exp (-(π / 2) ‖z‖²) < ∞` of the `π`-scaled Bargmann transform. -/
theorem memFeichtingerAlgebra_iff_bargmann_integrable {g : ℝ → ℂ} :
    MemFeichtingerAlgebra g ↔ Continuous g ∧ ∃ hg : MemLp g 2 (volume : Measure ℝ),
      Integrable (fun z : ℂ ↦
        (bargmannTransformPi (hg.toLp g) z) * Real.exp (-(Real.pi / 2) * ‖z‖ ^ 2))
        (volume : Measure ℂ) := by
  let eHomeo : ℂ ≃ₜ ℝ × ℝ :=
    Complex.equivRealProdCLM.toHomeomorph.trans
      (Homeomorph.prodCongr (Homeomorph.refl ℝ) (Homeomorph.neg ℝ))
  let e : ℂ ≃ᵐ ℝ × ℝ := eHomeo.toMeasurableEquiv
  have hmp : MeasurePreserving e (volume : Measure ℂ) (volume : Measure (ℝ × ℝ)) := by
    have h1 := Complex.volume_preserving_equiv_real_prod
    have h2 : MeasurePreserving (Prod.map (id : ℝ → ℝ) (Neg.neg : ℝ → ℝ))
        (volume.prod volume) (volume.prod volume) :=
      (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)
    rw [← Measure.volume_eq_prod] at h2
    exact h2.comp h1
  rw [memFeichtingerAlgebra_iff]
  refine and_congr_right fun _ ↦ exists_congr fun hg ↦ ?_
  rw [← hmp.integrable_comp_emb e.measurableEmbedding]
  have hnorm_eq : ∀ z : ℂ,
      ‖(fun p : ℝ × ℝ ↦ stft gaussianWindowLp (hg.toLp g) p.1 p.2) (e z)‖ =
        ‖bargmannTransformPi (hg.toLp g) z * Real.exp (-(Real.pi / 2) * ‖z‖ ^ 2)‖ := fun z ↦ by
    have hez : e z = (z.re, -z.im) := rfl
    rw [hez, ← stft_gaussianWindowLp_mul_bargmannEta (hg.toLp g) z]
    rw [norm_mul, norm_mul, norm_bargmannEta, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_nonneg _), mul_assoc, ← Real.exp_add]
    have hadd : Real.pi / 2 * ‖z‖ ^ 2 + -(Real.pi / 2) * ‖z‖ ^ 2 = 0 := by ring
    rw [hadd, Real.exp_zero, mul_one]
  constructor
  · intro hint
    refine hint.norm.mono'
      (((differentiable_bargmannTransformPi (hg.toLp g)).continuous.mul
        (by fun_prop)).aestronglyMeasurable) (.of_forall fun z ↦ (hnorm_eq z).symm.le)
  · intro hint
    refine hint.norm.mono'
      (((continuous_stft gaussianWindowLp (hg.toLp g)).comp
        eHomeo.continuous).aestronglyMeasurable) (.of_forall fun z ↦ (hnorm_eq z).le)

/-- `0 ∈ S₀(ℝ)`. -/
theorem memFeichtingerAlgebra_zero : MemFeichtingerAlgebra 0 := by
  refine ⟨continuous_zero, MemLp.zero, ?_⟩
  have h0 : (MemLp.zero : MemLp (0 : ℝ → ℂ) 2 volume).toLp 0 = 0 := by simp
  rw [h0]
  simp_rw [stft_zero_right]
  exact integrable_zero _ _ _

/-- `S₀(ℝ)` is closed under addition. -/
theorem MemFeichtingerAlgebra.add {f g : ℝ → ℂ} (hf : MemFeichtingerAlgebra f)
    (hg : MemFeichtingerAlgebra g) : MemFeichtingerAlgebra (fun t ↦ f t + g t) := by
  refine ⟨hf.continuous.add hg.continuous, hf.memLp_two.add hg.memLp_two, ?_⟩
  have hadd : (hf.memLp_two.add hg.memLp_two).toLp (fun t ↦ f t + g t) =
      hf.memLp_two.toLp f + hg.memLp_two.toLp g :=
    MemLp.toLp_add hf.memLp_two hg.memLp_two
  rw [hadd]
  simp_rw [stft_add_right]
  exact hf.integrable_stft_gaussianWindow.add hg.integrable_stft_gaussianWindow

/-- `S₀(ℝ)` is closed under scalar multiplication. -/
theorem MemFeichtingerAlgebra.const_mul {g : ℝ → ℂ} (hg : MemFeichtingerAlgebra g) (c : ℂ) :
    MemFeichtingerAlgebra (fun t ↦ c * g t) := by
  refine ⟨continuous_const.mul hg.continuous, hg.memLp_two.const_mul c, ?_⟩
  have hsmul : (hg.memLp_two.const_mul c).toLp (fun t ↦ c * g t) = c • hg.memLp_two.toLp g :=
    MemLp.toLp_const_smul c hg.memLp_two
  rw [hsmul]
  simp_rw [stft_smul_right]
  exact hg.integrable_stft_gaussianWindow.const_mul c

/-- `S₀(ℝ)` is closed under time-frequency shifts `M_b T_a`. -/
theorem MemFeichtingerAlgebra.timeFreqShift {g : ℝ → ℂ} (hg : MemFeichtingerAlgebra g)
    (a b : ℝ) : MemFeichtingerAlgebra (timeFreqShiftFun a b g) := by
  have hcont : Continuous (timeFreqShiftFun a b g) := by
    have heq : timeFreqShiftFun a b g = fun x : ℝ ↦
        Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) * (x : ℂ)) * g (x - a) :=
      funext (timeFreqShiftFun_apply a b g)
    rw [heq]
    exact (by fun_prop : Continuous fun x : ℝ ↦
      Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) * (x : ℂ))).mul
      (hg.continuous.comp (continuous_id.sub continuous_const))
  have hmem : MemLp (timeFreqShiftFun a b g) 2 (volume : Measure ℝ) :=
    (Lp.memLp (timeFreqShiftLp a b (hg.memLp_two.toLp g))).ae_eq
      (coeFn_timeFreqShiftLp_toLp a b hg.memLp_two)
  refine ⟨hcont, hmem, ?_⟩
  have htoLp : hmem.toLp (timeFreqShiftFun a b g) =
      timeFreqShiftLp a b (hg.memLp_two.toLp g) :=
    Lp.ext (hmem.coeFn_toLp.trans (coeFn_timeFreqShiftLp_toLp a b hg.memLp_two).symm)
  rw [htoLp]
  have hshift_stft : ∀ p : ℝ × ℝ,
      ‖stft gaussianWindowLp (timeFreqShiftLp a b (hg.memLp_two.toLp g)) p.1 p.2‖ =
        ‖stft gaussianWindowLp (hg.memLp_two.toLp g) (p.1 - a) (p.2 - b)‖ := fun p ↦ by
    rw [stft_eq_integral, stft_eq_integral]
    have hae := coeFn_timeFreqShiftLp_toLp a b hg.memLp_two
    have hg_ae := hg.memLp_two.coeFn_toLp
    have h1 : (∫ t : ℝ, (timeFreqShiftLp a b (hg.memLp_two.toLp g) : ℝ → ℂ) t *
        star ((gaussianWindowLp : ℝ → ℂ) (t - p.1)) *
        Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (p.2 : ℂ))) =
        ∫ t : ℝ, g (t - a) * star (gaussianWindow (t - p.1)) *
          Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * ((p.2 - b : ℝ) : ℂ)) := by
      refine integral_congr_ae ?_
      have hg_sub : (fun t : ℝ ↦ (gaussianWindowLp : ℝ → ℂ) (t - p.1)) =ᵐ[volume]
          fun t ↦ gaussianWindow (t - p.1) :=
        (measurePreserving_sub_right volume p.1).quasiMeasurePreserving.ae_eq_comp
          coeFn_gaussianWindowLp
      filter_upwards [hae, hg_sub] with t ht hgt
      rw [ht, hgt, timeFreqShiftFun_apply]
      calc (Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) * (t : ℂ)) * g (t - a)) *
            star (gaussianWindow (t - p.1)) *
            Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (p.2 : ℂ))
          = g (t - a) * star (gaussianWindow (t - p.1)) *
            (Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) * (t : ℂ)) *
              Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (p.2 : ℂ))) := by ring
        _ = _ := by rw [← Complex.exp_add]; congr 2; push_cast; ring
    have h2 : (∫ u : ℝ, (hg.memLp_two.toLp g : ℝ → ℂ) u *
        star ((gaussianWindowLp : ℝ → ℂ) (u - (p.1 - a))) *
        Complex.exp (-2 * Real.pi * Complex.I * (u : ℂ) * ((p.2 - b : ℝ) : ℂ))) =
        ∫ u : ℝ, g u * star (gaussianWindow (u - (p.1 - a))) *
          Complex.exp (-2 * Real.pi * Complex.I * (u : ℂ) * ((p.2 - b : ℝ) : ℂ)) := by
      refine integral_congr_ae ?_
      have hg_sub : (fun u : ℝ ↦ (gaussianWindowLp : ℝ → ℂ) (u - (p.1 - a))) =ᵐ[volume]
          fun u ↦ gaussianWindow (u - (p.1 - a)) :=
        (measurePreserving_sub_right volume (p.1 - a)).quasiMeasurePreserving.ae_eq_comp
          coeFn_gaussianWindowLp
      filter_upwards [hg_ae, hg_sub] with u hu hgu
      rw [hu, hgu]
    rw [h1, h2]
    have hcov := (measurePreserving_sub_right (volume : Measure ℝ) a).integral_comp
      (measurableEmbedding_subRight a)
      (fun u : ℝ ↦ g u * star (gaussianWindow (u - (p.1 - a))) *
        Complex.exp (-2 * Real.pi * Complex.I * ((u + a : ℝ) : ℂ) * ((p.2 - b : ℝ) : ℂ)))
    have hpull : (∫ t : ℝ, g (t - a) * star (gaussianWindow (t - p.1)) *
        Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * ((p.2 - b : ℝ) : ℂ))) =
        Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * ((p.2 - b : ℝ) : ℂ)) *
        ∫ u : ℝ, g u * star (gaussianWindow (u - (p.1 - a))) *
          Complex.exp (-2 * Real.pi * Complex.I * (u : ℂ) * ((p.2 - b : ℝ) : ℂ)) := by
      have hlhs : (∫ t : ℝ, g (t - a) * star (gaussianWindow (t - p.1)) *
          Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * ((p.2 - b : ℝ) : ℂ))) =
          ∫ u : ℝ, g u * star (gaussianWindow (u - (p.1 - a))) *
            Complex.exp (-2 * Real.pi * Complex.I * ((u + a : ℝ) : ℂ) * ((p.2 - b : ℝ) : ℂ)) := by
        rw [← hcov]
        refine integral_congr_ae (.of_forall fun t ↦ ?_)
        dsimp only
        rw [show t - a - (p.1 - a) = t - p.1 by ring, show t - a + a = t by ring]
      rw [hlhs, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun u ↦ ?_)
      have hexp_split : Complex.exp (-2 * Real.pi * Complex.I * ((u + a : ℝ) : ℂ) *
          ((p.2 - b : ℝ) : ℂ)) =
          Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * ((p.2 - b : ℝ) : ℂ)) *
            Complex.exp (-2 * Real.pi * Complex.I * (u : ℂ) * ((p.2 - b : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      dsimp only
      rw [hexp_split]
      ring
    rw [hpull, norm_mul,
      show -2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * ((p.2 - b : ℝ) : ℂ) =
        ((-2 * Real.pi * a * (p.2 - b) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  have hshift_int : Integrable
      (fun p : ℝ × ℝ ↦ stft gaussianWindowLp (hg.memLp_two.toLp g) (p.1 - a) (p.2 - b))
      (volume : Measure (ℝ × ℝ)) := by
    have hmp_prod : MeasurePreserving (fun p : ℝ × ℝ ↦ (p.1 - a, p.2 - b))
        (volume : Measure (ℝ × ℝ)) (volume : Measure (ℝ × ℝ)) := by
      rw [Measure.volume_eq_prod]
      exact (measurePreserving_sub_right volume a).prod (measurePreserving_sub_right volume b)
    have hemb : MeasurableEmbedding (fun p : ℝ × ℝ ↦ (p.1 - a, p.2 - b)) :=
      (Homeomorph.prodCongr (Homeomorph.subRight a) (Homeomorph.subRight b)).measurableEmbedding
    exact (hmp_prod.integrable_comp_emb hemb).mpr hg.integrable_stft_gaussianWindow
  exact hshift_int.norm.mono'
    (continuous_stft gaussianWindowLp _).aestronglyMeasurable
    (.of_forall fun p ↦ (hshift_stft p).le)

/-- `S₀(ℝ)` is closed under translations `T_a`. -/
theorem MemFeichtingerAlgebra.translate {g : ℝ → ℂ} (hg : MemFeichtingerAlgebra g) (a : ℝ) :
    MemFeichtingerAlgebra (translateFun a g) := by
  have h := hg.timeFreqShift a 0
  have heq : timeFreqShiftFun a 0 g = translateFun a g := by
    ext t; simp [timeFreqShiftFun_apply]
  rwa [heq] at h

/-- `S₀(ℝ)` is closed under modulations `M_b`. -/
theorem MemFeichtingerAlgebra.modulate {g : ℝ → ℂ} (hg : MemFeichtingerAlgebra g) (b : ℝ) :
    MemFeichtingerAlgebra (modulateFun b g) := by
  have h := hg.timeFreqShift 0 b
  have heq : timeFreqShiftFun 0 b g = modulateFun b g := by
    ext t; simp [timeFreqShiftFun_apply, modulateFun_apply]
  rwa [heq] at h

/-- The normalized Gaussian window `h₀(t) = 2^{1/4} exp(-π t²)` belongs to `S₀(ℝ)`. -/
theorem memFeichtingerAlgebra_gaussianWindow : MemFeichtingerAlgebra gaussianWindow := by
  refine ⟨continuous_gaussianWindow, memLp_two_gaussianWindow, ?_⟩
  rw [← gaussianWindowLp_def]
  simpa only [Gabor.Euclidean.gaussianWindowLp_real, Gabor.Euclidean.stft_real] using
    (Gabor.Euclidean.integrable_stft_gaussianWindowLp (E := ℝ))

/-- Every function in Feichtinger's algebra `S₀(ℝ)` belongs to the Wiener shift space
`W(L∞, ℓ¹)` (Gröchenig, *Foundations of Time-Frequency Analysis*, Proposition 12.1.4). -/
theorem MemFeichtingerAlgebra.memWienerShiftSpace {f : ℝ → ℂ} (hf : MemFeichtingerAlgebra f) :
    MemWienerShiftSpace f := by
  let F : ℝ × ℝ → ℂ := fun p ↦ Gabor.Euclidean.stft gaussianWindowLp (hf.memLp_two.toLp f) p.1 p.2
  have hF_eq : F = fun p ↦ stft gaussianWindowLp (hf.memLp_two.toLp f) p.1 p.2 :=
    funext fun p ↦ Gabor.Euclidean.stft_real _ _ p.1 p.2
  have hF_int : Integrable F (volume : Measure (ℝ × ℝ)) := by
    rw [hF_eq]; exact hf.integrable_stft_gaussianWindow
  have hrec : ∀ t : ℝ, f t =
      ∫ p : ℝ × ℝ, F p * Gabor.Euclidean.timeFreqShiftFun p.1 p.2 gaussianWindow t := by
    intro t
    have hinner : ⟪gaussianWindowLp, memLp_two_gaussianWindow.toLp gaussianWindow⟫_ℂ = 1 := by
      rw [← gaussianWindowLp_def, inner_self_eq_norm_sq_to_K, norm_gaussianWindowLp]; simp
    have hbdd : ∃ C : ℝ, ∀ u : ℝ, ‖gaussianWindow u‖ ≤ C :=
      ⟨(2 : ℝ) ^ (1 / 4 : ℝ), fun u ↦ by
        rw [gaussianWindow_apply, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity), ← Complex.ofReal_neg, Complex.norm_exp_ofReal]
        exact mul_le_of_le_one_right (by positivity)
          (Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos]))⟩
    have h := Gabor.Euclidean.stftSynthesisFun_stft_eq_of_continuous
      (g := gaussianWindowLp) hf.memLp_two hf.continuous
      memLp_two_gaussianWindow continuous_gaussianWindow hbdd (by rw [hinner]; exact one_ne_zero)
      hF_int t
    rw [hinner, inv_one, one_mul, Gabor.Euclidean.stftSynthesisFun_apply] at h
    exact h.symm
  obtain ⟨_, wh, hwh0, hwh_sum, hwh_bd⟩ :=
    memWienerShiftSpace_iff.mp memWienerShiftSpace_gaussianWindow
  let maj : ℝ → ℤ → ℝ := fun u k ↦ wh (k - ⌊u⌋) + wh (k - ⌊u⌋ - 1)
  have hmaj_nn : ∀ u k, 0 ≤ maj u k := fun u k ↦ add_nonneg (hwh0 _) (hwh0 _)
  have hmaj_meas : ∀ k : ℤ, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ ‖F p‖ * maj p.1 k)
      (volume : Measure (ℝ × ℝ)) := fun k ↦ by
    refine hF_int.norm.aestronglyMeasurable.mul ?_
    have hc : Continuous (fun n : ℤ ↦ wh n) := continuous_of_discreteTopology
    have hm1 : Measurable fun p : ℝ × ℝ ↦ wh (k - ⌊p.1⌋) :=
      hc.measurable.comp ((measurable_const.sub Int.measurable_floor).comp measurable_fst)
    have hm2 : Measurable fun p : ℝ × ℝ ↦ wh (k - ⌊p.1⌋ - 1) :=
      hc.measurable.comp
        (((measurable_const.sub Int.measurable_floor).sub measurable_const).comp measurable_fst)
    exact (hm1.add hm2).aestronglyMeasurable
  have hmaj_sum : ∀ u : ℝ, Summable (maj u) ∧ (∑' k : ℤ, maj u k) = 2 * ∑' m : ℤ, wh m :=
    fun u ↦ by
      have hs1 : Summable (fun k : ℤ ↦ wh (k - ⌊u⌋)) :=
        (Equiv.subRight ⌊u⌋).summable_iff.mpr hwh_sum
      have hs2 : Summable (fun k : ℤ ↦ wh (k - ⌊u⌋ - 1)) :=
        (Equiv.subRight (⌊u⌋ + 1)).summable_iff.mpr hwh_sum |>.congr fun k ↦ by
          rw [Function.comp_apply, Equiv.subRight_apply]; congr 1; omega
      refine ⟨hs1.add hs2, ?_⟩
      have heq1 : (∑' k : ℤ, wh (k - ⌊u⌋)) = ∑' m : ℤ, wh m :=
        (Equiv.subRight ⌊u⌋).tsum_eq wh
      have heq2 : (∑' k : ℤ, wh (k - ⌊u⌋ - 1)) = ∑' m : ℤ, wh m := by
        rw [show (fun k : ℤ ↦ wh (k - ⌊u⌋ - 1)) = fun k : ℤ ↦ wh (k - (⌊u⌋ + 1)) from
          funext fun k ↦ by congr 1; omega]
        exact (Equiv.subRight (⌊u⌋ + 1)).tsum_eq wh
      rw [hs1.tsum_add hs2, heq1, heq2, two_mul]
  have hmaj_le : ∀ u : ℝ, ∀ k : ℤ, maj u k ≤ 2 * ∑' m : ℤ, wh m := fun u k ↦ by
    rw [← (hmaj_sum u).2]
    exact (hmaj_sum u).1.le_tsum k (fun j _ ↦ hmaj_nn u j)
  have hint_wk : ∀ k : ℤ, Integrable (fun p : ℝ × ℝ ↦ ‖F p‖ * maj p.1 k)
      (volume : Measure (ℝ × ℝ)) := fun k ↦
    (hF_int.norm.mul_const (2 * ∑' m : ℤ, wh m)).mono' (hmaj_meas k)
      (.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hmaj_nn p.1 k))]
        exact mul_le_mul_of_nonneg_left (hmaj_le p.1 k) (norm_nonneg _))
  let w : ℤ → ℝ := fun k ↦ ∫ p : ℝ × ℝ, ‖F p‖ * maj p.1 k
  have hw0 : ∀ k, 0 ≤ w k := fun k ↦
    integral_nonneg fun p ↦ mul_nonneg (norm_nonneg _) (hmaj_nn p.1 k)
  rw [memWienerShiftSpace_iff]
  refine ⟨hf.continuous.aestronglyMeasurable, w, hw0, ?_, fun k x hx ↦ ?_⟩
  · refine summable_of_sum_le hw0
      (c := (∫ p : ℝ × ℝ, ‖F p‖) * (2 * ∑' m : ℤ, wh m)) fun s ↦ ?_
    have hfin : ∀ u : Finset ℤ,
        Integrable (fun p : ℝ × ℝ ↦ ‖F p‖ * ∑ k ∈ u, maj p.1 k) volume := by
      classical
      intro u
      induction u using Finset.induction_on with
      | empty => simp
      | insert b u hb ihu =>
        simp_rw [Finset.sum_insert hb, mul_add]
        exact (hint_wk b).add ihu
    have hsum_int : ∀ t : Finset ℤ,
        ∑ k ∈ t, w k = ∫ p : ℝ × ℝ, ‖F p‖ * ∑ k ∈ t, maj p.1 k := by
      classical
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        rw [Finset.sum_insert ha, ih]
        simp_rw [Finset.sum_insert ha, mul_add]
        rw [integral_add (hint_wk a) (hfin t)]
    rw [hsum_int s, ← integral_mul_const]
    exact integral_mono_of_nonneg (.of_forall fun p ↦
      mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun k _ ↦ hmaj_nn p.1 k))
      (hF_int.norm.mul_const _)
      (.of_forall fun p ↦ mul_le_mul_of_nonneg_left
        (((hmaj_sum p.1).1.sum_le_tsum s (fun j _ ↦ hmaj_nn p.1 j)).trans_eq (hmaj_sum p.1).2)
        (norm_nonneg _))
  · rw [hrec (x + k)]
    refine (norm_integral_le_integral_norm _).trans
      (integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) (hint_wk k)
        (.of_forall fun p ↦ ?_))
    dsimp only
    rw [norm_mul, Gabor.Euclidean.norm_timeFreqShiftFun_apply]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    let u := p.1
    let r := Int.fract u
    have hr : r ∈ Set.Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg u, Int.fract_lt_one u⟩
    have hux : x + (k : ℝ) - u = (x - r) + ((k - ⌊u⌋ : ℤ) : ℝ) := by
      have : u = r + ⌊u⌋ := (Int.fract_add_floor u).symm
      push_cast; linarith
    rw [hux]
    by_cases hxr : 0 ≤ x - r
    · have hmem : x - r ∈ Set.Ico (0 : ℝ) 1 := ⟨hxr, by linarith [hx.2, hr.1]⟩
      exact (hwh_bd (k - ⌊u⌋) (x - r) hmem).trans (le_add_of_nonneg_right (hwh0 _))
    · have hmem : x - r + 1 ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith [hx.1, hr.2], by linarith⟩
      rw [show (x - r) + ((k - ⌊u⌋ : ℤ) : ℝ) = (x - r + 1) + ((k - ⌊u⌋ - 1 : ℤ) : ℝ) by
        push_cast; ring]
      exact (hwh_bd (k - ⌊u⌋ - 1) (x - r + 1) hmem).trans (le_add_of_nonneg_left (hwh0 _))

/-- Every function in `S₀(ℝ)` belongs to the continuous Wiener amalgam space `W₀(ℝ)`. -/
theorem MemFeichtingerAlgebra.memWienerAmalgamCont {f : ℝ → ℂ} (hf : MemFeichtingerAlgebra f) :
    MemWienerAmalgamCont f :=
  memWienerAmalgamCont_iff_memWienerShiftSpace.mpr ⟨hf.continuous, hf.memWienerShiftSpace⟩

/-- Every function in `S₀(ℝ)` is Lebesgue integrable on `ℝ`. -/
theorem MemFeichtingerAlgebra.integrable {f : ℝ → ℂ} (hf : MemFeichtingerAlgebra f) :
    Integrable f (volume : Measure ℝ) :=
  hf.memWienerShiftSpace.integrable

/-- The `ν`-quasi-periodization operator `(Σ_ν g)(t) = ∑' k : ℤ, exp(2π i k ν) * g (t - k)`. -/
def quasiPeriodize (ν : ℝ) (g : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∑' k : ℤ, quasiPeriodicChar ν k * g (t - k)

theorem quasiPeriodize_def (ν : ℝ) (g : ℝ → ℂ) (t : ℝ) :
    quasiPeriodize ν g t = ∑' k : ℤ, quasiPeriodicChar ν k * g (t - k) := by rfl

@[simp, grind =]
theorem quasiPeriodize_apply (ν : ℝ) (g : ℝ → ℂ) (t : ℝ) :
    quasiPeriodize ν g t = ∑' k : ℤ, quasiPeriodicChar ν k * g (t - k) := by rfl

/-- Exact identification `(Σ_ν g)(t) = Z g(t, ν)` with the Zak transform at frequency `ν`. -/
theorem quasiPeriodize_eq_zakTransform (ν : ℝ) (g : ℝ → ℂ) (t : ℝ) :
    quasiPeriodize ν g t = zakTransform g t ν := by
  rw [quasiPeriodize_def, zakTransform_def]
  exact tsum_congr fun k ↦ by rw [quasiPeriodicChar_def, mul_comm]

/-- For every `g : ℝ → ℂ`, `quasiPeriodize ν g` satisfies the `ν`-quasi-periodic functional
equation on `ℝ`. -/
theorem isQuasiPeriodic_quasiPeriodize (ν : ℝ) (g : ℝ → ℂ) :
    IsQuasiPeriodic ν (quasiPeriodize ν g) := by
  intro k t
  rw [quasiPeriodize_eq_zakTransform, quasiPeriodize_eq_zakTransform, zakTransform_add_int_left,
    quasiPeriodicChar_def]

/-- Summability of the series defining `quasiPeriodize ν g t` for `g ∈ W(L∞, ℓ¹)`. -/
theorem MemWienerShiftSpace.summable_quasiPeriodize {g : ℝ → ℂ} (hg : MemWienerShiftSpace g)
    (ν t : ℝ) : Summable (fun k : ℤ ↦ quasiPeriodicChar ν k * g (t - k)) := by
  simpa only [quasiPeriodicChar_def, mul_comm] using hg.summable_zakTerm t ν

/-- Continuity of `quasiPeriodize ν g` when `g` is continuous and in `W(L∞, ℓ¹)`. -/
theorem MemWienerShiftSpace.continuous_quasiPeriodize {g : ℝ → ℂ} (hcont : Continuous g)
    (hg : MemWienerShiftSpace g) (ν : ℝ) : Continuous (quasiPeriodize ν g) := by
  have heq : quasiPeriodize ν g = fun t ↦ zakTransform g t ν :=
    funext (quasiPeriodize_eq_zakTransform ν g)
  rw [heq]
  exact (hg.continuous_zakTransform hcont).comp (continuous_id.prodMk continuous_const)

/-- Uniform pointwise bound on `quasiPeriodize ν g` for `g ∈ W(L∞, ℓ¹)`. -/
theorem MemWienerShiftSpace.exists_norm_quasiPeriodize_le {g : ℝ → ℂ}
    (hg : MemWienerShiftSpace g) (ν : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ‖quasiPeriodize ν g t‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := hg.summable_shift_scaled zero_lt_one
  refine ⟨C, hC0, fun t ↦ ?_⟩
  have hsum : Summable (fun k : ℤ ↦ ‖quasiPeriodicChar ν k * g (t - k)‖) := by
    refine (Equiv.neg ℤ).summable_iff.mp ?_
    simpa only [Function.comp_def, Equiv.neg_apply, norm_mul, norm_quasiPeriodicChar, one_mul,
      Int.cast_neg, sub_neg_eq_add] using (hC t).1
  refine (norm_tsum_le_tsum_norm hsum).trans ?_
  have heq : (∑' k : ℤ, ‖quasiPeriodicChar ν k * g (t - k)‖) = ∑' m : ℤ, ‖g (t + 1 * m)‖ := by
    rw [← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun k ↦ ?_
    rw [Equiv.neg_apply, norm_mul, norm_quasiPeriodicChar, one_mul, Int.cast_neg, sub_neg_eq_add,
      one_mul]
  rw [heq]
  exact (hC t).2

/-- `quasiPeriodize ν g` belongs to `L²([0, 1), ℂ)` whenever `g ∈ W(L∞, ℓ¹)`. -/
theorem MemWienerShiftSpace.memLp_quasiPeriodize {g : ℝ → ℂ} (hg : MemWienerShiftSpace g)
    (ν : ℝ) : MemLp (quasiPeriodize ν g) 2 unitIntervalMeasure := by
  have := isFiniteMeasure_unitIntervalMeasure
  obtain ⟨C, _, hC⟩ := hg.exists_norm_quasiPeriodize_le ν
  let eℤ : ℕ ≃ ℤ := (Denumerable.eqv ℤ).symm
  have hmeas_term : ∀ j : ℕ, AEStronglyMeasurable
      (fun t : ℝ ↦ quasiPeriodicChar ν (eℤ j) * g (t - eℤ j)) unitIntervalMeasure := fun j ↦ by
    have hmp := (measurePreserving_sub_right volume (eℤ j : ℝ)).quasiMeasurePreserving
    exact ((hg.aestronglyMeasurable.comp_quasiMeasurePreserving hmp).const_mul _).restrict
  have hlim : ∀ t : ℝ, Tendsto
      (fun N : ℕ ↦ ∑ j ∈ Finset.range N, quasiPeriodicChar ν (eℤ j) * g (t - eℤ j))
      atTop (𝓝 (quasiPeriodize ν g t)) := fun t ↦
    (eℤ.hasSum_iff.mpr (hg.summable_quasiPeriodize ν t).hasSum).tendsto_sum_nat
  have hmeas : AEStronglyMeasurable (quasiPeriodize ν g) unitIntervalMeasure :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun N ↦ Finset.aestronglyMeasurable_fun_sum (Finset.range N) fun j _ ↦ hmeas_term j)
      (.of_forall hlim)
  exact MemLp.of_bound hmeas C (.of_forall hC)

/-- The `ν`-quasi-periodization `Σ_ν g` of `g ∈ W(L∞, ℓ¹)` as an element of `QuasiPeriodicL2 ν`.
-/
def quasiPeriodizeL2 (ν : ℝ) {g : ℝ → ℂ} (hg : MemWienerShiftSpace g) : QuasiPeriodicL2 ν :=
  QuasiPeriodicL2.ofFun ν (hg.memLp_quasiPeriodize ν)

theorem quasiPeriodizeL2_def (ν : ℝ) {g : ℝ → ℂ} (hg : MemWienerShiftSpace g) :
    quasiPeriodizeL2 ν hg = QuasiPeriodicL2.ofFun ν (hg.memLp_quasiPeriodize ν) := by rfl

/-- `(quasiPeriodizeL2 ν hg).evalFun` agrees with `quasiPeriodize ν g` a.e. on `ℝ`. -/
theorem evalFun_quasiPeriodizeL2_ae_eq (ν : ℝ) {g : ℝ → ℂ} (hg : MemWienerShiftSpace g) :
    (quasiPeriodizeL2 ν hg).evalFun =ᵐ[volume] quasiPeriodize ν g :=
  QuasiPeriodicL2.evalFun_ofFun_ae_eq_volume (isQuasiPeriodic_quasiPeriodize ν g)
    (hg.memLp_quasiPeriodize ν)

/-- If `g ∈ W(L∞, ℓ¹)` and `f : QuasiPeriodicL2 ν`, then `t ↦ star (f.evalFun t) * g t` is
Lebesgue integrable over the entire real line `ℝ`. -/
theorem MemWienerShiftSpace.integrable_evalFun_mul {g : ℝ → ℂ} (hg : MemWienerShiftSpace g)
    {ν : ℝ} (f : QuasiPeriodicL2 ν) :
    Integrable (fun t : ℝ ↦ star (f.evalFun t) * g t) (volume : Measure ℝ) := by
  have := isFiniteMeasure_unitIntervalMeasure
  obtain ⟨_, w, hw0, hwsum, hbound⟩ := memWienerShiftSpace_iff.mp hg
  have hf_int1 : Integrable (fun t : ℝ ↦ ‖f.evalFun t‖) (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
    have hmem : MemLp f.evalFun 2 unitIntervalMeasure :=
      (Lp.memLp f.toUnitLp).ae_eq f.evalFun_ae_eq_toUnitLp.symm
    exact hmem.norm.integrable one_le_two
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ star (f.evalFun t) * g t) volume :=
    (continuous_star.comp_aestronglyMeasurable f.aestronglyMeasurable_evalFun).mul
      hg.aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  change ∫⁻ t : ℝ, ‖star (f.evalFun t) * g t‖ₑ ∂volume < ⊤
  have hdisj : Pairwise (Function.onFun Disjoint fun k : ℤ ↦ Set.Ico (k : ℝ) ((k : ℝ) + 1)) := by
    intro j k hjk; rw [Function.onFun, Set.disjoint_left]; intro x ⟨hj1, hj2⟩ ⟨hk1, hk2⟩
    have h1 : j < k + 1 := by exact_mod_cast hj1.trans_lt hk2
    have h2 : k < j + 1 := by exact_mod_cast hk1.trans_lt hj2
    omega
  rw [← setLIntegral_univ, ← QuasiPeriodicL2.huniv_Ico_int,
    lintegral_iUnion (fun _ ↦ measurableSet_Ico) hdisj]
  have hle : ∀ k : ℤ,
      ∫⁻ t in Set.Ico (k : ℝ) ((k : ℝ) + 1), ‖star (f.evalFun t) * g t‖ₑ ∂volume ≤
        ENNReal.ofReal (w k * ∫ x in Set.Ico (0 : ℝ) 1, ‖f.evalFun x‖) := fun k ↦ by
    have hpre : (fun x : ℝ ↦ x + (k : ℝ)) ⁻¹' Set.Ico (k : ℝ) ((k : ℝ) + 1) =
        Set.Ico (0 : ℝ) 1 := by
      ext x; simp only [mem_preimage, mem_Ico]
      constructor <;> intro ⟨_, _⟩ <;> constructor <;> linarith
    have hmp := measurePreserving_add_right (volume : Measure ℝ) (k : ℝ)
    rw [← hmp.setLIntegral_comp_preimage_emb (measurableEmbedding_addRight (k : ℝ)), hpre]
    have hconst_int : w k * ∫ x in Set.Ico (0 : ℝ) 1, ‖f.evalFun x‖ =
        ∫ x in Set.Ico (0 : ℝ) 1, w k * ‖f.evalFun x‖ := (integral_const_mul _ _).symm
    rw [hconst_int, ofReal_integral_eq_lintegral_ofReal (hf_int1.const_mul (w k))
      (.of_forall fun _ ↦ mul_nonneg (hw0 k) (norm_nonneg _))]
    refine setLIntegral_mono' measurableSet_Ico fun x hx ↦ ?_
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [norm_mul, norm_star, f.isQuasiPeriodic_evalFun k x, norm_mul, norm_quasiPeriodicChar,
      one_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hbound k x hx) (norm_nonneg _)
  refine (tsum_le_tsum hle).trans_lt ?_
  have hsum_c : Summable (fun k : ℤ ↦ w k * ∫ x in Set.Ico (0 : ℝ) 1, ‖f.evalFun x‖) :=
    hwsum.mul_right _
  have hnn : ∀ k : ℤ, 0 ≤ w k * ∫ x in Set.Ico (0 : ℝ) 1, ‖f.evalFun x‖ := fun k ↦
    mul_nonneg (hw0 k) (integral_nonneg fun _ ↦ norm_nonneg _)
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum_c]
  exact ENNReal.ofReal_lt_top

/-- **Fundamental `L²_ν(0, 1) ↔ L²(ℝ)` periodization adjointness**: for `g ∈ W(L∞, ℓ¹)` and
`f ∈ QuasiPeriodicL2 ν`, `⟪f, Σ_ν g⟫_{L²_ν(0, 1)} = ∫ t : ℝ, star (f.evalFun t) * g t`. -/
theorem inner_quasiPeriodizeL2_right {ν : ℝ} {g : ℝ → ℂ} (hg : MemWienerShiftSpace g)
    (f : QuasiPeriodicL2 ν) :
    ⟪f, quasiPeriodizeL2 ν hg⟫_ℂ = ∫ t : ℝ, star (f.evalFun t) * g t := by
  have := isFiniteMeasure_unitIntervalMeasure
  rw [QuasiPeriodicL2.inner_eq_integral]
  have hae_qp : ∀ᵐ x ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      (quasiPeriodizeL2 ν hg).evalFun x = quasiPeriodize ν g x :=
    ae_restrict_of_ae (evalFun_quasiPeriodizeL2_ae_eq ν hg)
  have hlhs : (∫ x in Set.Ico (0 : ℝ) 1, star (f.evalFun x) * (quasiPeriodizeL2 ν hg).evalFun x) =
      ∫ x in Set.Ico (0 : ℝ) 1, ∑' k : ℤ,
        star (f.evalFun x) * (quasiPeriodicChar ν k * g (x - k)) := by
    refine integral_congr_ae (hae_qp.mono fun x hx ↦ ?_)
    dsimp only
    rw [hx, quasiPeriodize_def, ← tsum_mul_left]
  rw [hlhs]
  obtain ⟨_, w, _, hwsum, hbound⟩ := memWienerShiftSpace_iff.mp hg
  have hf_int1 : Integrable (fun x : ℝ ↦ ‖f.evalFun x‖) (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
    have hmem : MemLp f.evalFun 2 unitIntervalMeasure :=
      (Lp.memLp f.toUnitLp).ae_eq f.evalFun_ae_eq_toUnitLp.symm
    exact hmem.norm.integrable one_le_two
  have hterm_int : ∀ k : ℤ,
      Integrable (fun x : ℝ ↦ star (f.evalFun x) * (quasiPeriodicChar ν k * g (x - k)))
        (volume.restrict (Set.Ico (0 : ℝ) 1)) := fun k ↦ by
    refine (hf_int1.mul_const (w (-k))).mono'
      (((continuous_star.comp_aestronglyMeasurable f.aestronglyMeasurable_evalFun).mul
        ((hg.aestronglyMeasurable.comp_quasiMeasurePreserving
          (measurePreserving_sub_right volume (k : ℝ)).quasiMeasurePreserving).const_mul
          _)).restrict) ?_
    rw [ae_restrict_iff' measurableSet_Ico]
    exact .of_forall fun x hx ↦ by
      rw [norm_mul, norm_star, norm_mul, norm_quasiPeriodicChar, one_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      simpa only [Int.cast_neg, ← sub_eq_add_neg] using hbound (-k) x hx
  have hsum_norm : Summable (fun k : ℤ ↦
      ∫ x in Set.Ico (0 : ℝ) 1, ‖star (f.evalFun x) * (quasiPeriodicChar ν k * g (x - k))‖) := by
    have hmaj : Summable (fun k : ℤ ↦ (∫ x in Set.Ico (0 : ℝ) 1, ‖f.evalFun x‖) * w (-k)) :=
      ((Equiv.neg ℤ).summable_iff.mpr hwsum).mul_left _
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_) hmaj
    rw [← integral_mul_const]
    refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) (hf_int1.mul_const _) ?_
    exact (ae_restrict_iff' measurableSet_Ico).mpr (.of_forall fun x hx ↦ by
      dsimp only
      rw [norm_mul, norm_star, norm_mul, norm_quasiPeriodicChar, one_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      simpa only [Int.cast_neg, ← sub_eq_add_neg] using hbound (-k) x hx)
  rw [← integral_tsum_of_summable_integral_norm hterm_int hsum_norm]
  have hdisj : Pairwise (Function.onFun Disjoint fun m : ℤ ↦ Set.Ico (m : ℝ) ((m : ℝ) + 1)) := by
    intro j m hjm; rw [Function.onFun, Set.disjoint_left]; intro x ⟨hj1, hj2⟩ ⟨hm1, hm2⟩
    have h1 : j < m + 1 := by exact_mod_cast hj1.trans_lt hm2
    have h2 : m < j + 1 := by exact_mod_cast hm1.trans_lt hj2
    omega
  have hrhs : (∫ t : ℝ, star (f.evalFun t) * g t) =
      ∑' k : ℤ, ∫ t in Set.Ico ((-k : ℤ) : ℝ) (((-k : ℤ) : ℝ) + 1),
        star (f.evalFun t) * g t := by
    have hiu : (∫ t : ℝ, star (f.evalFun t) * g t) =
        ∑' m : ℤ, ∫ t in Set.Ico (m : ℝ) ((m : ℝ) + 1), star (f.evalFun t) * g t := by
      rw [← setIntegral_univ, ← QuasiPeriodicL2.huniv_Ico_int,
        integral_iUnion (fun _ ↦ measurableSet_Ico) hdisj
          (by rw [QuasiPeriodicL2.huniv_Ico_int]; exact (hg.integrable_evalFun_mul f).integrableOn)]
    rw [hiu, ← (Equiv.neg ℤ).tsum_eq]
    rfl
  rw [hrhs]
  refine tsum_congr fun k ↦ ?_
  have hpre : (fun x : ℝ ↦ x - (k : ℝ)) ⁻¹' Set.Ico ((-k : ℤ) : ℝ) (((-k : ℤ) : ℝ) + 1) =
      Set.Ico (0 : ℝ) 1 := by
    ext x; simp only [mem_preimage, mem_Ico, Int.cast_neg]
    constructor <;> intro ⟨_, _⟩ <;> constructor <;> linarith
  have hmp := measurePreserving_sub_right (volume : Measure ℝ) (k : ℝ)
  conv_rhs =>
    rw [← hmp.setIntegral_preimage_emb (measurableEmbedding_subRight (k : ℝ)), hpre]
  refine setIntegral_congr_fun measurableSet_Ico fun x _ ↦ ?_
  rw [f.isQuasiPeriodic_evalFun.sub_int k x, star_mul', star_quasiPeriodicChar, neg_neg]
  ring

/-- Conjugate-symmetric form of periodization adjointness:
`⟪Σ_ν g, f⟫_{L²_ν(0, 1)} = ∫ t : ℝ, star (g t) * f.evalFun t`. -/
theorem inner_quasiPeriodizeL2_left {ν : ℝ} {g : ℝ → ℂ} (hg : MemWienerShiftSpace g)
    (f : QuasiPeriodicL2 ν) :
    ⟪quasiPeriodizeL2 ν hg, f⟫_ℂ = ∫ t : ℝ, star (g t) * f.evalFun t := by
  rw [← inner_conj_symm, inner_quasiPeriodizeL2_right, ← integral_conj]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [map_mul, Complex.star_def, starRingEnd_self_apply, mul_comm]

end Gabor
