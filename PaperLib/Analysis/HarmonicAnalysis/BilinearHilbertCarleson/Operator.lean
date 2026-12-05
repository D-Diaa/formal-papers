module

public import PaperLib.Analysis.HarmonicAnalysis.CurvedBilinearHilbert.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Bilinear Hilbert--Carleson Operators, Symmetries, and Exponent Ranges

Core operator definitions, symmetry actions, exact invariance and resonance identities,
comparison with the classical bilinear Hilbert transform and Carleson-type operators, and
Hölder / local-$L^2$ exponent ranges for bilinear Hilbert--Carleson operators on $\mathbb{R}$.

## Main declarations

* **Unitary phase and signed power**: `MeasureTheory.ePhase`, `MeasureTheory.signedPow`,
  homogeneity `MeasureTheory.signedPow_mul_pos`, and measurability.
* **Symmetry operators**: `MeasureTheory.translateOp`, `MeasureTheory.dilateOp`,
  `MeasureTheory.modulateOp`, `MeasureTheory.genModulateOp`, group-action identities, and
  $L^p$ isometry lemmas.
* **Modulated bilinear singular integrals and Bilinear Hilbert--Carleson operators**:
  `MeasureTheory.modBhtIntegrand`, `MeasureTheory.modBhtTruncated`, `MeasureTheory.HasModBhtPV`,
  `MeasureTheory.modBhtOp`, `MeasureTheory.bilinearHilbertCarleson`,
  `MeasureTheory.bilinearHilbertCarlesonMonomial`, `MeasureTheory.bilinearHilbertCarlesonPoly`,
  `MeasureTheory.linearizedBHC`, `MeasureTheory.carlesonPhaseOp`, and comparison with
  `MeasureTheory.bilinearHilbertTransform`.
* **Symmetry and resonance theorems**: translation commutation, dilation commutation for
  homogeneous signed powers, general modulation invariance, quadratic resonance ($a = 2$),
  and linear resonance ($a = 1$) with linear and opposite quadratic modulations.
* **Exponent ranges and boundedness predicates**: `MeasureTheory.IsNonResonantExponent`,
  `MeasureTheory.IsBHTRangeTriple`, `MeasureTheory.IsLocalL2RangeTriple`,
  `MeasureTheory.IsStrictLocalL2RangeTriple`, `MeasureTheory.IsSubbilinearLpBounded`,
  `MeasureTheory.IsSubbilinearLpBoundedOnSchwartz`, inclusion/symmetry properties, and
  concrete non-vacuity and sharpness witnesses.
-/

public section

namespace MeasureTheory

open Filter Set
open scoped Topology ENNReal NNReal

/-! ### Unitary phase and signed power -/

section PhaseAndSignedPow

/-- The unitary Fourier phase $e(r) := e^{2 \pi i r}$ on $\mathbb{R}$. -/
noncomputable def ePhase (r : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (r : ℂ))

lemma ePhase_def (r : ℝ) :
    ePhase r = Complex.exp (2 * Real.pi * Complex.I * (r : ℂ)) := by rfl

@[simp] lemma ePhase_zero : ePhase 0 = 1 := by simp [ePhase_def]

lemma ePhase_add (r s : ℝ) : ePhase (r + s) = ePhase r * ePhase s := by
  rw [ePhase_def, ePhase_def, ePhase_def, ← Complex.exp_add]; congr 1; push_cast; ring

lemma ePhase_neg (r : ℝ) : ePhase (-r) = (ePhase r)⁻¹ := by
  rw [ePhase_def, ePhase_def, ← Complex.exp_neg]; congr 1; push_cast; ring

@[simp] lemma ePhase_mul_ePhase_neg (r : ℝ) : ePhase r * ePhase (-r) = 1 := by
  rw [← ePhase_add, add_neg_cancel, ePhase_zero]

@[simp] lemma norm_ePhase (r : ℝ) : ‖ePhase r‖ = 1 := by
  rw [ePhase_def]
  have h : (2 : ℂ) * Real.pi * Complex.I * (r : ℂ) = ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

@[simp] lemma enorm_ePhase (r : ℝ) : ‖ePhase r‖ₑ = 1 := by
  rw [← ofReal_norm, norm_ePhase, ENNReal.ofReal_one]

lemma continuous_ePhase : Continuous ePhase := by
  change Continuous fun r : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (r : ℂ))
  fun_prop

lemma measurable_ePhase : Measurable ePhase := continuous_ePhase.measurable

/-- The even (`sgn = false`, $|t|^a$) or odd (`sgn = true`, $\mathrm{sgn}(t) |t|^a$)
signed power of exponent $a \in \mathbb{R}$. -/
noncomputable def signedPow (sgn : Bool) (a : ℝ) (t : ℝ) : ℝ :=
  if sgn then Real.sign t * |t| ^ a else |t| ^ a

lemma signedPow_def (sgn : Bool) (a t : ℝ) :
    signedPow sgn a t = if sgn then Real.sign t * |t| ^ a else |t| ^ a := by rfl

@[simp] lemma signedPow_false (a t : ℝ) : signedPow false a t = |t| ^ a := by rfl

@[simp] lemma signedPow_true (a t : ℝ) : signedPow true a t = Real.sign t * |t| ^ a := by rfl

lemma signedPow_zero (sgn : Bool) {a : ℝ} (ha : a ≠ 0) : signedPow sgn a 0 = 0 := by
  cases sgn <;> simp [Real.zero_rpow ha]

/-- Positive homogeneity of `signedPow`: for $\alpha > 0$,
$\mathrm{signedPow}(\sigma, a, \alpha t) = \alpha^a \, \mathrm{signedPow}(\sigma, a, t)$. -/
theorem signedPow_mul_pos (sgn : Bool) (a : ℝ) {α : ℝ} (hα : 0 < α) (t : ℝ) :
    signedPow sgn a (α * t) = α ^ a * signedPow sgn a t := by
  have habs : |α * t| ^ a = α ^ a * |t| ^ a := by
    rw [abs_mul, abs_of_pos hα, Real.mul_rpow hα.le (abs_nonneg t)]
  have hsign : Real.sign (α * t) = Real.sign t := by
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hα ht), Real.sign_of_neg ht]
    · simp
    · rw [Real.sign_of_pos (mul_pos hα ht), Real.sign_of_pos ht]
  cases sgn
  · rw [signedPow_false, signedPow_false, habs]
  · rw [signedPow_true, signedPow_true, hsign, habs]; ring

lemma signedPow_false_two (t : ℝ) : signedPow false 2 t = t ^ 2 := by
  rw [signedPow_false, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]

lemma signedPow_true_one (t : ℝ) : signedPow true 1 t = t := by
  rw [signedPow_true, Real.rpow_one]
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [Real.sign_of_neg ht, abs_of_neg ht]; ring
  · simp
  · rw [Real.sign_of_pos ht, abs_of_pos ht, one_mul]

lemma abs_signedPow_of_ne_zero (sgn : Bool) (a : ℝ) {t : ℝ} (ht : t ≠ 0) :
    |signedPow sgn a t| = |t| ^ a := by
  cases sgn
  · rw [signedPow_false, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) a)]
  · rw [signedPow_true, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) a)]
    rcases lt_or_gt_of_ne ht with h | h
    · rw [Real.sign_of_neg h]; simp
    · rw [Real.sign_of_pos h]; simp

private lemma measurable_realSign : Measurable Real.sign := by
  have hEq : Real.sign = fun t : ℝ ↦
      if t < 0 then (-1 : ℝ) else if 0 < t then 1 else 0 := by
    ext t
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · simp [Real.sign_of_neg ht, ht]
    · simp
    · simp [Real.sign_of_pos ht, ht, not_lt.mpr ht.le]
  rw [hEq]
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const measurable_id)
      measurable_const measurable_const)

lemma measurable_signedPow (sgn : Bool) (a : ℝ) : Measurable (signedPow sgn a) := by
  cases sgn
  · change Measurable fun t : ℝ ↦ |t| ^ a
    exact continuous_abs.measurable.pow_const a
  · change Measurable fun t : ℝ ↦ Real.sign t * |t| ^ a
    exact measurable_realSign.mul (continuous_abs.measurable.pow_const a)

end PhaseAndSignedPow

/-! ### Symmetry operators -/

section SymmetryOperators

/-- Translation operator $(T_b f)(x) := f(x - b)$. -/
def translateOp (b : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ := f (x - b)

lemma translateOp_def (b : ℝ) (f : ℝ → ℂ) : translateOp b f = fun x ↦ f (x - b) := by rfl

@[simp] lemma translateOp_apply (b : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    translateOp b f x = f (x - b) := by rfl

/-- Dilation operator $(D_\alpha f)(x) := f(\alpha x)$. -/
def dilateOp (α : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ := f (α * x)

lemma dilateOp_def (α : ℝ) (f : ℝ → ℂ) : dilateOp α f = fun x ↦ f (α * x) := by rfl

@[simp] lemma dilateOp_apply (α : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    dilateOp α f x = f (α * x) := by rfl

/-- Linear modulation operator $(M_c f)(x) := e(c x) f(x)$. -/
noncomputable def modulateOp (c : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ := ePhase (c * x) * f x

lemma modulateOp_def (c : ℝ) (f : ℝ → ℂ) :
    modulateOp c f = fun x ↦ ePhase (c * x) * f x := by rfl

@[simp] lemma modulateOp_apply (c : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    modulateOp c f x = ePhase (c * x) * f x := by rfl

/-- Generalized polynomial modulation operator $(M_c^{(j)} f)(x) := e(c x^j) f(x)$. -/
noncomputable def genModulateOp (j : ℕ) (c : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ePhase (c * x ^ j) * f x

lemma genModulateOp_def (j : ℕ) (c : ℝ) (f : ℝ → ℂ) :
    genModulateOp j c f = fun x ↦ ePhase (c * x ^ j) * f x := by rfl

@[simp] lemma genModulateOp_apply (j : ℕ) (c : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    genModulateOp j c f x = ePhase (c * x ^ j) * f x := by rfl

@[simp] lemma translateOp_zero (f : ℝ → ℂ) : translateOp 0 f = f := by ext x; simp

lemma translateOp_add (a b : ℝ) (f : ℝ → ℂ) :
    translateOp (a + b) f = translateOp a (translateOp b f) := by ext x; simp [sub_sub]

@[simp] lemma dilateOp_one (f : ℝ → ℂ) : dilateOp 1 f = f := by ext x; simp

lemma dilateOp_mul (α β : ℝ) (f : ℝ → ℂ) :
    dilateOp (α * β) f = dilateOp α (dilateOp β f) := by ext x; simp [mul_left_comm, mul_assoc]

@[simp] lemma modulateOp_zero (f : ℝ → ℂ) : modulateOp 0 f = f := by ext x; simp

lemma modulateOp_add (c₁ c₂ : ℝ) (f : ℝ → ℂ) :
    modulateOp (c₁ + c₂) f = modulateOp c₁ (modulateOp c₂ f) := by
  ext x; simp only [modulateOp_apply, add_mul, ePhase_add, mul_assoc]

lemma genModulateOp_one (c : ℝ) (f : ℝ → ℂ) : genModulateOp 1 c f = modulateOp c f := by
  ext x; simp

@[simp] lemma genModulateOp_zero_param (j : ℕ) (f : ℝ → ℂ) :
    genModulateOp j 0 f = f := by ext x; simp

lemma genModulateOp_add (j : ℕ) (c₁ c₂ : ℝ) (f : ℝ → ℂ) :
    genModulateOp j (c₁ + c₂) f = genModulateOp j c₁ (genModulateOp j c₂ f) := by
  ext x; simp only [genModulateOp_apply, add_mul, ePhase_add, mul_assoc]

lemma norm_modulateOp (c : ℝ) (f : ℝ → ℂ) (x : ℝ) : ‖modulateOp c f x‖ = ‖f x‖ := by simp

lemma enorm_modulateOp (c : ℝ) (f : ℝ → ℂ) (x : ℝ) : ‖modulateOp c f x‖ₑ = ‖f x‖ₑ := by simp

lemma norm_genModulateOp (j : ℕ) (c : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    ‖genModulateOp j c f x‖ = ‖f x‖ := by simp

lemma enorm_genModulateOp (j : ℕ) (c : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    ‖genModulateOp j c f x‖ₑ = ‖f x‖ₑ := by simp

/-- Translation preserves the $L^p(\mathbb{R})$ seminorm for all $p \in [0, \infty]$. -/
theorem eLpNorm_translateOp (b : ℝ) (f : ℝ → ℂ) (p : ℝ≥0∞) :
    eLpNorm (translateOp b f) p volume = eLpNorm f p volume := by
  by_cases hf : AEStronglyMeasurable f volume
  · rw [translateOp_def]
    exact eLpNorm_comp_measurePreserving hf (measurePreserving_sub_right volume b)
  · have hbf : ¬ AEStronglyMeasurable (translateOp b f) volume := fun h ↦ by
      have h' := h.comp_measurePreserving (measurePreserving_add_right volume b)
      exact hf (by simpa [translateOp_def, Function.comp_def] using h')
    rw [eLpNorm_of_not_aestronglyMeasurable hbf, eLpNorm_of_not_aestronglyMeasurable hf]

/-- Polynomial modulation preserves the $L^p(\mathbb{R})$ seminorm for all $p \in [0, \infty]$. -/
theorem eLpNorm_genModulateOp (j : ℕ) (c : ℝ) (f : ℝ → ℂ) (p : ℝ≥0∞) :
    eLpNorm (genModulateOp j c f) p volume = eLpNorm f p volume := by
  have hcont : ∀ d : ℝ, Continuous (fun x : ℝ ↦ ePhase (d * x ^ j)) := fun d ↦
    continuous_ePhase.comp (continuous_const.mul (continuous_pow j))
  by_cases hf : AEStronglyMeasurable f volume
  · have hgf : AEStronglyMeasurable (genModulateOp j c f) volume := by
      rw [genModulateOp_def]; exact (hcont c).aestronglyMeasurable.mul hf
    exact eLpNorm_congr_norm_ae hgf hf (Filter.Eventually.of_forall (norm_genModulateOp j c f))
  · have hgf : ¬ AEStronglyMeasurable (genModulateOp j c f) volume := fun h ↦ by
      have h' : AEStronglyMeasurable (genModulateOp j (-c) (genModulateOp j c f)) volume := by
        rw [genModulateOp_def]; exact (hcont (-c)).aestronglyMeasurable.mul h
      rw [← genModulateOp_add, neg_add_cancel, genModulateOp_zero_param] at h'
      exact hf h'
    rw [eLpNorm_of_not_aestronglyMeasurable hgf, eLpNorm_of_not_aestronglyMeasurable hf]

/-- Linear modulation preserves the $L^p(\mathbb{R})$ seminorm for all $p \in [0, \infty]$. -/
theorem eLpNorm_modulateOp (c : ℝ) (f : ℝ → ℂ) (p : ℝ≥0∞) :
    eLpNorm (modulateOp c f) p volume = eLpNorm f p volume := by
  rw [← genModulateOp_one]; exact eLpNorm_genModulateOp 1 c f p

end SymmetryOperators

/-! ### Modulated bilinear singular integrals and Bilinear Hilbert--Carleson operators -/

section ModulatedBHTAndBHC

/-- The modulated bilinear singular integral integrand
$t \mapsto f(x - t) g(x + t) e(\varphi(t)) / t$. -/
noncomputable def modBhtIntegrand (φ : ℝ → ℝ) (f g : ℝ → ℂ) (x t : ℝ) : ℂ :=
  f (x - t) * g (x + t) * ePhase (φ t) / (t : ℂ)

lemma modBhtIntegrand_def (φ : ℝ → ℝ) (f g : ℝ → ℂ) (x t : ℝ) :
    modBhtIntegrand φ f g x t = f (x - t) * g (x + t) * ePhase (φ t) / (t : ℂ) := by rfl

@[simp] lemma modBhtIntegrand_zero_left (φ : ℝ → ℝ) (g : ℝ → ℂ) (x t : ℝ) :
    modBhtIntegrand φ 0 g x t = 0 := by simp [modBhtIntegrand_def]

@[simp] lemma modBhtIntegrand_zero_right (φ : ℝ → ℝ) (f : ℝ → ℂ) (x t : ℝ) :
    modBhtIntegrand φ f 0 x t = 0 := by simp [modBhtIntegrand_def]

/-- The $\varepsilon$-truncated modulated bilinear Hilbert transform
$\int_{|t| > \varepsilon} f(x - t) g(x + t) e(\varphi(t)) \frac{dt}{t}$. -/
noncomputable def modBhtTruncated (φ : ℝ → ℝ) (f g : ℝ → ℂ) (ε x : ℝ) : ℂ :=
  ∫ t in {t : ℝ | ε < |t|}, modBhtIntegrand φ f g x t

lemma modBhtTruncated_def (φ : ℝ → ℝ) (f g : ℝ → ℂ) (ε x : ℝ) :
    modBhtTruncated φ f g ε x = ∫ t in {t : ℝ | ε < |t|}, modBhtIntegrand φ f g x t := by rfl

@[simp] lemma modBhtTruncated_zero_left (φ : ℝ → ℝ) (g : ℝ → ℂ) (ε x : ℝ) :
    modBhtTruncated φ 0 g ε x = 0 := by simp [modBhtTruncated_def]

@[simp] lemma modBhtTruncated_zero_right (φ : ℝ → ℝ) (f : ℝ → ℂ) (ε x : ℝ) :
    modBhtTruncated φ f 0 ε x = 0 := by simp [modBhtTruncated_def]

/-- Predicate asserting that the truncated modulated bilinear singular integral converges to $L$
as $\varepsilon \to 0^+$. -/
def HasModBhtPV (φ : ℝ → ℝ) (f g : ℝ → ℂ) (x : ℝ) (L : ℂ) : Prop :=
  Filter.Tendsto (fun ε ↦ modBhtTruncated φ f g ε x) (𝓝[>] (0 : ℝ)) (𝓝 L)

@[simp] lemma hasModBhtPV_iff {φ : ℝ → ℝ} {f g : ℝ → ℂ} {x : ℝ} {L : ℂ} :
    HasModBhtPV φ f g x L ↔
      Filter.Tendsto (fun ε ↦ modBhtTruncated φ f g ε x) (𝓝[>] (0 : ℝ)) (𝓝 L) := Iff.rfl

lemma hasModBhtPV_zero_left (φ : ℝ → ℝ) (g : ℝ → ℂ) (x : ℝ) :
    HasModBhtPV φ 0 g x 0 := by simp [hasModBhtPV_iff]

lemma hasModBhtPV_zero_right (φ : ℝ → ℝ) (f : ℝ → ℂ) (x : ℝ) :
    HasModBhtPV φ f 0 x 0 := by simp [hasModBhtPV_iff]

/-- The principal-value modulated bilinear Hilbert transform
$\mathrm{p.v.} \int_{\mathbb{R}} f(x - t) g(x + t) e(\varphi(t)) \frac{dt}{t}$. -/
noncomputable def modBhtOp (φ : ℝ → ℝ) (f g : ℝ → ℂ) (x : ℝ) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ)) (fun ε ↦ modBhtTruncated φ f g ε x)

lemma modBhtOp_def (φ : ℝ → ℝ) (f g : ℝ → ℂ) (x : ℝ) :
    modBhtOp φ f g x = limUnder (𝓝[>] (0 : ℝ)) (fun ε ↦ modBhtTruncated φ f g ε x) := by rfl

lemma HasModBhtPV.modBhtOp_eq {φ : ℝ → ℝ} {f g : ℝ → ℂ} {x : ℝ} {L : ℂ}
    (h : HasModBhtPV φ f g x L) : modBhtOp φ f g x = L := h.limUnder_eq

@[simp] lemma modBhtOp_zero_left (φ : ℝ → ℝ) (g : ℝ → ℂ) : modBhtOp φ 0 g = 0 := by
  ext x; exact (hasModBhtPV_zero_left φ g x).modBhtOp_eq

@[simp] lemma modBhtOp_zero_right (φ : ℝ → ℝ) (f : ℝ → ℂ) : modBhtOp φ f 0 = 0 := by
  ext x; exact (hasModBhtPV_zero_right φ f x).modBhtOp_eq

/-- The bilinear Hilbert--Carleson operator with general phase $\psi : \mathbb{R} \to \mathbb{R}$:
$$\mathcal{B}\mathcal{C}^\psi(f, g)(x) :=
  \sup_{\lambda \in \mathbb{R}} \left| \mathrm{p.v.} \int_{\mathbb{R}}
    f(x - t) g(x + t) e(\lambda \psi(t)) \frac{dt}{t} \right|.$$ -/
noncomputable def bilinearHilbertCarleson (ψ : ℝ → ℝ) (f g : ℝ → ℂ) (x : ℝ) : ℝ≥0∞ :=
  ⨆ lam : ℝ, ‖modBhtOp (fun t ↦ lam * ψ t) f g x‖ₑ

lemma bilinearHilbertCarleson_def (ψ : ℝ → ℝ) (f g : ℝ → ℂ) (x : ℝ) :
    bilinearHilbertCarleson ψ f g x =
      ⨆ lam : ℝ, ‖modBhtOp (fun t ↦ lam * ψ t) f g x‖ₑ := by rfl

@[simp] lemma bilinearHilbertCarleson_zero_left (ψ : ℝ → ℝ) (g : ℝ → ℂ) (x : ℝ) :
    bilinearHilbertCarleson ψ 0 g x = 0 := by simp [bilinearHilbertCarleson_def]

@[simp] lemma bilinearHilbertCarleson_zero_right (ψ : ℝ → ℝ) (f : ℝ → ℂ) (x : ℝ) :
    bilinearHilbertCarleson ψ f 0 x = 0 := by simp [bilinearHilbertCarleson_def]

/-- The monomial bilinear Hilbert--Carleson operator $\mathcal{B}\mathcal{C}^{\sigma, a}(f, g)$
with signed-power phase `signedPow sgn a`. -/
noncomputable def bilinearHilbertCarlesonMonomial (sgn : Bool) (a : ℝ) (f g : ℝ → ℂ)
    (x : ℝ) : ℝ≥0∞ := bilinearHilbertCarleson (signedPow sgn a) f g x

lemma bilinearHilbertCarlesonMonomial_def (sgn : Bool) (a : ℝ) (f g : ℝ → ℂ) (x : ℝ) :
    bilinearHilbertCarlesonMonomial sgn a f g x =
      bilinearHilbertCarleson (signedPow sgn a) f g x := by rfl

@[simp] lemma bilinearHilbertCarlesonMonomial_zero_left (sgn : Bool) (a : ℝ) (g : ℝ → ℂ)
    (x : ℝ) : bilinearHilbertCarlesonMonomial sgn a 0 g x = 0 := by
  simp [bilinearHilbertCarlesonMonomial_def]

@[simp] lemma bilinearHilbertCarlesonMonomial_zero_right (sgn : Bool) (a : ℝ) (f : ℝ → ℂ)
    (x : ℝ) : bilinearHilbertCarlesonMonomial sgn a f 0 x = 0 := by
  simp [bilinearHilbertCarlesonMonomial_def]

/-- The polynomial bilinear Hilbert--Carleson operator taking the supremum over all real
polynomials of degree at most $d$. -/
noncomputable def bilinearHilbertCarlesonPoly (d : ℕ) (f g : ℝ → ℂ) (x : ℝ) : ℝ≥0∞ :=
  ⨆ P : {P : Polynomial ℝ // P.natDegree ≤ d}, ‖modBhtOp (fun t ↦ P.1.eval t) f g x‖ₑ

lemma bilinearHilbertCarlesonPoly_def (d : ℕ) (f g : ℝ → ℂ) (x : ℝ) :
    bilinearHilbertCarlesonPoly d f g x =
      ⨆ P : {P : Polynomial ℝ // P.natDegree ≤ d},
        ‖modBhtOp (fun t ↦ P.1.eval t) f g x‖ₑ := by rfl

@[simp] lemma bilinearHilbertCarlesonPoly_zero_left (d : ℕ) (g : ℝ → ℂ) (x : ℝ) :
    bilinearHilbertCarlesonPoly d 0 g x = 0 := by simp [bilinearHilbertCarlesonPoly_def]

@[simp] lemma bilinearHilbertCarlesonPoly_zero_right (d : ℕ) (f : ℝ → ℂ) (x : ℝ) :
    bilinearHilbertCarlesonPoly d f 0 x = 0 := by simp [bilinearHilbertCarlesonPoly_def]

/-- Linearized bilinear Hilbert--Carleson operator for a frequency choice
$\Lambda : \mathbb{R} \to \mathbb{R}$. -/
noncomputable def linearizedBHC (ψ : ℝ → ℝ) (Λ : ℝ → ℝ) (f g : ℝ → ℂ) (x : ℝ) : ℂ :=
  modBhtOp (fun t ↦ Λ x * ψ t) f g x

lemma linearizedBHC_def (ψ : ℝ → ℝ) (Λ : ℝ → ℝ) (f g : ℝ → ℂ) (x : ℝ) :
    linearizedBHC ψ Λ f g x = modBhtOp (fun t ↦ Λ x * ψ t) f g x := by rfl

@[simp] lemma linearizedBHC_zero_left (ψ : ℝ → ℝ) (Λ : ℝ → ℝ) (g : ℝ → ℂ) (x : ℝ) :
    linearizedBHC ψ Λ 0 g x = 0 := by simp [linearizedBHC_def]

@[simp] lemma linearizedBHC_zero_right (ψ : ℝ → ℝ) (Λ : ℝ → ℝ) (f : ℝ → ℂ) (x : ℝ) :
    linearizedBHC ψ Λ f 0 x = 0 := by simp [linearizedBHC_def]

/-- Carleson-type maximal oscillatory singular integral operator with phase $\psi$:
$$\mathcal{C}^\psi f(x) := \sup_{\lambda \in \mathbb{R}}
  \left| \mathrm{p.v.} \int_{\mathbb{R}} f(x - t) e(\lambda \psi(t)) \frac{dt}{t} \right|.$$ -/
noncomputable def carlesonPhaseOp (ψ : ℝ → ℝ) (f : ℝ → ℂ) (x : ℝ) : ℝ≥0∞ :=
  ⨆ lam : ℝ, ‖limUnder (𝓝[>] (0 : ℝ))
    (fun ε ↦ ∫ t in {t : ℝ | ε < |t|}, f (x - t) * ePhase (lam * ψ t) / (t : ℂ))‖ₑ

lemma carlesonPhaseOp_def (ψ : ℝ → ℝ) (f : ℝ → ℂ) (x : ℝ) :
    carlesonPhaseOp ψ f x =
      ⨆ lam : ℝ, ‖limUnder (𝓝[>] (0 : ℝ))
        (fun ε ↦ ∫ t in {t : ℝ | ε < |t|}, f (x - t) * ePhase (lam * ψ t) / (t : ℂ))‖ₑ := by
  rfl

@[simp] lemma carlesonPhaseOp_zero (ψ : ℝ → ℝ) (x : ℝ) : carlesonPhaseOp ψ 0 x = 0 := by
  simp [carlesonPhaseOp_def, tendsto_const_nhds.limUnder_eq]

/-- With identically zero phase, `modBhtOp` reduces to the classical bilinear Hilbert transform
`bilinearHilbertTransform id`. -/
theorem modBhtOp_zero_phase_eq_bilinearHilbertTransform (f g : ℝ → ℂ) (x : ℝ) :
    modBhtOp (fun _ ↦ 0) f g x = bilinearHilbertTransform id f g x := by
  rw [modBhtOp_def, bilinearHilbertTransform_def]
  congr 1 with ε
  rw [modBhtTruncated_def, bhtTruncated_def]
  congr 1 with t
  simp [modBhtIntegrand_def, bhtIntegrand_def]

/-- Pointwise domination of the classical bilinear Hilbert transform by the bilinear
Hilbert--Carleson operator (evaluating the supremum at $\lambda = 0$). -/
theorem enorm_bilinearHilbertTransform_le_bilinearHilbertCarleson
    (ψ : ℝ → ℝ) (f g : ℝ → ℂ) (x : ℝ) :
    ‖bilinearHilbertTransform id f g x‖ₑ ≤ bilinearHilbertCarleson ψ f g x := by
  rw [bilinearHilbertCarleson_def, ← modBhtOp_zero_phase_eq_bilinearHilbertTransform]
  have h0 : (fun t : ℝ ↦ (0 : ℝ) * ψ t) = fun _ ↦ 0 := by ext t; simp
  simpa only [h0] using
    le_iSup (fun lam : ℝ ↦ ‖modBhtOp (fun t ↦ lam * ψ t) f g x‖ₑ) (0 : ℝ)

/-- Pointwise domination of every linearization `linearizedBHC` by `bilinearHilbertCarleson`. -/
theorem enorm_linearizedBHC_le_bilinearHilbertCarleson
    (ψ : ℝ → ℝ) (Λ : ℝ → ℝ) (f g : ℝ → ℂ) (x : ℝ) :
    ‖linearizedBHC ψ Λ f g x‖ₑ ≤ bilinearHilbertCarleson ψ f g x := by
  rw [linearizedBHC_def, bilinearHilbertCarleson_def]
  exact le_iSup (fun lam : ℝ ↦ ‖modBhtOp (fun t ↦ lam * ψ t) f g x‖ₑ) (Λ x)

/-- Setting the second input to the constant function $1$ reduces `bilinearHilbertCarleson`
to the linear Carleson-type operator `carlesonPhaseOp`. -/
theorem bilinearHilbertCarleson_const_one_right (ψ : ℝ → ℝ) (f : ℝ → ℂ) (x : ℝ) :
    bilinearHilbertCarleson ψ f (fun _ ↦ 1) x = carlesonPhaseOp ψ f x := by
  rw [bilinearHilbertCarleson_def, carlesonPhaseOp_def]
  refine iSup_congr fun lam ↦ ?_
  rw [modBhtOp_def]; congr 2 with ε; rw [modBhtTruncated_def]
  congr 1 with t; simp [modBhtIntegrand_def]

end ModulatedBHTAndBHC

/-! ### Symmetry and resonance theorems -/

section SymmetriesAndResonances

private lemma map_mul_nhdsWithin_Ioi_zero {α : ℝ} (hα : 0 < α) :
    Filter.map (fun ε : ℝ ↦ α * ε) (𝓝[>] (0 : ℝ)) = 𝓝[>] (0 : ℝ) := by
  have hle : ∀ {β : ℝ}, 0 < β →
      Filter.map (fun ε : ℝ ↦ β * ε) (𝓝[>] (0 : ℝ)) ≤ 𝓝[>] (0 : ℝ) := fun {β} hβ ↦ by
    have hcont : Filter.Tendsto (fun ε : ℝ ↦ β * ε) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      have hc : Continuous (fun ε : ℝ ↦ β * ε) := continuous_const.mul continuous_id
      simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hcont ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact mul_pos hβ hε
  refine le_antisymm (hle hα) ?_
  calc 𝓝[>] (0 : ℝ)
      = Filter.map (fun ε : ℝ ↦ α * (α⁻¹ * ε)) (𝓝[>] (0 : ℝ)) := by
          simp [mul_inv_cancel_left₀ hα.ne']
    _ = Filter.map (fun ε : ℝ ↦ α * ε)
          (Filter.map (fun ε : ℝ ↦ α⁻¹ * ε) (𝓝[>] (0 : ℝ))) := by rw [Filter.map_map]; rfl
    _ ≤ Filter.map (fun ε : ℝ ↦ α * ε) (𝓝[>] (0 : ℝ)) := Filter.map_mono (hle (inv_pos.mpr hα))

private lemma limUnder_const_mul_eq {u : ℂ} {F : ℝ → ℂ} {L : ℂ}
    (h : Filter.Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    limUnder (𝓝[>] (0 : ℝ)) (fun ε ↦ u * F ε) = u * limUnder (𝓝[>] (0 : ℝ)) F := by
  rw [h.limUnder_eq]; exact (h.const_mul u).limUnder_eq

private lemma enorm_limUnder_const_mul_of_norm_eq_one {u : ℂ} (hu : ‖u‖ = 1) (F : ℝ → ℂ) :
    ‖limUnder (𝓝[>] (0 : ℝ)) (fun ε ↦ u * F ε)‖ₑ = ‖limUnder (𝓝[>] (0 : ℝ)) F‖ₑ := by
  have hu_ne : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu; exact zero_ne_one hu
  have hu_enorm : ‖u‖ₑ = 1 := by rw [← ofReal_norm, hu, ENNReal.ofReal_one]
  by_cases h : ∃ L : ℂ, Filter.Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 L)
  · rcases h with ⟨L, hL⟩
    rw [limUnder_const_mul_eq hL, eNorm_mul, hu_enorm, one_mul]
  · have h' : ¬ ∃ L' : ℂ, Filter.Tendsto (fun ε ↦ u * F ε) (𝓝[>] (0 : ℝ)) (𝓝 L') := by
      rintro ⟨L', hL'⟩
      exact h ⟨u⁻¹ * L', by simpa [inv_mul_cancel_left₀ hu_ne] using hL'.const_mul u⁻¹⟩
    have hEq : limUnder (𝓝[>] (0 : ℝ)) (fun ε ↦ u * F ε) = limUnder (𝓝[>] (0 : ℝ)) F := by
      change Classical.epsilon (fun z : ℂ ↦ Filter.Tendsto (fun ε ↦ u * F ε) (𝓝[>] (0 : ℝ)) (𝓝 z)) =
        Classical.epsilon (fun z : ℂ ↦ Filter.Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 z))
      congr 1; ext z
      exact iff_of_false (fun hz ↦ h' ⟨z, hz⟩) (fun hz ↦ h ⟨z, hz⟩)
    rw [hEq]

/-- Translation commutes with the truncated modulated bilinear Hilbert transform. -/
theorem modBhtTruncated_translateOp (φ : ℝ → ℝ) (b : ℝ) (f g : ℝ → ℂ) (ε x : ℝ) :
    modBhtTruncated φ (translateOp b f) (translateOp b g) ε x =
      translateOp b (modBhtTruncated φ f g ε) x := by
  rw [modBhtTruncated_def, translateOp_apply, modBhtTruncated_def]
  congr 1 with t
  simp only [modBhtIntegrand_def, translateOp_apply]
  rw [show x - t - b = x - b - t by ring, show x + t - b = x - b + t by ring]

/-- Translation commutes with the principal-value modulated bilinear Hilbert transform. -/
theorem modBhtOp_translateOp (φ : ℝ → ℝ) (b : ℝ) (f g : ℝ → ℂ) (x : ℝ) :
    modBhtOp φ (translateOp b f) (translateOp b g) x =
      translateOp b (modBhtOp φ f g) x := by
  rw [modBhtOp_def, translateOp_apply, modBhtOp_def]
  congr 1 with ε; exact modBhtTruncated_translateOp φ b f g ε x

/-- Translation commutes with the bilinear Hilbert--Carleson operator. -/
theorem bilinearHilbertCarleson_translateOp (ψ : ℝ → ℝ) (b : ℝ) (f g : ℝ → ℂ) (x : ℝ) :
    bilinearHilbertCarleson ψ (translateOp b f) (translateOp b g) x =
      bilinearHilbertCarleson ψ f g (x - b) := by
  rw [bilinearHilbertCarleson_def, bilinearHilbertCarleson_def]
  refine iSup_congr fun lam ↦ ?_
  rw [modBhtOp_translateOp, translateOp_apply]

/-- Dilation scaling identity for the truncated modulated bilinear Hilbert transform with
homogeneous phase $\lambda \, \mathrm{signedPow}(\sigma, a, t)$. -/
theorem modBhtTruncated_dilateOp_signedPow (sgn : Bool) (a : ℝ) {α : ℝ} (hα : 0 < α)
    (lam : ℝ) (f g : ℝ → ℂ) (ε x : ℝ) :
    modBhtTruncated (fun t ↦ lam * signedPow sgn a t) (dilateOp α f) (dilateOp α g) ε x =
      modBhtTruncated (fun t ↦ (lam / α ^ a) * signedPow sgn a t) f g (α * ε) (α * x) := by
  have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have hpow_ne : α ^ a ≠ 0 := (Real.rpow_pos_of_pos hα a).ne'
  rw [modBhtTruncated_def, modBhtTruncated_def,
    ← integral_indicator (measurableSet_lt measurable_const continuous_abs.measurable),
    ← integral_indicator (measurableSet_lt measurable_const continuous_abs.measurable)]
  let G : ℝ → ℂ := Set.indicator {u : ℝ | α * ε < |u|}
    (modBhtIntegrand (fun u ↦ (lam / α ^ a) * signedPow sgn a u) f g (α * x))
  have hcomp : ∫ t : ℝ, G (α * t) = (α : ℂ)⁻¹ * ∫ u : ℝ, G u := by
    rw [Measure.integral_comp_mul_left G α]; simp [abs_of_pos hα, Complex.real_smul]
  have hpt : ∀ t : ℝ, G (α * t) = (α : ℂ)⁻¹ *
      Set.indicator {t : ℝ | ε < |t|}
        (modBhtIntegrand (fun t ↦ lam * signedPow sgn a t) (dilateOp α f) (dilateOp α g) x) t := by
    intro t
    have hmem : α * ε < |α * t| ↔ ε < |t| := by
      rw [abs_mul, abs_of_pos hα, mul_lt_mul_iff_right₀ hα]
    by_cases ht : ε < |t|
    · have ht' : α * ε < |α * t| := hmem.mpr ht
      simp only [G, Set.indicator, Set.mem_ofPred_eq, ht', ht, ↓reduceIte,
        modBhtIntegrand_def, dilateOp_apply, signedPow_mul_pos sgn a hα t]
      rw [show (lam / α ^ a) * (α ^ a * signedPow sgn a t) = lam * signedPow sgn a t by
        field_simp [hpow_ne]]
      push_cast
      rw [show α * x - α * t = α * (x - t) by ring, show α * x + α * t = α * (x + t) by ring]
      field_simp [hα_ne]
    · have ht' : ¬ α * ε < |α * t| := fun h ↦ ht (hmem.mp h)
      simp only [G, Set.indicator, Set.mem_ofPred_eq, ht', ht, ↓reduceIte, mul_zero]
  have hEq : (α : ℂ)⁻¹ * ∫ t : ℝ, Set.indicator {t : ℝ | ε < |t|}
      (modBhtIntegrand (fun t ↦ lam * signedPow sgn a t) (dilateOp α f) (dilateOp α g) x) t =
      (α : ℂ)⁻¹ * ∫ u : ℝ, G u := by
    rw [← integral_const_mul, ← hcomp]; congr 1 with t; exact (hpt t).symm
  exact mul_left_cancel₀ (inv_ne_zero hα_ne) hEq

/-- Dilation commutation for the principal-value modulated bilinear Hilbert transform with
homogeneous phase $\lambda \, \mathrm{signedPow}(\sigma, a, t)$. -/
theorem modBhtOp_dilateOp_signedPow (sgn : Bool) (a : ℝ) {α : ℝ} (hα : 0 < α)
    (lam : ℝ) (f g : ℝ → ℂ) (x : ℝ) :
    modBhtOp (fun t ↦ lam * signedPow sgn a t) (dilateOp α f) (dilateOp α g) x =
      modBhtOp (fun t ↦ (lam / α ^ a) * signedPow sgn a t) f g (α * x) := by
  rw [modBhtOp_def, modBhtOp_def]
  have hfun : (fun ε : ℝ ↦ modBhtTruncated (fun t ↦ lam * signedPow sgn a t)
      (dilateOp α f) (dilateOp α g) ε x) =
      (fun ε : ℝ ↦ modBhtTruncated (fun t ↦ (lam / α ^ a) * signedPow sgn a t)
        f g (α * ε) (α * x)) := by
    ext ε; exact modBhtTruncated_dilateOp_signedPow sgn a hα lam f g ε x
  rw [hfun]
  change Filter.lim (Filter.map ((fun δ ↦ modBhtTruncated
      (fun t ↦ (lam / α ^ a) * signedPow sgn a t) f g δ (α * x)) ∘ (fun ε ↦ α * ε))
      (𝓝[>] (0 : ℝ))) = _
  rw [← Filter.map_map, map_mul_nhdsWithin_Ioi_zero hα]; rfl

/-- Dilation invariance of the monomial bilinear Hilbert--Carleson operator. -/
theorem bilinearHilbertCarlesonMonomial_dilateOp (sgn : Bool) (a : ℝ) {α : ℝ} (hα : 0 < α)
    (f g : ℝ → ℂ) (x : ℝ) :
    bilinearHilbertCarlesonMonomial sgn a (dilateOp α f) (dilateOp α g) x =
      bilinearHilbertCarlesonMonomial sgn a f g (α * x) := by
  rw [bilinearHilbertCarlesonMonomial_def, bilinearHilbertCarlesonMonomial_def,
    bilinearHilbertCarleson_def, bilinearHilbertCarleson_def]
  let e : ℝ ≃ ℝ := Equiv.mulRight₀ (α ^ a)⁻¹ (inv_ne_zero (Real.rpow_pos_of_pos hα a).ne')
  have hEq : (fun lam : ℝ ↦ ‖modBhtOp (fun t ↦ lam * signedPow sgn a t)
      (dilateOp α f) (dilateOp α g) x‖ₑ) =
      (fun lam : ℝ ↦ ‖modBhtOp (fun t ↦ lam * signedPow sgn a t) f g (α * x)‖ₑ) ∘ e := by
    ext lam
    simp only [Function.comp_apply, e, Equiv.mulRight₀_apply, ← div_eq_mul_inv]
    rw [modBhtOp_dilateOp_signedPow sgn a hα lam f g x]
  rw [hEq]
  exact e.iSup_comp (g := fun lam : ℝ ↦ ‖modBhtOp (fun t ↦ lam * signedPow sgn a t) f g (α * x)‖ₑ)

private lemma modBhtOp_eq_const_mul_of_truncated {φ₁ φ₂ : ℝ → ℝ} {f₁ g₁ f₂ g₂ : ℝ → ℂ}
    {x : ℝ} {u : ℂ}
    (htrunc : ∀ ε, modBhtTruncated φ₁ f₁ g₁ ε x = u * modBhtTruncated φ₂ f₂ g₂ ε x)
    (h : ∃ L : ℂ, HasModBhtPV φ₂ f₂ g₂ x L) :
    modBhtOp φ₁ f₁ g₁ x = u * modBhtOp φ₂ f₂ g₂ x := by
  rcases h with ⟨L, hL⟩
  rw [modBhtOp_def, modBhtOp_def, show (fun ε ↦ modBhtTruncated φ₁ f₁ g₁ ε x) =
    (fun ε ↦ u * modBhtTruncated φ₂ f₂ g₂ ε x) from funext htrunc]
  exact limUnder_const_mul_eq hL

private lemma enorm_modBhtOp_eq_of_truncated_unit {φ₁ φ₂ : ℝ → ℝ} {f₁ g₁ f₂ g₂ : ℝ → ℂ}
    {x : ℝ} {u : ℂ} (hu : ‖u‖ = 1)
    (htrunc : ∀ ε, modBhtTruncated φ₁ f₁ g₁ ε x = u * modBhtTruncated φ₂ f₂ g₂ ε x) :
    ‖modBhtOp φ₁ f₁ g₁ x‖ₑ = ‖modBhtOp φ₂ f₂ g₂ x‖ₑ := by
  rw [modBhtOp_def, modBhtOp_def, show (fun ε ↦ modBhtTruncated φ₁ f₁ g₁ ε x) =
    (fun ε ↦ u * modBhtTruncated φ₂ f₂ g₂ ε x) from funext htrunc]
  exact enorm_limUnder_const_mul_of_norm_eq_one hu _

/-- Equal linear modulation of both inputs factors out $e(2 c x)$ from `modBhtTruncated` for
every phase $\varphi$. -/
theorem modBhtTruncated_modulateOp (φ : ℝ → ℝ) (c : ℝ) (f g : ℝ → ℂ) (ε x : ℝ) :
    modBhtTruncated φ (modulateOp c f) (modulateOp c g) ε x =
      ePhase (2 * c * x) * modBhtTruncated φ f g ε x := by
  rw [modBhtTruncated_def, modBhtTruncated_def, ← integral_const_mul]
  congr 1 with t; simp only [modBhtIntegrand_def, modulateOp_apply]
  have hphase : ePhase (c * (x - t)) * ePhase (c * (x + t)) = ePhase (2 * c * x) := by
    rw [← ePhase_add]; congr 1; ring
  calc ePhase (c * (x - t)) * f (x - t) * (ePhase (c * (x + t)) * g (x + t)) *
        ePhase (φ t) / (t : ℂ)
      = (ePhase (c * (x - t)) * ePhase (c * (x + t))) *
          (f (x - t) * g (x + t) * ePhase (φ t) / (t : ℂ)) := by ring
    _ = ePhase (2 * c * x) * (f (x - t) * g (x + t) * ePhase (φ t) / (t : ℂ)) := by rw [hphase]

/-- Equal linear modulation of both inputs factors out $e(2 c x)$ from `modBhtOp` whenever the
principal-value limit exists. -/
theorem modBhtOp_modulateOp {φ : ℝ → ℝ} (c : ℝ) {f g : ℝ → ℂ} {x : ℝ}
    (h : ∃ L : ℂ, HasModBhtPV φ f g x L) :
    modBhtOp φ (modulateOp c f) (modulateOp c g) x =
      ePhase (2 * c * x) * modBhtOp φ f g x :=
  modBhtOp_eq_const_mul_of_truncated (fun ε ↦ modBhtTruncated_modulateOp φ c f g ε x) h

/-- Unconditional modulation invariance of the bilinear Hilbert--Carleson operator for every
phase $\psi$ and frequency $c \in \mathbb{R}$. -/
theorem bilinearHilbertCarleson_modulateOp (ψ : ℝ → ℝ) (c : ℝ) (f g : ℝ → ℂ) (x : ℝ) :
    bilinearHilbertCarleson ψ (modulateOp c f) (modulateOp c g) x =
      bilinearHilbertCarleson ψ f g x := by
  rw [bilinearHilbertCarleson_def, bilinearHilbertCarleson_def]
  exact iSup_congr fun lam ↦ enorm_modBhtOp_eq_of_truncated_unit (norm_ePhase (2 * c * x))
    (fun ε ↦ modBhtTruncated_modulateOp (fun t ↦ lam * ψ t) c f g ε x)

/-- Quadratic resonance identity at truncation level $\varepsilon$: equal quadratic modulations
$M_c^{(2)}$ shift the quadratic frequency by $2 c$ and factor out $e(2 c x^2)$. -/
theorem modBhtTruncated_sq_genModulateOp_two (c lam : ℝ) (f g : ℝ → ℂ) (ε x : ℝ) :
    modBhtTruncated (fun t ↦ lam * t ^ 2) (genModulateOp 2 c f) (genModulateOp 2 c g) ε x =
      ePhase (2 * c * x ^ 2) *
        modBhtTruncated (fun t ↦ (lam + 2 * c) * t ^ 2) f g ε x := by
  rw [modBhtTruncated_def, modBhtTruncated_def, ← integral_const_mul]
  congr 1 with t; simp only [modBhtIntegrand_def, genModulateOp_apply]
  have hphase : ePhase (c * (x - t) ^ 2) * ePhase (c * (x + t) ^ 2) * ePhase (lam * t ^ 2) =
      ePhase (2 * c * x ^ 2) * ePhase ((lam + 2 * c) * t ^ 2) := by
    rw [← ePhase_add, ← ePhase_add, ← ePhase_add]; congr 1; ring
  calc ePhase (c * (x - t) ^ 2) * f (x - t) * (ePhase (c * (x + t) ^ 2) * g (x + t)) *
        ePhase (lam * t ^ 2) / (t : ℂ)
      = f (x - t) * g (x + t) *
          (ePhase (c * (x - t) ^ 2) * ePhase (c * (x + t) ^ 2) * ePhase (lam * t ^ 2)) /
          (t : ℂ) := by ring
    _ = ePhase (2 * c * x ^ 2) *
          (f (x - t) * g (x + t) * ePhase ((lam + 2 * c) * t ^ 2) / (t : ℂ)) := by
        rw [hphase]; ring

/-- Quadratic resonance identity for `modBhtOp` when the principal-value limit exists. -/
theorem modBhtOp_sq_genModulateOp_two (c lam : ℝ) {f g : ℝ → ℂ} {x : ℝ}
    (h : ∃ L : ℂ, HasModBhtPV (fun t ↦ (lam + 2 * c) * t ^ 2) f g x L) :
    modBhtOp (fun t ↦ lam * t ^ 2) (genModulateOp 2 c f) (genModulateOp 2 c g) x =
      ePhase (2 * c * x ^ 2) * modBhtOp (fun t ↦ (lam + 2 * c) * t ^ 2) f g x :=
  modBhtOp_eq_const_mul_of_truncated (fun ε ↦ modBhtTruncated_sq_genModulateOp_two c lam f g ε x) h

/-- Extra quadratic modulation symmetry of the resonant quadratic ($a = 2$) bilinear
Hilbert--Carleson operator. -/
theorem bilinearHilbertCarleson_sq_genModulateOp_two (c : ℝ) (f g : ℝ → ℂ) (x : ℝ) :
    bilinearHilbertCarleson (fun t ↦ t ^ 2) (genModulateOp 2 c f) (genModulateOp 2 c g) x =
      bilinearHilbertCarleson (fun t ↦ t ^ 2) f g x := by
  rw [bilinearHilbertCarleson_def, bilinearHilbertCarleson_def]
  let e : ℝ ≃ ℝ := Equiv.addRight (2 * c)
  have hEq : (fun lam : ℝ ↦ ‖modBhtOp (fun t ↦ lam * t ^ 2)
      (genModulateOp 2 c f) (genModulateOp 2 c g) x‖ₑ) =
      (fun lam : ℝ ↦ ‖modBhtOp (fun t ↦ lam * t ^ 2) f g x‖ₑ) ∘ e := by
    ext lam; simp only [Function.comp_apply, e, Equiv.coe_addRight]
    exact enorm_modBhtOp_eq_of_truncated_unit (norm_ePhase (2 * c * x ^ 2))
      (fun ε ↦ modBhtTruncated_sq_genModulateOp_two c lam f g ε x)
  rw [hEq]
  exact e.iSup_comp (g := fun lam : ℝ ↦ ‖modBhtOp (fun t ↦ lam * t ^ 2) f g x‖ₑ)

private lemma modBhtTruncated_id_modulateOp_pair (b c lam : ℝ) (f g : ℝ → ℂ) (ε x : ℝ) :
    modBhtTruncated (fun t ↦ lam * t) (modulateOp b f) (modulateOp c g) ε x =
      ePhase ((b + c) * x) * modBhtTruncated (fun t ↦ (lam + c - b) * t) f g ε x := by
  rw [modBhtTruncated_def, modBhtTruncated_def, ← integral_const_mul]
  congr 1 with t; simp only [modBhtIntegrand_def, modulateOp_apply]
  have hphase : ePhase (b * (x - t)) * ePhase (c * (x + t)) * ePhase (lam * t) =
      ePhase ((b + c) * x) * ePhase ((lam + c - b) * t) := by
    rw [← ePhase_add, ← ePhase_add, ← ePhase_add]; congr 1; ring
  calc ePhase (b * (x - t)) * f (x - t) * (ePhase (c * (x + t)) * g (x + t)) *
        ePhase (lam * t) / (t : ℂ)
      = f (x - t) * g (x + t) *
          (ePhase (b * (x - t)) * ePhase (c * (x + t)) * ePhase (lam * t)) / (t : ℂ) := by ring
    _ = ePhase ((b + c) * x) *
          (f (x - t) * g (x + t) * ePhase ((lam + c - b) * t) / (t : ℂ)) := by rw [hphase]; ring

/-- Linear resonance identity for independent linear modulations $(M_b f, M_c g)$ when the
principal-value limit exists. -/
theorem modBhtOp_id_modulateOp_pair (b c lam : ℝ) {f g : ℝ → ℂ} {x : ℝ}
    (h : ∃ L : ℂ, HasModBhtPV (fun t ↦ (lam + c - b) * t) f g x L) :
    modBhtOp (fun t ↦ lam * t) (modulateOp b f) (modulateOp c g) x =
      ePhase ((b + c) * x) * modBhtOp (fun t ↦ (lam + c - b) * t) f g x :=
  modBhtOp_eq_const_mul_of_truncated (fun ε ↦ modBhtTruncated_id_modulateOp_pair b c lam f g ε x) h

/-- Two-parameter linear modulation invariance of the resonant linear ($a = 1$) bilinear
Hilbert--Carleson operator. -/
theorem bilinearHilbertCarleson_id_modulateOp_pair (b c : ℝ) (f g : ℝ → ℂ) (x : ℝ) :
    bilinearHilbertCarleson id (modulateOp b f) (modulateOp c g) x =
      bilinearHilbertCarleson id f g x := by
  rw [bilinearHilbertCarleson_def, bilinearHilbertCarleson_def]
  let e : ℝ ≃ ℝ := Equiv.addRight (c - b)
  have hEq : (fun lam : ℝ ↦ ‖modBhtOp (fun t ↦ lam * id t)
      (modulateOp b f) (modulateOp c g) x‖ₑ) =
      (fun lam : ℝ ↦ ‖modBhtOp (fun t ↦ lam * id t) f g x‖ₑ) ∘ e := by
    ext lam; simp only [Function.comp_apply, id_eq, e, Equiv.coe_addRight, ← add_sub_assoc]
    exact enorm_modBhtOp_eq_of_truncated_unit (norm_ePhase ((b + c) * x))
      (fun ε ↦ modBhtTruncated_id_modulateOp_pair b c lam f g ε x)
  rw [hEq]
  exact e.iSup_comp (g := fun lam : ℝ ↦ ‖modBhtOp (fun t ↦ lam * id t) f g x‖ₑ)

/-- Linear resonance identity for opposite quadratic modulations $(M_c^{(2)} f, M_{-c}^{(2)} g)$:
since $c(x - t)^2 - c(x + t)^2 = -4 c x t$, the linear frequency shifts by $-4 c x$ with no
external phase factor. -/
theorem modBhtOp_id_genModulateOp_two_pair (c lam : ℝ) (f g : ℝ → ℂ) (x : ℝ) :
    modBhtOp (fun t ↦ lam * t) (genModulateOp 2 c f) (genModulateOp 2 (-c) g) x =
      modBhtOp (fun t ↦ (lam - 4 * c * x) * t) f g x := by
  rw [modBhtOp_def, modBhtOp_def]; congr 1 with ε
  rw [modBhtTruncated_def, modBhtTruncated_def]; congr 1 with t
  simp only [modBhtIntegrand_def, genModulateOp_apply]
  have hphase : ePhase (c * (x - t) ^ 2) * ePhase (-c * (x + t) ^ 2) * ePhase (lam * t) =
      ePhase ((lam - 4 * c * x) * t) := by
    rw [← ePhase_add, ← ePhase_add]; congr 1; ring
  calc ePhase (c * (x - t) ^ 2) * f (x - t) * (ePhase (-c * (x + t) ^ 2) * g (x + t)) *
        ePhase (lam * t) / (t : ℂ)
      = f (x - t) * g (x + t) *
          (ePhase (c * (x - t) ^ 2) * ePhase (-c * (x + t) ^ 2) * ePhase (lam * t)) /
          (t : ℂ) := by ring
    _ = f (x - t) * g (x + t) * ePhase ((lam - 4 * c * x) * t) / (t : ℂ) := by rw [hphase]

/-- Extra opposite-chirp quadratic modulation invariance of the resonant linear ($a = 1$)
bilinear Hilbert--Carleson operator. -/
theorem bilinearHilbertCarleson_id_genModulateOp_two_pair (c : ℝ) (f g : ℝ → ℂ) (x : ℝ) :
    bilinearHilbertCarleson id (genModulateOp 2 c f) (genModulateOp 2 (-c) g) x =
      bilinearHilbertCarleson id f g x := by
  rw [bilinearHilbertCarleson_def, bilinearHilbertCarleson_def]
  let e : ℝ ≃ ℝ := Equiv.subRight (4 * c * x)
  have hEq : (fun lam : ℝ ↦ ‖modBhtOp (fun t ↦ lam * id t)
      (genModulateOp 2 c f) (genModulateOp 2 (-c) g) x‖ₑ) =
      (fun lam : ℝ ↦ ‖modBhtOp (fun t ↦ lam * id t) f g x‖ₑ) ∘ e := by
    ext lam; simp only [Function.comp_apply, id_eq, e, Equiv.subRight_apply]
    rw [modBhtOp_id_genModulateOp_two_pair c lam f g x]
  rw [hEq]
  exact e.iSup_comp (g := fun lam : ℝ ↦ ‖modBhtOp (fun t ↦ lam * id t) f g x‖ₑ)

end SymmetriesAndResonances

/-! ### Exponent ranges and boundedness predicates -/

section ExponentRanges

/-- A positive real exponent $a > 0$ is non-resonant for the monomial bilinear Hilbert--Carleson
operator if $a \notin \{1, 2\}$. -/
def IsNonResonantExponent (a : ℝ) : Prop := 0 < a ∧ a ≠ 1 ∧ a ≠ 2

@[simp] lemma isNonResonantExponent_iff {a : ℝ} :
    IsNonResonantExponent a ↔ 0 < a ∧ a ≠ 1 ∧ a ≠ 2 := Iff.rfl

/-- The full bilinear Hilbert transform Hölder exponent range:
$\frac{1}{p} + \frac{1}{q} = \frac{1}{r}$ with $1 < p, q \le \infty$ and
$\frac{2}{3} < r < \infty$. -/
def IsBHTRangeTriple (p q r : ℝ≥0∞) : Prop :=
  IsHolderTriple p q r ∧ 1 < p ∧ 1 < q ∧ (2 / 3 : ℝ≥0∞) < r ∧ r < ⊤

@[simp] lemma isBHTRangeTriple_iff {p q r : ℝ≥0∞} :
    IsBHTRangeTriple p q r ↔
      IsHolderTriple p q r ∧ 1 < p ∧ 1 < q ∧ (2 / 3 : ℝ≥0∞) < r ∧ r < ⊤ := Iff.rfl

/-- The local-$L^2$ Hölder exponent range:
$\frac{1}{p} + \frac{1}{q} = \frac{1}{r}$ with $2 < p, q \le \infty$ and $1 < r < \infty$. -/
def IsLocalL2RangeTriple (p q r : ℝ≥0∞) : Prop :=
  IsHolderTriple p q r ∧ 2 < p ∧ 2 < q ∧ 1 < r ∧ r < ⊤

@[simp] lemma isLocalL2RangeTriple_iff {p q r : ℝ≥0∞} :
    IsLocalL2RangeTriple p q r ↔
      IsHolderTriple p q r ∧ 2 < p ∧ 2 < q ∧ 1 < r ∧ r < ⊤ := Iff.rfl

/-- The strict local-$L^2$ dual Hölder quadruple range:
$\frac{1}{p} + \frac{1}{q} = \frac{1}{r}$, $\frac{1}{r} + \frac{1}{r'} = 1$, and
$2 < p, q, r' < \infty$. -/
def IsStrictLocalL2RangeTriple (p q r r' : ℝ≥0∞) : Prop :=
  IsDualHolderQuadruple p q r r' ∧ 2 < p ∧ p < ⊤ ∧ 2 < q ∧ q < ⊤ ∧ 2 < r' ∧ r' < ⊤

@[simp] lemma isStrictLocalL2RangeTriple_iff {p q r r' : ℝ≥0∞} :
    IsStrictLocalL2RangeTriple p q r r' ↔
      IsDualHolderQuadruple p q r r' ∧ 2 < p ∧ p < ⊤ ∧ 2 < q ∧ q < ⊤ ∧ 2 < r' ∧ r' < ⊤ :=
  Iff.rfl

/-- Strong-type $L^p(\mathbb{R}) \times L^q(\mathbb{R}) \to L^r(\mathbb{R})$ boundedness of a
nonnegative extended-real-valued subbilinear operator $T$. -/
def IsSubbilinearLpBounded (T : (ℝ → ℂ) → (ℝ → ℂ) → ℝ → ℝ≥0∞) (p q r : ℝ≥0∞) : Prop :=
  ∃ C : ℝ≥0, ∀ f g : ℝ → ℂ, MemLp f p volume → MemLp g q volume →
    eLpNorm (T f g) r volume ≤ (C : ℝ≥0∞) * eLpNorm f p volume * eLpNorm g q volume

@[simp] lemma isSubbilinearLpBounded_iff {T : (ℝ → ℂ) → (ℝ → ℂ) → ℝ → ℝ≥0∞}
    {p q r : ℝ≥0∞} :
    IsSubbilinearLpBounded T p q r ↔
      ∃ C : ℝ≥0, ∀ f g : ℝ → ℂ, MemLp f p volume → MemLp g q volume →
        eLpNorm (T f g) r volume ≤ (C : ℝ≥0∞) * eLpNorm f p volume * eLpNorm g q volume :=
  Iff.rfl

/-- Strong-type $L^p(\mathbb{R}) \times L^q(\mathbb{R}) \to L^r(\mathbb{R})$ boundedness of a
subbilinear operator $T$ restricted to Schwartz inputs. -/
def IsSubbilinearLpBoundedOnSchwartz (T : (ℝ → ℂ) → (ℝ → ℂ) → ℝ → ℝ≥0∞)
    (p q r : ℝ≥0∞) : Prop :=
  ∃ C : ℝ≥0, ∀ f g : SchwartzMap ℝ ℂ,
    eLpNorm (T f g) r volume ≤
      (C : ℝ≥0∞) * eLpNorm (f : ℝ → ℂ) p volume * eLpNorm (g : ℝ → ℂ) q volume

@[simp] lemma isSubbilinearLpBoundedOnSchwartz_iff {T : (ℝ → ℂ) → (ℝ → ℂ) → ℝ → ℝ≥0∞}
    {p q r : ℝ≥0∞} :
    IsSubbilinearLpBoundedOnSchwartz T p q r ↔
      ∃ C : ℝ≥0, ∀ f g : SchwartzMap ℝ ℂ,
        eLpNorm (T f g) r volume ≤
          (C : ℝ≥0∞) * eLpNorm (f : ℝ → ℂ) p volume * eLpNorm (g : ℝ → ℂ) q volume :=
  Iff.rfl

/-- Strong-type $L^p \times L^q \to L^r$ boundedness implies Schwartz-restricted boundedness. -/
theorem IsSubbilinearLpBounded.isSubbilinearLpBoundedOnSchwartz
    {T : (ℝ → ℂ) → (ℝ → ℂ) → ℝ → ℝ≥0∞} {p q r : ℝ≥0∞}
    (h : IsSubbilinearLpBounded T p q r) : IsSubbilinearLpBoundedOnSchwartz T p q r := by
  rcases h with ⟨C, hC⟩
  exact ⟨C, fun f g ↦ hC f g (f.memLp p volume) (g.memLp q volume)⟩

/-- Every local-$L^2$ exponent triple lies in the bilinear Hilbert transform range. -/
theorem IsLocalL2RangeTriple.isBHTRangeTriple {p q r : ℝ≥0∞}
    (h : IsLocalL2RangeTriple p q r) : IsBHTRangeTriple p q r := by
  rcases h with ⟨hH, hp, hq, hr1, hrt⟩
  have h23 : (2 / 3 : ℝ≥0∞) < 1 := by
    rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top)]; norm_num
  exact ⟨hH, lt_trans (by norm_num) hp, lt_trans (by norm_num) hq, lt_trans h23 hr1, hrt⟩

/-- Every strict local-$L^2$ dual quadruple yields a local-$L^2$ triple $(p, q, r)$. -/
theorem IsStrictLocalL2RangeTriple.isLocalL2RangeTriple {p q r r' : ℝ≥0∞}
    (h : IsStrictLocalL2RangeTriple p q r r') : IsLocalL2RangeTriple p q r := by
  rcases h with ⟨⟨hH, hrr'⟩, hp2, hpt, hq2, _, _, hr't⟩
  have hr'_inv_pos : 0 < 1 / r' := by rw [one_div]; exact ENNReal.inv_pos.mpr hr't.ne
  have hr_inv_lt_one : 1 / r < 1 := by
    have hne : 1 / r ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (le_self_add.trans_eq hrr')
    calc 1 / r < 1 / r + 1 / r' := ENNReal.lt_add_right hne hr'_inv_pos.ne'
      _ = 1 := hrr'
  have hr1 : 1 < r := by rw [one_div, ENNReal.inv_lt_one] at hr_inv_lt_one; exact hr_inv_lt_one
  have hp_inv_pos : 0 < 1 / p := by rw [one_div]; exact ENNReal.inv_pos.mpr hpt.ne
  have hr_inv_pos : 0 < 1 / r := by
    rw [isHolderTriple_iff] at hH; rw [← hH]; exact lt_of_lt_of_le hp_inv_pos le_self_add
  have hrt : r < ⊤ := by
    rw [one_div, ENNReal.inv_pos] at hr_inv_pos; exact lt_top_iff_ne_top.mpr hr_inv_pos
  exact ⟨hH, hp2, hq2, hr1, hrt⟩

/-- Symmetry of `IsBHTRangeTriple` in its first two exponents. -/
lemma IsBHTRangeTriple.symm {p q r : ℝ≥0∞} (h : IsBHTRangeTriple p q r) :
    IsBHTRangeTriple q p r := by
  rcases h with ⟨hH, hp, hq, hr1, hrt⟩; exact ⟨hH.symm, hq, hp, hr1, hrt⟩

/-- Symmetry of `IsLocalL2RangeTriple` in its first two exponents. -/
lemma IsLocalL2RangeTriple.symm {p q r : ℝ≥0∞} (h : IsLocalL2RangeTriple p q r) :
    IsLocalL2RangeTriple q p r := by
  rcases h with ⟨hH, hp, hq, hr1, hrt⟩; exact ⟨hH.symm, hq, hp, hr1, hrt⟩

/-- Symmetry of `IsStrictLocalL2RangeTriple` in its first two exponents. -/
lemma IsStrictLocalL2RangeTriple.symm_pq {p q r r' : ℝ≥0∞}
    (h : IsStrictLocalL2RangeTriple p q r r') : IsStrictLocalL2RangeTriple q p r r' := by
  rcases h with ⟨hD, hp2, hpt, hq2, hqt, hr'2, hr't⟩
  exact ⟨hD.symm_pq, hq2, hqt, hp2, hpt, hr'2, hr't⟩

theorem isNonResonantExponent_three : IsNonResonantExponent 3 := by
  rw [isNonResonantExponent_iff]; norm_num

theorem isNonResonantExponent_half : IsNonResonantExponent (1 / 2) := by
  rw [isNonResonantExponent_iff]; norm_num

theorem not_isNonResonantExponent_one : ¬ IsNonResonantExponent 1 := by
  rw [isNonResonantExponent_iff]; norm_num

theorem not_isNonResonantExponent_two : ¬ IsNonResonantExponent 2 := by
  rw [isNonResonantExponent_iff]; norm_num

theorem isBHTRangeTriple_two_two_one : IsBHTRangeTriple 2 2 1 := by
  refine ⟨isHolderTriple_two_two_one, by norm_num, by norm_num, ?_, ENNReal.one_lt_top⟩
  rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top)]; norm_num

theorem isLocalL2RangeTriple_four_four_two : IsLocalL2RangeTriple 4 4 2 := by
  refine ⟨?_, by norm_num, by norm_num, by norm_num, ENNReal.ofNat_lt_top⟩
  rw [isHolderTriple_iff, ← ENNReal.add_div, show (1 : ℝ≥0∞) + 1 = 2 by norm_num,
    ENNReal.div_eq_div_iff (by norm_num) ENNReal.ofNat_ne_top (by norm_num)
      ENNReal.ofNat_ne_top]
  norm_num

theorem isLocalL2RangeTriple_three_top_three : IsLocalL2RangeTriple 3 ⊤ 3 := by
  refine ⟨?_, by norm_num, ENNReal.ofNat_lt_top, by norm_num, ENNReal.ofNat_lt_top⟩
  simp [isHolderTriple_iff]

theorem isStrictLocalL2RangeTriple_three_three_three_halves_three :
    IsStrictLocalL2RangeTriple 3 3 (3 / 2) 3 := by
  have h13 : (1 : ℝ≥0∞) / 3 + 1 / 3 = 2 / 3 := by rw [← ENNReal.add_div]; norm_num
  have hdiv : (1 : ℝ≥0∞) / (3 / 2) = 2 / 3 := by
    rw [one_div, ENNReal.inv_div (Or.inl ENNReal.ofNat_ne_top) (Or.inl (by norm_num))]
  have hsum : (2 : ℝ≥0∞) / 3 + 1 / 3 = 1 := by
    rw [← ENNReal.add_div, show (2 : ℝ≥0∞) + 1 = 3 by norm_num,
      ENNReal.div_self (by norm_num) ENNReal.ofNat_ne_top]
  refine ⟨⟨?_, ?_⟩, by norm_num, ENNReal.ofNat_lt_top, by norm_num, ENNReal.ofNat_lt_top,
    by norm_num, ENNReal.ofNat_lt_top⟩
  · rw [isHolderTriple_iff, h13, hdiv]
  · rw [hdiv, hsum]

theorem not_isBHTRangeTriple_one_two_two_thirds : ¬ IsBHTRangeTriple 1 2 (2 / 3) := by
  rintro ⟨_, hp, _⟩; exact lt_irrefl (1 : ℝ≥0∞) hp

end ExponentRanges

end MeasureTheory
