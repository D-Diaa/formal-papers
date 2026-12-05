module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# One-Dimensional Polyhomogeneous Conormal Symbols and Stationary Phase

Domain-agnostic 1D conormal microlocal analysis on an arbitrary parameter space `X`: homogeneous,
smooth Hörmander, and smooth-remainder polyhomogeneous symbols $S^m_{\mathrm{phg}}(X; \mathbb{R})$
with asymptotic term uniqueness, principal symbols, Cauchy-product algebra, frequency dilation,
sign-branch folding, and smooth inverse-composition expansions; punctured 1D conormal bundles and
bilateral oscillatory parity folding; exact Fourier reduction and arbitrary-order smooth stationary
phase for the 2D hyperbolic saddle $\Phi(u, v) = u v$ on Schwartz space; Banach-valued causal ray
FTC, Duhamel variation of constants, and non-vacuity / Gaussian witnesses.

## Main declarations

* `Microlocal.IsHomogeneous1D`, `Microlocal.IsSymbolOrder1D`, `Microlocal.IsSmoothSymbol1D`,
  `Microlocal.IsSmoothSymbol1D.mul`, `Microlocal.IsSmoothSymbol1D.comp_mul_left`,
  `Microlocal.isSmoothSymbol1D_of_isHomogeneous1D`, `Microlocal.isSmoothSymbol1D_rpow_abs`,
  `Microlocal.isSmoothSymbol1D_rpow_one_add_abs`, `Microlocal.isSmoothSymbol1D_zpow`
* `Microlocal.HasPolyhomogeneousExpansion`, `Microlocal.IsPolyhomogeneous1D`,
  `Microlocal.principalSymbol`, `Microlocal.HasPolyhomogeneousExpansion.pullback`,
  `Microlocal.IsPolyhomogeneous1D.pullback`, `Microlocal.HasPolyhomogeneousExpansion.unique_terms`,
  `Microlocal.HasPolyhomogeneousExpansion.tendsto_principalSymbol`,
  `Microlocal.HasPolyhomogeneousExpansion.mul`,
  `Microlocal.HasPolyhomogeneousExpansion.comp_mul_left`,
  `Microlocal.isSmoothSymbol1D_comp_inv_of_vanish`,
  `Microlocal.hasPolyhomogeneousExpansion_comp_inv`,
  `Microlocal.hasPolyhomogeneousExpansion_comp_inv_param`
* `Microlocal.conormalBundle`, `Microlocal.IsAntipodalPair`, `Microlocal.oscillatoryKernel`,
  `Microlocal.parityFoldSymbol`, `Microlocal.oscillatory_parity_fold`,
  `Microlocal.HasPolyhomogeneousExpansion.parityFoldSymbol`
* `Microlocal.hyperbolicSaddleIntegral`, `Microlocal.hyperbolicSaddleTerm`,
  `Microlocal.hyperbolicSaddleIntegral_eq_fourier_scale`,
  `Microlocal.hasDerivAt_and_contDiffOn_integral_of_dominated`,
  `Microlocal.hasPolyhomogeneousExpansion_hyperbolicSaddleIntegral`,
  `Microlocal.principalSymbol_hyperbolicSaddleIntegral`
* `Microlocal.eval_zero_eq_neg_integral_of_causal`,
  `Microlocal.eval_zero_eq_neg_integral_Ioi_of_causal`, `Microlocal.duhamel_variation_of_constants`,
  `Microlocal.not_isSymbolOrder1D_exp_abs`,
  `Microlocal.isSymbolOrder1D_exp_I_sq_and_not_isSmoothSymbol1D`,
  `Microlocal.exists_isPolyhomogeneous1D_and_not`,
  `Microlocal.hyperbolicSaddleIntegral_gaussian_principal`
-/

@[expose] public section

namespace Microlocal

open Complex Filter Function MeasureTheory Set Topology
open scoped ContDiff FourierTransform Nat Real SchwartzMap

section OneDimSymbols
variable {X : Type*}
/-- Positive homogeneity of degree $d \in \mathbb{R}$ on $\mathbb{R} \setminus \{0\}$. -/
def IsHomogeneous1D (d : ℝ) (f : ℝ → ℂ) : Prop :=
  ∀ ξ : ℝ, ξ ≠ 0 → ∀ t : ℝ, 0 < t → f (t * ξ) = ((t ^ d : ℝ) : ℂ) * f ξ

lemma isHomogeneous1D_def (d : ℝ) (f : ℝ → ℂ) : IsHomogeneous1D d f =
    (∀ ξ : ℝ, ξ ≠ 0 → ∀ t : ℝ, 0 < t → f (t * ξ) = ((t ^ d : ℝ) : ℂ) * f ξ) := rfl

@[simp, grind =] lemma isHomogeneous1D_iff {d : ℝ} {f : ℝ → ℂ} : IsHomogeneous1D d f ↔
    ∀ ξ : ℝ, ξ ≠ 0 → ∀ t : ℝ, 0 < t → f (t * ξ) = ((t ^ d : ℝ) : ℂ) * f ξ := Iff.rfl

lemma isHomogeneous1D_zero (d : ℝ) : IsHomogeneous1D d (0 : ℝ → ℂ) := fun _ _ _ _ ↦ by simp

lemma IsHomogeneous1D.add {d : ℝ} {f g : ℝ → ℂ} (hf : IsHomogeneous1D d f)
    (hg : IsHomogeneous1D d g) : IsHomogeneous1D d (fun ξ ↦ f ξ + g ξ) :=
  fun ξ hξ t ht ↦ by dsimp only; rw [hf ξ hξ t ht, hg ξ hξ t ht, mul_add]

lemma IsHomogeneous1D.neg {d : ℝ} {f : ℝ → ℂ} (hf : IsHomogeneous1D d f) :
    IsHomogeneous1D d (fun ξ ↦ -f ξ) := fun ξ hξ t ht ↦ by dsimp only; rw [hf ξ hξ t ht, mul_neg]

lemma IsHomogeneous1D.sub {d : ℝ} {f g : ℝ → ℂ} (hf : IsHomogeneous1D d f)
    (hg : IsHomogeneous1D d g) : IsHomogeneous1D d (fun ξ ↦ f ξ - g ξ) :=
  fun ξ hξ t ht ↦ by dsimp only; rw [hf ξ hξ t ht, hg ξ hξ t ht, mul_sub]

lemma IsHomogeneous1D.const_mul {d : ℝ} {f : ℝ → ℂ} (hf : IsHomogeneous1D d f) (c : ℂ) :
    IsHomogeneous1D d (fun ξ ↦ c * f ξ) := fun ξ hξ t ht ↦ by dsimp only; rw [hf ξ hξ t ht]; ring

lemma IsHomogeneous1D.mul {d₁ d₂ : ℝ} {f g : ℝ → ℂ} (hf : IsHomogeneous1D d₁ f)
    (hg : IsHomogeneous1D d₂ g) : IsHomogeneous1D (d₁ + d₂) (fun ξ ↦ f ξ * g ξ) := fun ξ hξ t ht ↦
  by dsimp only; rw [hf ξ hξ t ht, hg ξ hξ t ht, Real.rpow_add ht, Complex.ofReal_mul]; ring

lemma isHomogeneous1D_sum {ι : Type*} {d : ℝ} (s : Finset ι) {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ s, IsHomogeneous1D d (f i)) : IsHomogeneous1D d (fun ξ ↦ ∑ i ∈ s, f i ξ) :=
  fun ξ hξ t ht ↦ by
    dsimp only; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i hi ↦ hf i hi ξ hξ t ht

lemma IsHomogeneous1D.eq_rpow_abs_mul {d : ℝ} {f : ℝ → ℂ} (hf : IsHomogeneous1D d f)
    {ξ : ℝ} (hξ : ξ ≠ 0) : f ξ = ((|ξ| ^ d : ℝ) : ℂ) * (if 0 < ξ then f 1 else f (-1)) := by
  split_ifs with h
  · simpa [mul_one, abs_of_pos h] using hf 1 one_ne_zero |ξ| (abs_pos.mpr hξ)
  · simpa [abs_of_neg (lt_of_le_of_ne (not_lt.mp h) hξ)] using
      hf (-1) (by norm_num) |ξ| (abs_pos.mpr hξ)

lemma IsHomogeneous1D.norm_le {d : ℝ} {f : ℝ → ℂ} (hf : IsHomogeneous1D d f)
    {ξ : ℝ} (hξ : ξ ≠ 0) : ‖f ξ‖ ≤ max ‖f 1‖ ‖f (-1)‖ * |ξ| ^ d := by
  rw [hf.eq_rpow_abs_mul hξ, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg ξ) d), mul_comm]
  exact mul_le_mul_of_nonneg_right
    (by split_ifs <;> [exact le_max_left _ _; exact le_max_right _ _])
    (Real.rpow_nonneg (abs_nonneg ξ) d)

lemma isHomogeneous1D_rpow_abs (d : ℝ) :
    IsHomogeneous1D d (fun ξ : ℝ ↦ ((|ξ| ^ d : ℝ) : ℂ)) := fun ξ _ t ht ↦ by
  dsimp only; rw [abs_mul, abs_of_pos ht, Real.mul_rpow ht.le (abs_nonneg ξ), Complex.ofReal_mul]

lemma isHomogeneous1D_sign_rpow_abs (d : ℝ) :
    IsHomogeneous1D d (fun ξ : ℝ ↦ ((if 0 < ξ then |ξ| ^ d else -(|ξ| ^ d) : ℝ) : ℂ)) :=
  fun ξ hξ t ht ↦ by
    dsimp only; rcases lt_or_gt_of_ne hξ with hlt | hgt
    · simp only [not_lt.mpr (mul_neg_of_pos_of_neg ht hlt).le, not_lt.mpr hlt.le, ↓reduceIte]
      rw [abs_mul, abs_of_pos ht, Real.mul_rpow ht.le (abs_nonneg ξ)]; push_cast; ring
    · simp only [mul_pos ht hgt, hgt, ↓reduceIte]
      rw [abs_mul, abs_of_pos ht, Real.mul_rpow ht.le (abs_nonneg ξ), Complex.ofReal_mul]

/-- The 1D symbol order bound $\|a(x, \xi)\| \le C |\xi|^m$ on $\{|\xi| \ge 1\}$. -/
def IsSymbolOrder1D (m : ℝ) (a : X → ℝ → ℂ) : Prop :=
  ∀ x : X, ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : ℝ, 1 ≤ |ξ| → ‖a x ξ‖ ≤ C * |ξ| ^ m

lemma isSymbolOrder1D_def (m : ℝ) (a : X → ℝ → ℂ) : IsSymbolOrder1D m a =
    (∀ x : X, ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : ℝ, 1 ≤ |ξ| → ‖a x ξ‖ ≤ C * |ξ| ^ m) := rfl

@[simp, grind =] lemma isSymbolOrder1D_iff {m : ℝ} {a : X → ℝ → ℂ} : IsSymbolOrder1D m a ↔
    ∀ x : X, ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : ℝ, 1 ≤ |ξ| → ‖a x ξ‖ ≤ C * |ξ| ^ m := Iff.rfl

lemma isSymbolOrder1D_zero (m : ℝ) : IsSymbolOrder1D m (0 : X → ℝ → ℂ) :=
  fun _ ↦ ⟨0, le_rfl, fun _ _ ↦ by simp⟩

lemma IsSymbolOrder1D.mono {m₁ m₂ : ℝ} {a : X → ℝ → ℂ} (ha : IsSymbolOrder1D m₁ a)
    (hm : m₁ ≤ m₂) : IsSymbolOrder1D m₂ a := fun x ↦ let ⟨C, hC, h⟩ := ha x
  ⟨C, hC, fun ξ hξ ↦ (h ξ hξ).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hξ hm) hC)⟩

lemma IsSymbolOrder1D.add {m : ℝ} {a b : X → ℝ → ℂ} (ha : IsSymbolOrder1D m a)
    (hb : IsSymbolOrder1D m b) : IsSymbolOrder1D m (fun x ξ ↦ a x ξ + b x ξ) := fun x ↦
  let ⟨C₁, hC₁, h₁⟩ := ha x; let ⟨C₂, hC₂, h₂⟩ := hb x
  ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun ξ hξ ↦ by
    linarith [norm_add_le (a x ξ) (b x ξ), h₁ ξ hξ, h₂ ξ hξ]⟩

lemma IsSymbolOrder1D.neg {m : ℝ} {a : X → ℝ → ℂ} (ha : IsSymbolOrder1D m a) :
    IsSymbolOrder1D m (fun x ξ ↦ -a x ξ) := fun x ↦
  let ⟨C, hC, h⟩ := ha x; ⟨C, hC, fun ξ hξ ↦ by simpa only [norm_neg] using h ξ hξ⟩

lemma IsSymbolOrder1D.sub {m : ℝ} {a b : X → ℝ → ℂ} (ha : IsSymbolOrder1D m a)
    (hb : IsSymbolOrder1D m b) : IsSymbolOrder1D m (fun x ξ ↦ a x ξ - b x ξ) := by
  simpa only [sub_eq_add_neg] using ha.add hb.neg

lemma IsSymbolOrder1D.smul_left {m : ℝ} {a : X → ℝ → ℂ} (ha : IsSymbolOrder1D m a) (c : X → ℂ) :
    IsSymbolOrder1D m (fun x ξ ↦ c x * a x ξ) := fun x ↦ let ⟨C, hC, h⟩ := ha x
  ⟨‖c x‖ * C, mul_nonneg (norm_nonneg _) hC, fun ξ hξ ↦ by
    rw [norm_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (h ξ hξ) (norm_nonneg _)⟩

lemma IsSymbolOrder1D.mul {m₁ m₂ : ℝ} {a b : X → ℝ → ℂ} (ha : IsSymbolOrder1D m₁ a)
    (hb : IsSymbolOrder1D m₂ b) : IsSymbolOrder1D (m₁ + m₂) (fun x ξ ↦ a x ξ * b x ξ) := fun x ↦
  let ⟨C₁, hC₁, h₁⟩ := ha x; let ⟨C₂, hC₂, h₂⟩ := hb x
  ⟨C₁ * C₂, mul_nonneg hC₁ hC₂, fun ξ hξ ↦ by
    rw [norm_mul, Real.rpow_add (lt_of_lt_of_le zero_lt_one hξ)]
    exact (mul_le_mul (h₁ ξ hξ) (h₂ ξ hξ) (norm_nonneg _) (by positivity)).trans_eq (by ring)⟩

lemma isSymbolOrder1D_sum {ι : Type*} {m : ℝ} (s : Finset ι) {a : ι → X → ℝ → ℂ}
    (ha : ∀ i ∈ s, IsSymbolOrder1D m (a i)) : IsSymbolOrder1D m (fun x ξ ↦ ∑ i ∈ s, a i x ξ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun _ ↦ ⟨0, le_rfl, fun _ _ ↦ by simp⟩
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using
      (ha i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ ha j (Finset.mem_insert_of_mem hj))

lemma isSymbolOrder1D_of_isHomogeneous1D {d : ℝ} {a : X → ℝ → ℂ}
    (ha : ∀ x, IsHomogeneous1D d (a x)) : IsSymbolOrder1D d a := fun x ↦
  ⟨max ‖a x 1‖ ‖a x (-1)‖, le_trans (norm_nonneg _) (le_max_left _ _), fun _ hξ ↦
    (ha x).norm_le (abs_pos.mp (lt_of_lt_of_le zero_lt_one hξ))⟩

/-- A smooth 1D Hörmander symbol of order $m \in \mathbb{R}$: $\xi \mapsto a(x, \xi)$ is $C^\infty$
on $\{|\xi| \ge 1\}$ with $\|\partial_\xi^\beta a(x, \xi)\| \le C_\beta |\xi|^{m - \beta}$. -/
def IsSmoothSymbol1D (m : ℝ) (a : X → ℝ → ℂ) : Prop :=
  ∀ x : X, (∀ ξ : ℝ, 1 ≤ |ξ| → ContDiffAt ℝ ∞ (a x) ξ) ∧
    ∀ β : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : ℝ, 1 ≤ |ξ| → ‖iteratedDeriv β (a x) ξ‖ ≤ C * |ξ| ^ (m - β)

lemma isSmoothSymbol1D_def (m : ℝ) (a : X → ℝ → ℂ) : IsSmoothSymbol1D m a =
    (∀ x : X, (∀ ξ : ℝ, 1 ≤ |ξ| → ContDiffAt ℝ ∞ (a x) ξ) ∧ ∀ β : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ ξ : ℝ, 1 ≤ |ξ| → ‖iteratedDeriv β (a x) ξ‖ ≤ C * |ξ| ^ (m - β)) := rfl

@[simp, grind =] lemma isSmoothSymbol1D_iff {m : ℝ} {a : X → ℝ → ℂ} : IsSmoothSymbol1D m a ↔
    ∀ x : X, (∀ ξ : ℝ, 1 ≤ |ξ| → ContDiffAt ℝ ∞ (a x) ξ) ∧ ∀ β : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ ξ : ℝ, 1 ≤ |ξ| → ‖iteratedDeriv β (a x) ξ‖ ≤ C * |ξ| ^ (m - β) := Iff.rfl

lemma IsSmoothSymbol1D.to_isSymbolOrder1D {m : ℝ} {a : X → ℝ → ℂ} (ha : IsSmoothSymbol1D m a) :
    IsSymbolOrder1D m a := fun x ↦
  let ⟨C, hC, h⟩ := (ha x).2 0; ⟨C, hC, fun ξ hξ ↦ by simpa using h ξ hξ⟩

lemma isSmoothSymbol1D_zero (m : ℝ) : IsSmoothSymbol1D m (0 : X → ℝ → ℂ) := fun _ ↦
  ⟨fun _ _ ↦ contDiffAt_const, fun _ ↦ ⟨0, le_rfl, fun _ _ ↦ by simp⟩⟩

lemma isSmoothSymbol1D_const (c : X → ℂ) : IsSmoothSymbol1D 0 (fun x (_ : ℝ) ↦ c x) := fun x ↦
  ⟨fun _ _ ↦ contDiffAt_const, fun β ↦ by
    cases β with
    | zero => exact ⟨‖c x‖, norm_nonneg _, fun _ _ ↦ by simp⟩
    | succ k => exact ⟨0, le_rfl, fun _ _ ↦ by simp [iteratedDeriv_succ', deriv_const']⟩⟩

/-- Monotonicity of `IsSmoothSymbol1D` in the order $m_1 \le m_2$. -/
lemma IsSmoothSymbol1D.mono {m₁ m₂ : ℝ} {a : X → ℝ → ℂ} (ha : IsSmoothSymbol1D m₁ a)
    (hm : m₁ ≤ m₂) : IsSmoothSymbol1D m₂ a := fun x ↦ ⟨(ha x).1, fun β ↦
  let ⟨C, hC, h⟩ := (ha x).2 β; ⟨C, hC, fun ξ hξ ↦ (h ξ hξ).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hξ (by linarith)) hC)⟩⟩

lemma IsSmoothSymbol1D.congr_ne_zero {m : ℝ} {a b : X → ℝ → ℂ} (ha : IsSmoothSymbol1D m a)
    (h : ∀ x ξ, ξ ≠ 0 → a x ξ = b x ξ) : IsSmoothSymbol1D m b := fun x ↦ by
  have heq : ∀ ξ : ℝ, 1 ≤ |ξ| → b x =ᶠ[𝓝 ξ] a x := fun ξ hξ ↦ eventually_of_mem
    (isOpen_ne.mem_nhds (abs_pos.mp (lt_of_lt_of_le zero_lt_one hξ))) fun t ht ↦ (h x t ht).symm
  exact ⟨fun ξ hξ ↦ ((ha x).1 ξ hξ).congr_of_eventuallyEq (heq ξ hξ), fun β ↦
    let ⟨C, hC, hb⟩ := (ha x).2 β
    ⟨C, hC, fun ξ hξ ↦ by rw [(heq ξ hξ).iteratedDeriv_eq β]; exact hb ξ hξ⟩⟩

lemma IsSmoothSymbol1D.congr {m : ℝ} {a b : X → ℝ → ℂ} (ha : IsSmoothSymbol1D m a)
    (h : ∀ x ξ, a x ξ = b x ξ) : IsSmoothSymbol1D m b := ha.congr_ne_zero fun x ξ _ ↦ h x ξ

/-- Addition of smooth 1D Hörmander symbols of order $m$. -/
lemma IsSmoothSymbol1D.add {m : ℝ} {a b : X → ℝ → ℂ} (ha : IsSmoothSymbol1D m a)
    (hb : IsSmoothSymbol1D m b) : IsSmoothSymbol1D m (fun x ξ ↦ a x ξ + b x ξ) := fun x ↦
  ⟨fun ξ hξ ↦ ((ha x).1 ξ hξ).add ((hb x).1 ξ hξ), fun β ↦
    let ⟨C₁, hC₁, h₁⟩ := (ha x).2 β; let ⟨C₂, hC₂, h₂⟩ := (hb x).2 β
    ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun ξ hξ ↦ by
      rw [iteratedDeriv_fun_add (((ha x).1 ξ hξ).of_le (mod_cast le_top))
        (((hb x).1 ξ hξ).of_le (mod_cast le_top))]
      linarith [norm_add_le (iteratedDeriv β (a x) ξ) (iteratedDeriv β (b x) ξ),
        h₁ ξ hξ, h₂ ξ hξ]⟩⟩

lemma IsSmoothSymbol1D.neg {m : ℝ} {a : X → ℝ → ℂ} (ha : IsSmoothSymbol1D m a) :
    IsSmoothSymbol1D m (fun x ξ ↦ -a x ξ) := fun x ↦
  ⟨fun ξ hξ ↦ ((ha x).1 ξ hξ).neg, fun β ↦ let ⟨C, hC, h⟩ := (ha x).2 β
    ⟨C, hC, fun ξ hξ ↦ by simpa [iteratedDeriv_fun_neg] using h ξ hξ⟩⟩

lemma IsSmoothSymbol1D.sub {m : ℝ} {a b : X → ℝ → ℂ} (ha : IsSmoothSymbol1D m a)
    (hb : IsSmoothSymbol1D m b) : IsSmoothSymbol1D m (fun x ξ ↦ a x ξ - b x ξ) := by
  simpa only [sub_eq_add_neg] using ha.add hb.neg

lemma IsSmoothSymbol1D.smul_left {m : ℝ} {a : X → ℝ → ℂ} (ha : IsSmoothSymbol1D m a) (c : X → ℂ) :
    IsSmoothSymbol1D m (fun x ξ ↦ c x * a x ξ) := fun x ↦
  ⟨fun ξ hξ ↦ contDiffAt_const.mul ((ha x).1 ξ hξ), fun β ↦ let ⟨C, hC, h⟩ := (ha x).2 β
    ⟨‖c x‖ * C, mul_nonneg (norm_nonneg _) hC, fun ξ hξ ↦ by
      rw [iteratedDeriv_const_mul_field, norm_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (h ξ hξ) (norm_nonneg _)⟩⟩

lemma isSmoothSymbol1D_sum {ι : Type*} {m : ℝ} (s : Finset ι) {a : ι → X → ℝ → ℂ}
    (ha : ∀ i ∈ s, IsSmoothSymbol1D m (a i)) : IsSmoothSymbol1D m (fun x ξ ↦ ∑ i ∈ s, a i x ξ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (isSmoothSymbol1D_zero (X := X) m).congr fun _ _ ↦ by simp
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using
      (ha i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ ha j (Finset.mem_insert_of_mem hj))

/-- Leibniz closure of smooth 1D Hörmander symbols under pointwise multiplication. -/
theorem IsSmoothSymbol1D.mul {m₁ m₂ : ℝ} {a b : X → ℝ → ℂ} (ha : IsSmoothSymbol1D m₁ a)
    (hb : IsSmoothSymbol1D m₂ b) : IsSmoothSymbol1D (m₁ + m₂) (fun x ξ ↦ a x ξ * b x ξ) := fun x ↦
  ⟨fun ξ hξ ↦ ((ha x).1 ξ hξ).mul ((hb x).1 ξ hξ), fun β ↦ by
    choose C₁ hC₁ h₁ using (ha x).2; choose C₂ hC₂ h₂ using (hb x).2
    refine ⟨∑ i ∈ Finset.range (β + 1), (β.choose i : ℝ) * C₁ i * C₂ (β - i),
      Finset.sum_nonneg fun i _ ↦ by have := hC₁ i; have := hC₂ (β - i); positivity, fun ξ hξ ↦ ?_⟩
    rw [iteratedDeriv_fun_mul (((ha x).1 ξ hξ).of_le (mod_cast le_top))
      (((hb x).1 ξ hξ).of_le (mod_cast le_top)), Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
    have hmul := mul_le_mul (mul_le_mul_of_nonneg_left (h₁ i ξ hξ) (Nat.cast_nonneg (β.choose i)))
      (h₂ (β - i) ξ hξ) (norm_nonneg _) (by have := hC₁ i; positivity)
    have hexp : |ξ| ^ (m₁ - i) * |ξ| ^ (m₂ - (β - i : ℕ)) = |ξ| ^ (m₁ + m₂ - β) := by
      rw [← Real.rpow_add (lt_of_lt_of_le zero_lt_one hξ),
        Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]; congr 1; ring
    simpa only [norm_mul, Complex.norm_natCast] using hmul.trans_eq (by rw [← hexp]; ring :
      (β.choose i : ℝ) * (C₁ i * |ξ| ^ (m₁ - i)) * (C₂ (β - i) * |ξ| ^ (m₂ - (β - i : ℕ))) =
        (β.choose i : ℝ) * C₁ i * C₂ (β - i) * |ξ| ^ (m₁ + m₂ - β))⟩

private lemma eventuallyEq_abs_linear {ξ : ℝ} (hξ : ξ ≠ 0) :
    ∀ᶠ t in 𝓝 ξ, |t| = (if 0 < ξ then (1 : ℝ) else -1) * t := by
  rcases lt_or_gt_of_ne hξ with hlt | hgt
  · exact eventually_of_mem (Iio_mem_nhds hlt) fun t ht ↦ by simp [abs_of_neg ht, not_lt.mpr hlt.le]
  · exact eventually_of_mem (Ioi_mem_nhds hgt) fun t ht ↦ by simp [abs_of_pos ht, hgt]

private lemma contDiffAt_rpow_add_abs {c : ℝ} (hc : 0 ≤ c) (m : ℝ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    ContDiffAt ℝ ∞ (fun t : ℝ ↦ (((c + |t|) ^ m : ℝ) : ℂ)) ξ := by
  let s : ℝ := if 0 < ξ then 1 else -1
  have hne : c + s * ξ ≠ 0 := by
    have : s * ξ = |ξ| := by
      dsimp [s]; rcases lt_or_gt_of_ne hξ with hlt | hgt
      · simp [not_lt.mpr hlt.le, abs_of_neg hlt]
      · simp [hgt, abs_of_pos hgt]
    linarith [abs_pos.mpr hξ]
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp ξ
    ((Real.contDiffAt_rpow_const_of_ne (p := m) hne).comp ξ
      (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffAt)).congr_of_eventuallyEq
    ((eventuallyEq_abs_linear hξ).mono fun t ht ↦ by dsimp [Function.comp, s]; rw [ht])

private lemma iteratedDeriv_rpow_add_abs_bound {c : ℝ} (hc : 0 ≤ c) (β : ℕ) : ∀ m : ℝ,
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : ℝ, ξ ≠ 0 →
      ‖iteratedDeriv β (fun t : ℝ ↦ (((c + |t|) ^ m : ℝ) : ℂ)) ξ‖ ≤ C * (c + |ξ|) ^ (m - β) := by
  induction β with
  | zero => exact fun m ↦ ⟨1, zero_le_one, fun ξ _ ↦ by
      simp [abs_of_nonneg (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ c + |ξ|) m)]⟩
  | succ k ih =>
    intro m; obtain ⟨C, hC, hbound⟩ := ih (m - 1)
    refine ⟨|m| * C, mul_nonneg (abs_nonneg m) hC, fun ξ hξ ↦ ?_⟩
    let s : ℝ := if 0 < ξ then 1 else -1
    have hdeq : (deriv fun t : ℝ ↦ (((c + |t|) ^ m : ℝ) : ℂ)) =ᶠ[𝓝 ξ]
        fun y : ℝ ↦ (m : ℂ) * ((s : ℂ) * (((c + |y|) ^ (m - 1) : ℝ) : ℂ)) := by
      filter_upwards [isOpen_ne.mem_nhds hξ, eventuallyEq_abs_linear hξ,
        (eventuallyEq_abs_linear hξ).eventually_nhds] with y hy hyeq hloc
      have hpos : 0 < c + s * y := by rw [← hyeq]; linarith [abs_pos.mpr hy]
      have hm : HasDerivAt (fun t : ℝ ↦ s * t) s y := by simpa using (hasDerivAt_id y).const_mul s
      have hd1 : HasDerivAt (fun t : ℝ ↦ (c + s * t) ^ m) (s * m * (c + s * y) ^ (m - 1)) y := by
        simpa [zero_add] using ((hasDerivAt_const y c).fun_add hm).rpow_const (p := m)
          (Or.inl hpos.ne')
      have hfeq : (fun t : ℝ ↦ (((c + |t|) ^ m : ℝ) : ℂ)) =ᶠ[𝓝 y]
          fun t ↦ (((c + s * t) ^ m : ℝ) : ℂ) :=
        hloc.mono fun t ht ↦ by dsimp only; rw [ht]
      rw [hfeq.deriv_eq, hd1.ofReal_comp.deriv, ← hyeq]; push_cast; ring
    rw [iteratedDeriv_succ', hdeq.iteratedDeriv_eq k, iteratedDeriv_const_mul_field,
      iteratedDeriv_const_mul_field, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, show |s| = 1 by dsimp [s]; split_ifs <;> simp, one_mul]
    exact (mul_le_mul_of_nonneg_left (hbound ξ hξ) (abs_nonneg m)).trans_eq (by push_cast; ring_nf)

/-- For any $m \in \mathbb{R}$, $(x, \xi) \mapsto |\xi|^m$ is a smooth 1D symbol of order $m$. -/
theorem isSmoothSymbol1D_rpow_abs (m : ℝ) :
    IsSmoothSymbol1D m (fun (_ : X) (ξ : ℝ) ↦ ((|ξ| ^ m : ℝ) : ℂ)) := fun _ ↦
  ⟨fun ξ hξ ↦ by
      simpa using contDiffAt_rpow_add_abs le_rfl m (abs_pos.mp (lt_of_lt_of_le zero_lt_one hξ)),
   fun β ↦ let ⟨C, hC, hb⟩ := iteratedDeriv_rpow_add_abs_bound le_rfl β m
    ⟨C, hC, fun ξ hξ ↦ by simpa using hb ξ (abs_pos.mp (lt_of_lt_of_le zero_lt_one hξ))⟩⟩

/-- For any $m \in \mathbb{R}$, $(x, \xi) \mapsto (1 + |\xi|)^m$ is a smooth 1D symbol. -/
theorem isSmoothSymbol1D_rpow_one_add_abs (m : ℝ) :
    IsSmoothSymbol1D m (fun (_ : X) (ξ : ℝ) ↦ (((1 + |ξ|) ^ m : ℝ) : ℂ)) := fun _ ↦
  ⟨fun ξ hξ ↦ contDiffAt_rpow_add_abs zero_le_one m (abs_pos.mp (lt_of_lt_of_le zero_lt_one hξ)),
   fun β ↦ by
    obtain ⟨C, hC, hb⟩ := iteratedDeriv_rpow_add_abs_bound zero_le_one β m
    refine ⟨C * max (2 ^ (m - β)) 1, by positivity, fun ξ hξ ↦ ?_⟩
    have hξpos : 0 < |ξ| := lt_of_lt_of_le zero_lt_one hξ
    have h1 : (1 + |ξ|) ^ (m - β) ≤ max (2 ^ (m - β)) 1 * |ξ| ^ (m - β) := by
      by_cases hexp : 0 ≤ m - β
      · exact ((Real.rpow_le_rpow (by positivity) (by linarith) hexp).trans_eq
          (Real.mul_rpow (by norm_num) hξpos.le)).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      · exact ((Real.rpow_le_rpow_of_nonpos hξpos (by linarith) (le_of_not_ge hexp)).trans_eq
          (one_mul _).symm).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    exact (hb ξ (abs_pos.mp hξpos)).trans ((mul_le_mul_of_nonneg_left h1 hC).trans_eq (by ring))⟩

private lemma IsHomogeneous1D.eventuallyEq_rpow_abs {d : ℝ} {f : ℝ → ℂ} (hf : IsHomogeneous1D d f)
    {ξ : ℝ} (hξ : ξ ≠ 0) :
    f =ᶠ[𝓝 ξ] fun t : ℝ ↦ (if 0 < ξ then f 1 else f (-1)) * ((|t| ^ d : ℝ) : ℂ) := by
  rcases lt_or_gt_of_ne hξ with hlt | hgt
  · exact eventually_of_mem (Iio_mem_nhds hlt) fun t (ht : t < 0) ↦ by
      simp [hf.eq_rpow_abs_mul ht.ne, not_lt.mpr ht.le, not_lt.mpr hlt.le, mul_comm]
  · exact eventually_of_mem (Ioi_mem_nhds hgt) fun t (ht : 0 < t) ↦ by
      simp [hf.eq_rpow_abs_mul ht.ne', ht, hgt, mul_comm]

lemma IsHomogeneous1D.contDiffAt {d : ℝ} {f : ℝ → ℂ} (hf : IsHomogeneous1D d f)
    {ξ : ℝ} (hξ : ξ ≠ 0) : ContDiffAt ℝ ∞ f ξ :=
  (contDiffAt_const.mul (by simpa using contDiffAt_rpow_add_abs le_rfl d hξ)).congr_of_eventuallyEq
    (hf.eventuallyEq_rpow_abs hξ)

/-- Every positively homogeneous 1D function of degree $d$ is a smooth 1D symbol of order $d$. -/
theorem isSmoothSymbol1D_of_isHomogeneous1D {d : ℝ} {a : X → ℝ → ℂ}
    (ha : ∀ x, IsHomogeneous1D d (a x)) : IsSmoothSymbol1D d a := fun x ↦ by
  refine ⟨fun ξ hξ ↦ (ha x).contDiffAt (abs_pos.mp (lt_of_lt_of_le zero_lt_one hξ)), fun β ↦ ?_⟩
  obtain ⟨C, hC, hb⟩ := iteratedDeriv_rpow_add_abs_bound le_rfl β d
  refine ⟨max ‖a x 1‖ ‖a x (-1)‖ * C, mul_nonneg (le_trans (norm_nonneg _) (le_max_left _ _)) hC,
    fun ξ hξ ↦ ?_⟩
  have hξne : ξ ≠ 0 := abs_pos.mp (lt_of_lt_of_le zero_lt_one hξ)
  rw [((ha x).eventuallyEq_rpow_abs hξne).iteratedDeriv_eq β, iteratedDeriv_const_mul_field,
    norm_mul, mul_assoc]
  exact mul_le_mul (by split_ifs <;> [exact le_max_left _ _; exact le_max_right _ _])
    (by simpa using hb ξ hξne) (norm_nonneg _) (le_trans (norm_nonneg _) (le_max_left _ _))

/-- Piecewise sign-branch combination preserves `IsSmoothSymbol1D m`. -/
lemma IsSmoothSymbol1D.signBranch {m : ℝ} {aPos aNeg : X → ℝ → ℂ}
    (hPos : IsSmoothSymbol1D m aPos) (hNeg : IsSmoothSymbol1D m aNeg) :
    IsSmoothSymbol1D m (fun x ξ ↦ if 0 < ξ then aPos x ξ else aNeg x ξ) := fun x ↦ by
  have hloc : ∀ ξ : ℝ, ξ ≠ 0 → (fun t ↦ if 0 < t then aPos x t else aNeg x t) =ᶠ[𝓝 ξ]
      if 0 < ξ then aPos x else aNeg x := fun ξ hξ ↦ by
    rcases lt_or_gt_of_ne hξ with hlt | hgt
    · exact eventually_of_mem (Iio_mem_nhds hlt) fun t (ht : t < 0) ↦ by
        simp [not_lt.mpr ht.le, not_lt.mpr hlt.le]
    · exact eventually_of_mem (Ioi_mem_nhds hgt) fun t (ht : 0 < t) ↦ by simp [ht, hgt]
  refine ⟨fun ξ hξ ↦ ContDiffAt.congr_of_eventuallyEq (by
      split_ifs <;> [exact (hPos x).1 ξ hξ; exact (hNeg x).1 ξ hξ])
      (hloc ξ (abs_pos.mp (lt_of_lt_of_le zero_lt_one hξ))), fun β ↦ ?_⟩
  obtain ⟨C₁, hC₁, h₁⟩ := (hPos x).2 β; obtain ⟨C₂, _, h₂⟩ := (hNeg x).2 β
  refine ⟨max C₁ C₂, le_trans hC₁ (le_max_left _ _), fun ξ hξ ↦ ?_⟩
  rw [(hloc ξ (abs_pos.mp (lt_of_lt_of_le zero_lt_one hξ))).iteratedDeriv_eq β]; split_ifs
  · exact (h₁ ξ hξ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · exact (h₂ ξ hξ).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

private lemma contDiffAt_deriv_of_contDiffAt {f : ℝ → ℂ} {x : ℝ} (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (deriv f) x :=
  contDiffAt_infty.mpr fun n ↦ ((contDiffAt_infty.mp hf (n + 1)).fderiv_right (by simp)).clm_apply
    contDiffAt_const

private lemma iteratedDeriv_comp_mul_left_real {f : ℝ → ℂ} {c ξ : ℝ} (β : ℕ)
    (hf : ContDiffAt ℝ ∞ f (c * ξ)) :
    iteratedDeriv β (fun t : ℝ ↦ f (c * t)) ξ = ((c ^ β : ℝ) : ℂ) * iteratedDeriv β f (c * ξ) := by
  induction β generalizing f with
  | zero => simp
  | succ k ih =>
    have hloc : deriv (fun t : ℝ ↦ f (c * t)) =ᶠ[𝓝 ξ] fun t : ℝ ↦ (c : ℂ) * deriv f (c * t) := by
      have hdiff : ∀ᶠ y in 𝓝 (c * ξ), DifferentiableAt ℝ f y :=
        ((hf.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)).mono fun _ hy ↦
          hy.differentiableAt one_ne_zero
      filter_upwards [(continuous_const.mul continuous_id).continuousAt.eventually hdiff] with y hy
      have hlin : HasDerivAt (fun t : ℝ ↦ c * t) c y := by simpa using (hasDerivAt_id y).const_mul c
      have hcomp : HasDerivAt (fun t : ℝ ↦ f (c * t)) (c • deriv f (c * y)) y :=
        hy.hasDerivAt.scomp y hlin
      rw [hcomp.deriv, Complex.real_smul]
    rw [iteratedDeriv_succ', hloc.iteratedDeriv_eq k, iteratedDeriv_const_mul_field,
      ih (contDiffAt_deriv_of_contDiffAt hf), iteratedDeriv_succ', pow_succ', Complex.ofReal_mul,
      mul_assoc]

/-- Frequency dilation $\xi \mapsto a(x, c(x)\xi)$ preserves `IsSmoothSymbol1D m` when
$a(x, \cdot)$ is $C^\infty$ on $\mathbb{R} \setminus \{0\}$ and $c(x) \neq 0$. -/
theorem IsSmoothSymbol1D.comp_mul_left {m : ℝ} {a : X → ℝ → ℂ} {c : X → ℝ}
    (ha : IsSmoothSymbol1D m a) (hc : ∀ x, c x ≠ 0)
    (hsmooth : ∀ x ξ, ξ ≠ 0 → ContDiffAt ℝ ∞ (a x) ξ) :
    IsSmoothSymbol1D m (fun x ξ ↦ a x (c x * ξ)) := fun x ↦ by
  have hcpos : 0 < |c x| := abs_pos.mpr (hc x)
  refine ⟨fun ξ hξ ↦ (hsmooth x (c x * ξ) (mul_ne_zero (hc x)
      (abs_pos.mp (lt_of_lt_of_le zero_lt_one hξ)))).comp ξ
      (contDiffAt_const.mul contDiffAt_id), fun β ↦ ?_⟩
  obtain ⟨C, hC, hb⟩ := (ha x).2 β
  let K : Set ℝ := Icc (-(|c x|⁻¹)) (|c x|⁻¹) ∩ {ξ : ℝ | 1 ≤ |ξ|}
  have hcont : ContinuousOn (fun ξ : ℝ ↦ ‖iteratedDeriv β (a x) (c x * ξ)‖) K :=
    continuous_norm.comp_continuousOn fun ξ hξ ↦ by
      have hcdβ : ∀ n : ℕ, ContDiffAt ℝ ∞ (iteratedDeriv n (a x)) (c x * ξ) := fun n ↦ by
        induction n with
        | zero =>
          exact hsmooth x _ (mul_ne_zero (hc x) (abs_pos.mp (lt_of_lt_of_le zero_lt_one hξ.2)))
        | succ k ih => rw [iteratedDeriv_succ]; exact contDiffAt_deriv_of_contDiffAt ih
      exact ((hcdβ β).continuousAt.comp
        (continuous_const.mul continuous_id).continuousAt).continuousWithinAt
  obtain ⟨M, hM⟩ := (isCompact_Icc.inter_right (isClosed_le continuous_const continuous_abs)
    ).exists_bound_of_continuousOn hcont
  let M' : ℝ := max M 0 * max 1 (|c x| ^ (m - β))
  refine ⟨max (C * |c x| ^ m) (|c x| ^ β * M'), le_trans (by positivity) (le_max_left _ _),
    fun ξ hξ ↦ ?_⟩
  have hξpos : 0 < |ξ| := lt_of_lt_of_le zero_lt_one hξ
  rw [iteratedDeriv_comp_mul_left_real β
      (hsmooth x (c x * ξ) (mul_ne_zero (hc x) (abs_pos.mp hξpos))),
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_pow]
  by_cases hbig : 1 ≤ |c x * ξ|
  · have h1 := mul_le_mul_of_nonneg_left (hb (c x * ξ) hbig) (pow_nonneg (abs_nonneg (c x)) β)
    rw [abs_mul, Real.mul_rpow hcpos.le hξpos.le] at h1
    have hpow : |c x| ^ β * |c x| ^ (m - β) = |c x| ^ m := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hcpos]; congr 1; ring
    exact h1.trans (by
      rw [show |c x| ^ β * (C * (|c x| ^ (m - β) * |ξ| ^ (m - β))) =
        C * |c x| ^ m * |ξ| ^ (m - β) by rw [← hpow]; ring]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have hξle : |ξ| ≤ |c x|⁻¹ := ((le_div_iff₀' hcpos).mpr
      (by rw [← abs_mul]; exact (not_le.mp hbig).le)).trans_eq (one_div _)
    have hKm : ‖iteratedDeriv β (a x) (c x * ξ)‖ ≤ max M 0 :=
      (le_abs_self _).trans
        ((Real.norm_eq_abs _ ▸ hM ξ ⟨abs_le.mp hξle, hξ⟩).trans (le_max_left _ _))
    have h1le : 1 ≤ max 1 (|c x| ^ (m - β)) * |ξ| ^ (m - β) := by
      by_cases hexp : 0 ≤ m - β
      · nlinarith [Real.one_le_rpow hξ hexp, le_max_left (1 : ℝ) (|c x| ^ (m - β))]
      · have hinv : |c x| ^ (m - β) * (|c x|⁻¹) ^ (m - β) = 1 := by
          rw [← Real.mul_rpow hcpos.le (inv_nonneg.mpr hcpos.le), mul_inv_cancel₀ hcpos.ne',
            Real.one_rpow]
        have hprod : 1 ≤ |c x| ^ (m - β) * |ξ| ^ (m - β) := hinv ▸ mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hξpos hξle (le_of_not_ge hexp)) (by positivity)
        exact hprod.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    have h2 : ‖iteratedDeriv β (a x) (c x * ξ)‖ ≤ M' * |ξ| ^ (m - β) := by
      nlinarith [le_max_right M 0]
    exact (mul_le_mul_of_nonneg_left h2 (pow_nonneg (abs_nonneg _) β)).trans (by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-- Integer powers $\xi^k$ ($k \in \mathbb{Z}$) are smooth 1D symbols of order $k$. -/
theorem isSmoothSymbol1D_zpow (k : ℤ) :
    IsSmoothSymbol1D (k : ℝ) (fun (_ : X) (ξ : ℝ) ↦ (ξ : ℂ) ^ k) :=
  isSmoothSymbol1D_of_isHomogeneous1D fun _ ξ _ t ht ↦ by
    push_cast; rw [mul_zpow, Real.rpow_intCast, Complex.ofReal_zpow]

/-- Natural powers $\xi^k$ ($k \in \mathbb{N}$) are smooth 1D symbols of order $k$. -/
theorem isSmoothSymbol1D_pow (k : ℕ) :
    IsSmoothSymbol1D (k : ℝ) (fun (_ : X) (ξ : ℝ) ↦ (ξ : ℂ) ^ k) := by
  simpa using isSmoothSymbol1D_zpow (X := X) (k : ℤ)
end OneDimSymbols

section Polyhomogeneous1D
variable {X : Type*}
/-- One-step smooth polyhomogeneous expansion of order $m \in \mathbb{R}$: each `terms j x` is
positively homogeneous of degree $m - j$ and every remainder is in `IsSmoothSymbol1D (m - N)`. -/
def HasPolyhomogeneousExpansion (m : ℝ) (a : X → ℝ → ℂ) (terms : ℕ → X → ℝ → ℂ) : Prop :=
  (∀ j : ℕ, ∀ x : X, IsHomogeneous1D (m - j) (terms j x)) ∧
    ∀ N : ℕ, IsSmoothSymbol1D (m - N) (fun x ξ ↦ a x ξ - ∑ j ∈ Finset.range N, terms j x ξ)

lemma hasPolyhomogeneousExpansion_def (m : ℝ) (a : X → ℝ → ℂ) (terms : ℕ → X → ℝ → ℂ) :
    HasPolyhomogeneousExpansion m a terms =
      ((∀ j : ℕ, ∀ x, IsHomogeneous1D (m - j) (terms j x)) ∧ ∀ N : ℕ,
        IsSmoothSymbol1D (m - N) (fun x ξ ↦ a x ξ - ∑ j ∈ Finset.range N, terms j x ξ)) := rfl

@[simp, grind =] lemma hasPolyhomogeneousExpansion_iff {m : ℝ} {a : X → ℝ → ℂ}
    {terms : ℕ → X → ℝ → ℂ} : HasPolyhomogeneousExpansion m a terms ↔
      (∀ j : ℕ, ∀ x, IsHomogeneous1D (m - j) (terms j x)) ∧ ∀ N : ℕ,
        IsSmoothSymbol1D (m - N) (fun x ξ ↦ a x ξ - ∑ j ∈ Finset.range N, terms j x ξ) := Iff.rfl

/-- A 1D polyhomogeneous symbol of order $m \in \mathbb{R}$, i.e., $a \in S^m_{\mathrm{phg}}$. -/
def IsPolyhomogeneous1D (m : ℝ) (a : X → ℝ → ℂ) : Prop :=
  ∃ terms : ℕ → X → ℝ → ℂ, HasPolyhomogeneousExpansion m a terms

lemma isPolyhomogeneous1D_def (m : ℝ) (a : X → ℝ → ℂ) : IsPolyhomogeneous1D m a =
    ∃ terms : ℕ → X → ℝ → ℂ, HasPolyhomogeneousExpansion m a terms := rfl

@[simp, grind =] lemma isPolyhomogeneous1D_iff {m : ℝ} {a : X → ℝ → ℂ} : IsPolyhomogeneous1D m a ↔
    ∃ terms : ℕ → X → ℝ → ℂ, HasPolyhomogeneousExpansion m a terms := Iff.rfl

lemma HasPolyhomogeneousExpansion.to_isSmoothSymbol1D {m : ℝ} {a : X → ℝ → ℂ}
    {terms : ℕ → X → ℝ → ℂ} (h : HasPolyhomogeneousExpansion m a terms) : IsSmoothSymbol1D m a := by
  simpa using h.2 0

lemma IsPolyhomogeneous1D.to_isSmoothSymbol1D {m : ℝ} {a : X → ℝ → ℂ}
    (h : IsPolyhomogeneous1D m a) : IsSmoothSymbol1D m a := h.choose_spec.to_isSmoothSymbol1D

lemma HasPolyhomogeneousExpansion.to_isSymbolOrder1D {m : ℝ} {a : X → ℝ → ℂ}
    {terms : ℕ → X → ℝ → ℂ} (h : HasPolyhomogeneousExpansion m a terms) : IsSymbolOrder1D m a :=
  h.to_isSmoothSymbol1D.to_isSymbolOrder1D

lemma IsPolyhomogeneous1D.to_isSymbolOrder1D {m : ℝ} {a : X → ℝ → ℂ} (h : IsPolyhomogeneous1D m a) :
    IsSymbolOrder1D m a := h.to_isSmoothSymbol1D.to_isSymbolOrder1D

lemma HasPolyhomogeneousExpansion.zero (m : ℝ) :
    HasPolyhomogeneousExpansion m (0 : X → ℝ → ℂ) (0 : ℕ → X → ℝ → ℂ) :=
  ⟨fun _ _ ↦ isHomogeneous1D_zero _, fun N ↦
    (isSmoothSymbol1D_zero (m - N)).congr fun _ _ ↦ by simp⟩

lemma IsPolyhomogeneous1D.zero (m : ℝ) : IsPolyhomogeneous1D m (0 : X → ℝ → ℂ) :=
  ⟨0, HasPolyhomogeneousExpansion.zero m⟩

lemma HasPolyhomogeneousExpansion.congr_ne_zero {m : ℝ} {a b : X → ℝ → ℂ} {terms : ℕ → X → ℝ → ℂ}
    (ha : HasPolyhomogeneousExpansion m a terms) (h : ∀ x ξ, ξ ≠ 0 → a x ξ = b x ξ) :
    HasPolyhomogeneousExpansion m b terms :=
  ⟨ha.1, fun N ↦ (ha.2 N).congr_ne_zero fun x ξ hξ ↦ by rw [h x ξ hξ]⟩

lemma HasPolyhomogeneousExpansion.congr {m : ℝ} {a b : X → ℝ → ℂ} {terms : ℕ → X → ℝ → ℂ}
    (ha : HasPolyhomogeneousExpansion m a terms) (h : ∀ x ξ, a x ξ = b x ξ) :
    HasPolyhomogeneousExpansion m b terms := ha.congr_ne_zero fun x ξ _ ↦ h x ξ

/-- Pullback of a polyhomogeneous expansion along a parameter map $f : Y \to X$. -/
lemma HasPolyhomogeneousExpansion.pullback {Y : Type*} {m : ℝ} {a : X → ℝ → ℂ}
    {terms : ℕ → X → ℝ → ℂ} (ha : HasPolyhomogeneousExpansion m a terms) (f : Y → X) :
    HasPolyhomogeneousExpansion m (fun y ξ ↦ a (f y) ξ) (fun j y ξ ↦ terms j (f y) ξ) :=
  ⟨fun j y ↦ ha.1 j (f y), fun N y ↦ ha.2 N (f y)⟩

/-- Pullback of `IsPolyhomogeneous1D` along a parameter map $f : Y \to X$. -/
lemma IsPolyhomogeneous1D.pullback {Y : Type*} {m : ℝ} {a : X → ℝ → ℂ}
    (ha : IsPolyhomogeneous1D m a) (f : Y → X) :
    IsPolyhomogeneous1D m (fun y ξ ↦ a (f y) ξ) :=
  ⟨_, ha.choose_spec.pullback f⟩

/-- A positively homogeneous function of degree $d$ bounded by $C |\xi|^{d'}$ ($d' < d$) on
$|\xi| \ge 1$ vanishes on $\mathbb{R} \setminus \{0\}$. -/
theorem eq_zero_of_isHomogeneous1D_of_bound_lt {d d' : ℝ} (hdt : d' < d) {f : ℝ → ℂ}
    (hf : IsHomogeneous1D d f) {C : ℝ} (hb : ∀ ξ : ℝ, 1 ≤ |ξ| → ‖f ξ‖ ≤ C * |ξ| ^ d')
    {ξ : ℝ} (hξ : ξ ≠ 0) : f ξ = 0 := by
  rw [← norm_le_zero_iff]; have hξpos : 0 < |ξ| := abs_pos.mpr hξ
  refine ge_of_tendsto (by simpa [neg_sub] using
    (tendsto_rpow_neg_atTop (sub_pos.mpr hdt)).const_mul (C * |ξ| ^ d')) ?_
  filter_upwards [eventually_ge_atTop (1 / |ξ|), eventually_gt_atTop (0 : ℝ)] with t ht htp
  have h1 := hb (t * ξ) (by rw [abs_mul, abs_of_pos htp, ← div_le_iff₀ hξpos]; exact ht)
  rw [hf ξ hξ t htp, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
    (Real.rpow_nonneg htp.le d), abs_mul, abs_of_pos htp, Real.mul_rpow htp.le hξpos.le] at h1
  exact le_of_mul_le_mul_left (h1.trans_eq (by rw [Real.rpow_sub htp]; field_simp))
    (Real.rpow_pos_of_pos htp d)

/-- Uniqueness of polyhomogeneous asymptotic terms at every nonzero frequency $\xi \neq 0$. -/
theorem HasPolyhomogeneousExpansion.unique_terms {m : ℝ} {a : X → ℝ → ℂ}
    {terms₁ terms₂ : ℕ → X → ℝ → ℂ} (h₁ : HasPolyhomogeneousExpansion m a terms₁)
    (h₂ : HasPolyhomogeneousExpansion m a terms₂) (j : ℕ) (x : X) {ξ : ℝ} (hξ : ξ ≠ 0) :
    terms₁ j x ξ = terms₂ j x ξ := by
  suffices ∀ n y η, η ≠ 0 → terms₁ n y η = terms₂ n y η from this j x ξ hξ
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro y η hη
    obtain ⟨C, _, hb⟩ := ((h₁.2 (n + 1)).to_isSymbolOrder1D.sub (h₂.2 (n + 1)).to_isSymbolOrder1D) y
    refine (sub_eq_zero.mp (eq_zero_of_isHomogeneous1D_of_bound_lt (d := m - n)
      (d' := m - (n + 1 : ℕ)) (by push_cast; linarith) ((h₂.1 n y).sub (h₁.1 n y)) (C := C)
      (fun ζ hζ ↦ ?_) hη)).symm
    have hprev : ∑ i ∈ Finset.range n, terms₁ i y ζ = ∑ i ∈ Finset.range n, terms₂ i y ζ :=
      Finset.sum_congr rfl fun i hi ↦
        ih i (Finset.mem_range.mp hi) y ζ (abs_pos.mp (lt_of_lt_of_le zero_lt_one hζ))
    simpa only [show (a y ζ - ∑ i ∈ Finset.range (n + 1), terms₁ i y ζ) -
        (a y ζ - ∑ i ∈ Finset.range (n + 1), terms₂ i y ζ) = terms₂ n y ζ - terms₁ n y ζ by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, hprev]; ring] using hb ζ hζ

/-- Asymptotic limit $t^{-m} a(x, t\xi) \to \mathrm{terms}_0(x, \xi)$ as $t \to +\infty$. -/
theorem HasPolyhomogeneousExpansion.tendsto_principalSymbol {m : ℝ} {a : X → ℝ → ℂ}
    {terms : ℕ → X → ℝ → ℂ} (h : HasPolyhomogeneousExpansion m a terms) (x : X) {ξ : ℝ}
    (hξ : ξ ≠ 0) :
    Tendsto (fun t : ℝ ↦ ((t ^ (-m) : ℝ) : ℂ) * a x (t * ξ)) atTop (𝓝 (terms 0 x ξ)) := by
  obtain ⟨C, _, hb⟩ := (h.2 1).to_isSymbolOrder1D x; have hξpos : 0 < |ξ| := abs_pos.mpr hξ
  rw [Metric.tendsto_nhds]; intro ε hε
  have hlim : Tendsto (fun t : ℝ ↦ C * |ξ| ^ (m - 1) * t ^ (-1 : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop zero_lt_one).const_mul (C * |ξ| ^ (m - 1))
  filter_upwards [(tendsto_order.mp hlim).2 ε hε, eventually_ge_atTop (1 / |ξ|),
    eventually_gt_atTop (0 : ℝ)] with t ht htl htp
  rw [dist_eq_norm, show ((t ^ (-m) : ℝ) : ℂ) * a x (t * ξ) - terms 0 x ξ =
      ((t ^ (-m) : ℝ) : ℂ) * (a x (t * ξ) - terms 0 x (t * ξ)) by
    rw [show terms 0 x (t * ξ) = ((t ^ m : ℝ) : ℂ) * terms 0 x ξ by simpa using h.1 0 x ξ hξ t htp,
      mul_sub, ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add htp, neg_add_cancel,
      Real.rpow_zero, Complex.ofReal_one, one_mul], norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg htp.le (-m))]
  have hrem : ‖a x (t * ξ) - terms 0 x (t * ξ)‖ ≤ C * |t * ξ| ^ (m - 1) := by
    simpa using hb (t * ξ) (by rw [abs_mul, abs_of_pos htp, ← div_le_iff₀ hξpos]; exact htl)
  refine (mul_le_mul_of_nonneg_left hrem (Real.rpow_nonneg htp.le (-m))).trans_lt ?_
  rw [abs_mul, abs_of_pos htp, Real.mul_rpow htp.le hξpos.le]
  have hpow : t ^ (-m) * t ^ (m - 1) = t ^ (-1 : ℝ) := by rw [← Real.rpow_add htp]; congr 1; ring
  exact (by rw [← hpow]; ring : t ^ (-m) * (C * (t ^ (m - 1) * |ξ| ^ (m - 1))) =
    C * |ξ| ^ (m - 1) * t ^ (-1 : ℝ)).trans_lt ht

/-- Canonical principal symbol $\sigma_m(a)(x, \xi) = \lim_{t \to +\infty} t^{-m} a(x, t\xi)$. -/
noncomputable def principalSymbol (m : ℝ) (a : X → ℝ → ℂ) (x : X) (ξ : ℝ) : ℂ :=
  limUnder atTop (fun t : ℝ ↦ ((t ^ (-m) : ℝ) : ℂ) * a x (t * ξ))

lemma principalSymbol_def (m : ℝ) (a : X → ℝ → ℂ) (x : X) (ξ : ℝ) :
    principalSymbol m a x ξ = limUnder atTop (fun t : ℝ ↦ ((t ^ (-m) : ℝ) : ℂ) * a x (t * ξ)) := rfl

/-- `principalSymbol m a x ξ` equals `terms 0 x ξ` for any expansion `terms` at $\xi \neq 0$. -/
theorem HasPolyhomogeneousExpansion.principalSymbol_eq_of_expansion {m : ℝ} {a : X → ℝ → ℂ}
    {terms : ℕ → X → ℝ → ℂ} (h : HasPolyhomogeneousExpansion m a terms) (x : X) {ξ : ℝ}
    (hξ : ξ ≠ 0) : principalSymbol m a x ξ = terms 0 x ξ :=
  (h.tendsto_principalSymbol x hξ).limUnder_eq

lemma IsPolyhomogeneous1D.isHomogeneous1D_principalSymbol {m : ℝ} {a : X → ℝ → ℂ}
    (ha : IsPolyhomogeneous1D m a) (x : X) : IsHomogeneous1D m (principalSymbol m a x) := by
  obtain ⟨_, hterms⟩ := ha; intro ξ hξ t ht
  rw [hterms.principalSymbol_eq_of_expansion x (mul_ne_zero ht.ne' hξ),
    hterms.principalSymbol_eq_of_expansion x hξ]; simpa using hterms.1 0 x ξ hξ t ht

/-- Addition of polyhomogeneous expansions of order $m$. -/
theorem HasPolyhomogeneousExpansion.add {m : ℝ} {a b : X → ℝ → ℂ}
    {terms₁ terms₂ : ℕ → X → ℝ → ℂ} (ha : HasPolyhomogeneousExpansion m a terms₁)
    (hb : HasPolyhomogeneousExpansion m b terms₂) :
    HasPolyhomogeneousExpansion m (fun x ξ ↦ a x ξ + b x ξ)
      (fun j x ξ ↦ terms₁ j x ξ + terms₂ j x ξ) :=
  ⟨fun j x ↦ (ha.1 j x).add (hb.1 j x), fun N ↦ by
    simpa only [Finset.sum_add_distrib, add_sub_add_comm] using (ha.2 N).add (hb.2 N)⟩

/-- Negation of a polyhomogeneous expansion of order $m$. -/
theorem HasPolyhomogeneousExpansion.neg {m : ℝ} {a : X → ℝ → ℂ} {terms : ℕ → X → ℝ → ℂ}
    (ha : HasPolyhomogeneousExpansion m a terms) :
    HasPolyhomogeneousExpansion m (fun x ξ ↦ -a x ξ) (fun j x ξ ↦ -terms j x ξ) :=
  ⟨fun j x ↦ (ha.1 j x).neg, fun N ↦ by
    simpa only [Finset.sum_neg_distrib, neg_sub_neg, sub_eq_add_neg, neg_add, neg_neg] using
      (ha.2 N).neg⟩

/-- Subtraction of polyhomogeneous expansions of order $m$. -/
theorem HasPolyhomogeneousExpansion.sub {m : ℝ} {a b : X → ℝ → ℂ}
    {terms₁ terms₂ : ℕ → X → ℝ → ℂ} (ha : HasPolyhomogeneousExpansion m a terms₁)
    (hb : HasPolyhomogeneousExpansion m b terms₂) :
    HasPolyhomogeneousExpansion m (fun x ξ ↦ a x ξ - b x ξ)
      (fun j x ξ ↦ terms₁ j x ξ - terms₂ j x ξ) := by
  simpa only [sub_eq_add_neg] using ha.add hb.neg

/-- Scalar multiplication of a polyhomogeneous expansion by an $X$-dependent coefficient. -/
theorem HasPolyhomogeneousExpansion.smul {m : ℝ} {a : X → ℝ → ℂ} {terms : ℕ → X → ℝ → ℂ}
    (ha : HasPolyhomogeneousExpansion m a terms) (c : X → ℂ) :
    HasPolyhomogeneousExpansion m (fun x ξ ↦ c x * a x ξ) (fun j x ξ ↦ c x * terms j x ξ) :=
  ⟨fun j x ↦ (ha.1 j x).const_mul (c x), fun N ↦ by
    simpa only [← Finset.mul_sum, ← mul_sub] using (ha.2 N).smul_left c⟩

/-- Cauchy-product multiplication of polyhomogeneous expansions. -/
theorem HasPolyhomogeneousExpansion.mul {m₁ m₂ : ℝ} {a b : X → ℝ → ℂ}
    {terms₁ terms₂ : ℕ → X → ℝ → ℂ} (ha : HasPolyhomogeneousExpansion m₁ a terms₁)
    (hb : HasPolyhomogeneousExpansion m₂ b terms₂) :
    HasPolyhomogeneousExpansion (m₁ + m₂) (fun x ξ ↦ a x ξ * b x ξ)
      (fun k x ξ ↦ ∑ i ∈ Finset.range (k + 1), terms₁ i x ξ * terms₂ (k - i) x ξ) := by
  refine ⟨fun k x ↦ isHomogeneous1D_sum (Finset.range (k + 1)) fun i hi ↦ ?_, fun N ↦ ?_⟩
  · rw [show m₁ + m₂ - k = (m₁ - i) + (m₂ - (k - i : ℕ)) by
      rw [Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]; ring]
    exact (ha.1 i x).mul (hb.1 (k - i) x)
  · have hswap : ∀ x ξ, ∑ k ∈ Finset.range N, ∑ i ∈ Finset.range (k + 1),
        terms₁ i x ξ * terms₂ (k - i) x ξ =
        ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N - i), terms₁ i x ξ * terms₂ j x ξ := by
      intro x ξ; induction N with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ]
        have hcongr : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (n + 1 - i),
              terms₁ i x ξ * terms₂ j x ξ =
            ∑ i ∈ Finset.range n,
              ((∑ j ∈ Finset.range (n - i), terms₁ i x ξ * terms₂ j x ξ) +
                terms₁ i x ξ * terms₂ (n - i) x ξ) :=
          Finset.sum_congr rfl fun i hi ↦ by
            rw [show n + 1 - i = (n - i) + 1 by have := Finset.mem_range.mp hi; omega,
              Finset.sum_range_succ]
        rw [hcongr, Finset.sum_add_distrib]
        simp only [Nat.sub_self, Nat.add_sub_cancel_left, Finset.range_one, Finset.sum_singleton]
        ring
    simp_rw [show ∀ x ξ, a x ξ * b x ξ - ∑ k ∈ Finset.range N,
          ∑ i ∈ Finset.range (k + 1), terms₁ i x ξ * terms₂ (k - i) x ξ =
        (a x ξ - ∑ i ∈ Finset.range N, terms₁ i x ξ) * b x ξ + ∑ i ∈ Finset.range N,
          terms₁ i x ξ * (b x ξ - ∑ j ∈ Finset.range (N - i), terms₂ j x ξ) from fun x ξ ↦ by
      rw [hswap]; simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      ring]
    refine (by convert (ha.2 N).mul hb.to_isSmoothSymbol1D using 1; ring :
        IsSmoothSymbol1D _ _).add
      (isSmoothSymbol1D_sum (Finset.range N) fun i hi ↦ ?_)
    convert (isSmoothSymbol1D_of_isHomogeneous1D (ha.1 i)).mul (hb.2 (N - i)) using 1
    rw [Nat.cast_sub (le_of_lt (Finset.mem_range.mp hi))]; ring

/-- Closure of `IsPolyhomogeneous1D` under addition. -/
theorem IsPolyhomogeneous1D.add {m : ℝ} {a b : X → ℝ → ℂ} (ha : IsPolyhomogeneous1D m a)
    (hb : IsPolyhomogeneous1D m b) : IsPolyhomogeneous1D m (fun x ξ ↦ a x ξ + b x ξ) :=
  ⟨_, ha.choose_spec.add hb.choose_spec⟩

/-- Closure of `IsPolyhomogeneous1D` under subtraction. -/
theorem IsPolyhomogeneous1D.sub {m : ℝ} {a b : X → ℝ → ℂ} (ha : IsPolyhomogeneous1D m a)
    (hb : IsPolyhomogeneous1D m b) : IsPolyhomogeneous1D m (fun x ξ ↦ a x ξ - b x ξ) :=
  ⟨_, ha.choose_spec.sub hb.choose_spec⟩

/-- Closure of `IsPolyhomogeneous1D` under negation. -/
theorem IsPolyhomogeneous1D.neg {m : ℝ} {a : X → ℝ → ℂ} (ha : IsPolyhomogeneous1D m a) :
    IsPolyhomogeneous1D m (fun x ξ ↦ -a x ξ) := ⟨_, ha.choose_spec.neg⟩

/-- Closure of `IsPolyhomogeneous1D` under multiplication by an $X$-dependent coefficient. -/
theorem IsPolyhomogeneous1D.smul {m : ℝ} {a : X → ℝ → ℂ} (ha : IsPolyhomogeneous1D m a)
    (c : X → ℂ) : IsPolyhomogeneous1D m (fun x ξ ↦ c x * a x ξ) := ⟨_, ha.choose_spec.smul c⟩

/-- Closure of `IsPolyhomogeneous1D` under pointwise multiplication. -/
theorem IsPolyhomogeneous1D.mul {m₁ m₂ : ℝ} {a b : X → ℝ → ℂ} (ha : IsPolyhomogeneous1D m₁ a)
    (hb : IsPolyhomogeneous1D m₂ b) : IsPolyhomogeneous1D (m₁ + m₂) (fun x ξ ↦ a x ξ * b x ξ) :=
  ⟨_, ha.choose_spec.mul hb.choose_spec⟩

/-- Multiplicativity of the principal symbol on polyhomogeneous symbols at every $\xi \neq 0$. -/
theorem principalSymbol_mul {m₁ m₂ : ℝ} {a b : X → ℝ → ℂ} (ha : IsPolyhomogeneous1D m₁ a)
    (hb : IsPolyhomogeneous1D m₂ b) (x : X) {ξ : ℝ} (hξ : ξ ≠ 0) :
    principalSymbol (m₁ + m₂) (fun y η ↦ a y η * b y η) x ξ =
      principalSymbol m₁ a x ξ * principalSymbol m₂ b x ξ := by
  rw [(ha.choose_spec.mul hb.choose_spec).principalSymbol_eq_of_expansion x hξ,
    ha.choose_spec.principalSymbol_eq_of_expansion x hξ,
    hb.choose_spec.principalSymbol_eq_of_expansion x hξ]; simp

/-- A finite sum $\sum_{k < K} h_k$ of homogeneous symbols of degrees $m - k$ is polyhomogeneous. -/
theorem HasPolyhomogeneousExpansion.of_finite_sum {m : ℝ} (K : ℕ) (h : ℕ → X → ℝ → ℂ)
    (hhom : ∀ k < K, ∀ x : X, IsHomogeneous1D (m - k) (h k x)) :
    HasPolyhomogeneousExpansion m (fun x ξ ↦ ∑ k ∈ Finset.range K, h k x ξ)
      (fun j x ξ ↦ if j < K then h j x ξ else 0) := by
  refine ⟨fun j x ↦ by by_cases hj : j < K <;> simp only [hj, ↓reduceIte]; exacts [hhom j hj x,
    isHomogeneous1D_zero _], fun N ↦ ?_⟩
  by_cases hNK : N ≤ K
  · refine (isSmoothSymbol1D_sum (Finset.Ico N K) fun k hk ↦
      (isSmoothSymbol1D_of_isHomogeneous1D (hhom k (Finset.mem_Ico.mp hk).2)).mono
        (by linarith [Nat.cast_le (α := ℝ).mpr (Finset.mem_Ico.mp hk).1])).congr fun x ξ ↦ ?_
    dsimp only
    rw [show ∑ j ∈ Finset.range N, (if j < K then h j x ξ else 0) =
        ∑ j ∈ Finset.range N, h j x ξ from
      Finset.sum_congr rfl fun j hj ↦ by simp [lt_of_lt_of_le (Finset.mem_range.mp hj) hNK],
      ← Finset.sum_range_add_sum_Ico (fun k ↦ h k x ξ) hNK, add_sub_cancel_left]
  · refine (isSmoothSymbol1D_zero (X := X) (m - N)).congr fun x ξ ↦ ?_
    dsimp only
    have hsplit := Finset.sum_range_add_sum_Ico (fun j ↦ if j < K then h j x ξ else 0)
      (le_of_not_ge hNK)
    have hhead : ∑ j ∈ Finset.range K, (if j < K then h j x ξ else 0) =
        ∑ j ∈ Finset.range K, h j x ξ :=
      Finset.sum_congr rfl fun j hj ↦ by simp [Finset.mem_range.mp hj]
    have htail : ∑ j ∈ Finset.Ico K N, (if j < K then h j x ξ else 0) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by simp [not_lt.mpr (Finset.mem_Ico.mp hj).1]
    rw [← hsplit, hhead, htail, add_zero, sub_self]; rfl

/-- Every positively homogeneous 1D function of degree $m$ has a one-term expansion. -/
theorem HasPolyhomogeneousExpansion.of_isHomogeneous1D {m : ℝ} {a : X → ℝ → ℂ}
    (ha : ∀ x, IsHomogeneous1D m (a x)) :
    HasPolyhomogeneousExpansion m a (fun j x ξ ↦ if j = 0 then a x ξ else 0) := by
  simpa [Nat.lt_one_iff] using HasPolyhomogeneousExpansion.of_finite_sum (X := X) (m := m) 1
    (fun _ ↦ a) (fun k hk x ↦ by obtain rfl : k = 0 := Nat.lt_one_iff.mp hk; simpa using ha x)

/-- Every positively homogeneous 1D function of degree $m$ is polyhomogeneous of order $m$. -/
theorem IsPolyhomogeneous1D.of_isHomogeneous1D {m : ℝ} {a : X → ℝ → ℂ}
    (ha : ∀ x, IsHomogeneous1D m (a x)) : IsPolyhomogeneous1D m a :=
  ⟨_, HasPolyhomogeneousExpansion.of_isHomogeneous1D ha⟩

/-- Embedding a polyhomogeneous expansion of order $m - k$ ($k \in \mathbb{N}$) into order $m$. -/
theorem HasPolyhomogeneousExpansion.of_nat_order_shift {m : ℝ} (k : ℕ) {a : X → ℝ → ℂ}
    {terms : ℕ → X → ℝ → ℂ} (ha : HasPolyhomogeneousExpansion (m - k) a terms) :
    HasPolyhomogeneousExpansion m a (fun j x ξ ↦ if k ≤ j then terms (j - k) x ξ else 0) := by
  refine ⟨fun j x ↦ ?_, fun N ↦ ?_⟩
  · by_cases hkj : k ≤ j <;> simp only [hkj, ↓reduceIte]
    · rw [show m - j = m - k - (j - k : ℕ) by rw [Nat.cast_sub hkj]; ring]; exact ha.1 (j - k) x
    · exact isHomogeneous1D_zero _
  · by_cases hNk : N ≤ k
    · exact (ha.to_isSmoothSymbol1D.mono (by linarith [Nat.cast_le (α := ℝ).mpr hNk])).congr
        fun x ξ ↦ by rw [Finset.sum_eq_zero fun j hj ↦ by
          simp [not_le.mpr (lt_of_lt_of_le (Finset.mem_range.mp hj) hNk)], sub_zero]
    · have hkN : k ≤ N := le_of_not_ge hNk
      refine (by convert ha.2 (N - k) using 1; rw [Nat.cast_sub hkN]; ring :
        IsSmoothSymbol1D (m - N) _).congr fun x ξ ↦ ?_
      dsimp only
      have hsplit := Finset.sum_range_add_sum_Ico
        (fun j ↦ if k ≤ j then terms (j - k) x ξ else 0) hkN
      have hhead : ∑ j ∈ Finset.range k, (if k ≤ j then terms (j - k) x ξ else 0) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by simp [not_le.mpr (Finset.mem_range.mp hj)]
      rw [← hsplit, hhead, zero_add, Finset.sum_Ico_eq_sum_range]; congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_; simp

/-- Embedding a polyhomogeneous symbol of order $m - k$ ($k \in \mathbb{N}$) into order $m$. -/
theorem IsPolyhomogeneous1D.of_nat_order_shift {m : ℝ} (k : ℕ) {a : X → ℝ → ℂ}
    (ha : IsPolyhomogeneous1D (m - k) a) : IsPolyhomogeneous1D m a :=
  ⟨_, ha.choose_spec.of_nat_order_shift k⟩

/-- Multiplying a polyhomogeneous expansion of order $m$ by $|\xi|^s$ shifts the order. -/
theorem HasPolyhomogeneousExpansion.shift_rpow_abs {m s : ℝ} {a : X → ℝ → ℂ}
    {terms : ℕ → X → ℝ → ℂ} (ha : HasPolyhomogeneousExpansion m a terms) :
    HasPolyhomogeneousExpansion (m + s) (fun x ξ ↦ ((|ξ| ^ s : ℝ) : ℂ) * a x ξ)
      (fun j x ξ ↦ ((|ξ| ^ s : ℝ) : ℂ) * terms j x ξ) := by
  have hmul := (HasPolyhomogeneousExpansion.of_isHomogeneous1D (X := X) (m := s)
    (fun _ ↦ isHomogeneous1D_rpow_abs s)).mul ha
  rwa [add_comm s m, show (fun k x ξ ↦ ∑ i ∈ Finset.range (k + 1),
      (if i = 0 then ((|ξ| ^ s : ℝ) : ℂ) else 0) * terms (k - i) x ξ) =
      fun k x ξ ↦ ((|ξ| ^ s : ℝ) : ℂ) * terms k x ξ by
    ext k x ξ; rw [Finset.sum_eq_single 0 (fun _ _ h ↦ by simp [h])
      (fun h ↦ absurd (Finset.mem_range.mpr (Nat.zero_lt_succ k)) h)]; simp] at hmul

/-- Multiplying a polyhomogeneous symbol of order $m$ by $|\xi|^s$ yields order $m + s$. -/
theorem IsPolyhomogeneous1D.shift_rpow_abs {m s : ℝ} {a : X → ℝ → ℂ}
    (ha : IsPolyhomogeneous1D m a) :
    IsPolyhomogeneous1D (m + s) (fun x ξ ↦ ((|ξ| ^ s : ℝ) : ℂ) * a x ξ) :=
  ⟨_, ha.choose_spec.shift_rpow_abs⟩

/-- Positive frequency dilation $\xi \mapsto a(x, c(x)\xi)$ ($c(x) > 0$) preserves expansions. -/
theorem HasPolyhomogeneousExpansion.comp_mul_left {m : ℝ} {a : X → ℝ → ℂ} {c : X → ℝ}
    {terms : ℕ → X → ℝ → ℂ} (ha : HasPolyhomogeneousExpansion m a terms) (hc : ∀ x, 0 < c x)
    (hsmooth : ∀ x ξ, ξ ≠ 0 → ContDiffAt ℝ ∞ (a x) ξ) :
    HasPolyhomogeneousExpansion m (fun x ξ ↦ a x (c x * ξ))
      (fun j x ξ ↦ ((c x ^ (m - j) : ℝ) : ℂ) * terms j x ξ) :=
  ⟨fun j x ↦ (ha.1 j x).const_mul _, fun N ↦ ((ha.2 N).comp_mul_left (fun x ↦ (hc x).ne')
    fun x ξ hξ ↦ (hsmooth x ξ hξ).sub (ContDiffAt.sum fun j _ ↦ (ha.1 j x).contDiffAt hξ)
    ).congr_ne_zero fun x ξ hξ ↦ by
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ ha.1 j x ξ hξ _ (hc x)⟩

/-- Sign-branch combination preserves polyhomogeneous expansions of order $m$. -/
theorem HasPolyhomogeneousExpansion.signBranch {m : ℝ} {aPos aNeg : X → ℝ → ℂ}
    {termsPos termsNeg : ℕ → X → ℝ → ℂ} (hPos : HasPolyhomogeneousExpansion m aPos termsPos)
    (hNeg : HasPolyhomogeneousExpansion m aNeg termsNeg) :
    HasPolyhomogeneousExpansion m (fun x ξ ↦ if 0 < ξ then aPos x ξ else aNeg x ξ)
      (fun j x ξ ↦ if 0 < ξ then termsPos j x ξ else termsNeg j x ξ) := by
  refine ⟨fun j x ξ hξ t ht ↦ ?_, fun N ↦ ((hPos.2 N).signBranch (hNeg.2 N)).congr fun x ξ ↦ by
    by_cases hgt : 0 < ξ <;> simp [hgt]⟩
  dsimp only; rcases lt_or_gt_of_ne hξ with hlt | hgt
  · simp only [not_lt.mpr (mul_neg_of_pos_of_neg ht hlt).le, not_lt.mpr hlt.le, ↓reduceIte]
    exact hNeg.1 j x ξ hξ t ht
  · simp only [mul_pos ht hgt, hgt, ↓reduceIte]; exact hPos.1 j x ξ hξ t ht
end Polyhomogeneous1D

section ConormalAndParityFolding
variable {X : Type*}
/-- Punctured 1D conormal bundle $N^*\{\phi = 0\} \setminus 0$. -/
def conormalBundle (ϕ : X → ℝ) : Set (X × ℝ) := {p | ϕ p.1 = 0 ∧ p.2 ≠ 0}

lemma conormalBundle_def (ϕ : X → ℝ) : conormalBundle ϕ = {p | ϕ p.1 = 0 ∧ p.2 ≠ 0} := rfl

@[simp, grind =] lemma mem_conormalBundle_iff {ϕ : X → ℝ} {p : X × ℝ} :
    p ∈ conormalBundle ϕ ↔ ϕ p.1 = 0 ∧ p.2 ≠ 0 := Iff.rfl

/-- Nonzero fiber scaling preserves membership in `conormalBundle`. -/
lemma smul_mem_conormalBundle_iff {ϕ : X → ℝ} {x : X} {ξ t : ℝ} (ht : t ≠ 0) :
    (x, t * ξ) ∈ conormalBundle ϕ ↔ (x, ξ) ∈ conormalBundle ϕ := by simp [ht]

/-- Two 1D frequencies $\xi_1, \xi_2 \in \mathbb{R}$ are antipodal if $\xi_1 = -\xi_2 \neq 0$. -/
def IsAntipodalPair (ξ₁ ξ₂ : ℝ) : Prop := ξ₁ = -ξ₂ ∧ ξ₁ ≠ 0

lemma isAntipodalPair_def (ξ₁ ξ₂ : ℝ) : IsAntipodalPair ξ₁ ξ₂ = (ξ₁ = -ξ₂ ∧ ξ₁ ≠ 0) := rfl

@[simp, grind =] lemma isAntipodalPair_iff {ξ₁ ξ₂ : ℝ} :
    IsAntipodalPair ξ₁ ξ₂ ↔ ξ₁ = -ξ₂ ∧ ξ₁ ≠ 0 := Iff.rfl

/-- Symmetry of `IsAntipodalPair`. -/
lemma IsAntipodalPair.symm {ξ₁ ξ₂ : ℝ} (h : IsAntipodalPair ξ₁ ξ₂) : IsAntipodalPair ξ₂ ξ₁ :=
  ⟨by linarith [h.1], fun h2 ↦ h.2 (by linarith [h.1, h2])⟩

/-- Conormal oscillatory kernel $e^{i \xi \phi(x)} a(x, \xi)$. -/
noncomputable def oscillatoryKernel (ϕ : X → ℝ) (a : X → ℝ → ℂ) (x : X) (ξ : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((ξ * ϕ x : ℝ) : ℂ)) * a x ξ

lemma oscillatoryKernel_def (ϕ : X → ℝ) (a : X → ℝ → ℂ) (x : X) (ξ : ℝ) :
    oscillatoryKernel ϕ a x ξ = Complex.exp (Complex.I * ((ξ * ϕ x : ℝ) : ℂ)) * a x ξ := rfl

@[simp, grind =] lemma norm_oscillatoryKernel (ϕ : X → ℝ) (a : X → ℝ → ℂ) (x : X) (ξ : ℝ) :
    ‖oscillatoryKernel ϕ a x ξ‖ = ‖a x ξ‖ := by
  rw [oscillatoryKernel_def, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Bilateral parity-folded symbol $a_{\mathrm{fold}}(x, \xi) = a_+(x, \xi)$ ($\xi > 0$) or
$a_-(x, -\xi)$ ($\xi \le 0$). -/
noncomputable def parityFoldSymbol (aPos aNeg : X → ℝ → ℂ) (x : X) (ξ : ℝ) : ℂ :=
  if 0 < ξ then aPos x ξ else aNeg x (-ξ)

lemma parityFoldSymbol_def (aPos aNeg : X → ℝ → ℂ) (x : X) (ξ : ℝ) :
    parityFoldSymbol aPos aNeg x ξ = if 0 < ξ then aPos x ξ else aNeg x (-ξ) := rfl

@[simp] lemma parityFoldSymbol_of_pos (aPos aNeg : X → ℝ → ℂ) (x : X) {ξ : ℝ} (hξ : 0 < ξ) :
    parityFoldSymbol aPos aNeg x ξ = aPos x ξ := by simp [parityFoldSymbol_def, hξ]

@[simp] lemma parityFoldSymbol_of_nonpos (aPos aNeg : X → ℝ → ℂ) (x : X) {ξ : ℝ} (hξ : ξ ≤ 0) :
    parityFoldSymbol aPos aNeg x ξ = aNeg x (-ξ) := by simp [parityFoldSymbol_def, not_lt.mpr hξ]

/-- Oscillatory parity folding theorem: folds two half-line oscillatory integrals into
$\mathbb{R}$. -/
theorem oscillatory_parity_fold (ϕ : X → ℝ) (aPos aNeg : X → ℝ → ℂ) (x : X)
    (hPos : IntegrableOn (fun ξ ↦ oscillatoryKernel ϕ aPos x ξ) (Ioi (0 : ℝ)))
    (hNeg : IntegrableOn (fun ξ ↦ oscillatoryKernel (fun y ↦ -ϕ y) aNeg x ξ) (Ioi (0 : ℝ))) :
    ∫ ξ in Ioi (0 : ℝ),
        (oscillatoryKernel ϕ aPos x ξ + oscillatoryKernel (fun y ↦ -ϕ y) aNeg x ξ) =
      ∫ ξ : ℝ, oscillatoryKernel ϕ (parityFoldSymbol aPos aNeg) x ξ := by
  have hIoi : EqOn (fun ξ ↦ oscillatoryKernel ϕ (parityFoldSymbol aPos aNeg) x ξ)
      (fun ξ ↦ oscillatoryKernel ϕ aPos x ξ) (Ioi (0 : ℝ)) := fun ξ hξ ↦ by
    simp [oscillatoryKernel_def, parityFoldSymbol_of_pos _ _ _ (mem_Ioi.mp hξ)]
  have hIic : EqOn (fun ξ ↦ oscillatoryKernel ϕ (parityFoldSymbol aPos aNeg) x ξ)
      (fun ξ ↦ oscillatoryKernel (fun y ↦ -ϕ y) aNeg x (-ξ)) (Iic (0 : ℝ)) := fun ξ hξ ↦ by
    simp only [oscillatoryKernel_def, parityFoldSymbol_of_nonpos _ _ _ (mem_Iic.mp hξ),
      neg_mul, mul_neg, neg_neg]
  have hIntNeg : IntegrableOn (fun ξ ↦ oscillatoryKernel ϕ (parityFoldSymbol aPos aNeg) x ξ)
      (Iic (0 : ℝ)) := by
    refine IntegrableOn.congr_fun ?_ hIic.symm measurableSet_Iic
    have hmap : Measure.map (Homeomorph.neg ℝ) (volume : Measure ℝ) = volume :=
      Measure.map_neg_eq_self (volume : Measure ℝ)
    rw [← hmap, (Homeomorph.neg ℝ).measurableEmbedding.integrableOn_map_iff,
      show (Homeomorph.neg ℝ) ⁻¹' Iic (0 : ℝ) = Ici (0 : ℝ) by ext ξ; simp,
      show ((fun ξ ↦ oscillatoryKernel (fun y ↦ -ϕ y) aNeg x (-ξ)) ∘ Homeomorph.neg ℝ) =
        fun ξ ↦ oscillatoryKernel (fun y ↦ -ϕ y) aNeg x ξ by ext ξ; simp]
    exact (integrableOn_congr_set_ae Ioi_ae_eq_Ici.symm).mpr hNeg
  rw [integral_add hPos hNeg, show ∫ ξ : ℝ, oscillatoryKernel ϕ (parityFoldSymbol aPos aNeg) x ξ =
      (∫ ξ in Iic (0 : ℝ), oscillatoryKernel ϕ (parityFoldSymbol aPos aNeg) x ξ) +
        ∫ ξ in Ioi (0 : ℝ), oscillatoryKernel ϕ (parityFoldSymbol aPos aNeg) x ξ by
    rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hIntNeg
      (hPos.congr_fun hIoi.symm measurableSet_Ioi), Iic_union_Ioi, Measure.restrict_univ],
    add_comm (∫ ξ in Iic (0 : ℝ), _)]
  exact congrArg₂ _ (setIntegral_congr_fun measurableSet_Ioi hIoi).symm
    (by rw [setIntegral_congr_fun measurableSet_Iic hIic, integral_comp_neg_Iic, neg_zero])

private lemma isHomogeneous1D_parityFold {d : ℝ} {fPos fNeg : ℝ → ℂ}
    (hPos : IsHomogeneous1D d fPos) (hNeg : IsHomogeneous1D d fNeg) :
    IsHomogeneous1D d (fun ξ ↦ if 0 < ξ then fPos ξ else fNeg (-ξ)) := fun ξ hξ t ht ↦ by
  dsimp only; rcases lt_or_gt_of_ne hξ with hlt | hgt
  · simp only [not_lt.mpr (mul_neg_of_pos_of_neg ht hlt).le, not_lt.mpr hlt.le, ↓reduceIte]
    rw [show -(t * ξ) = t * (-ξ) by ring]; exact hNeg (-ξ) (neg_ne_zero.mpr hξ) t ht
  · simp only [mul_pos ht hgt, hgt, ↓reduceIte]; exact hPos ξ hξ t ht

lemma IsSymbolOrder1D.parityFoldSymbol {m : ℝ} {aPos aNeg : X → ℝ → ℂ}
    (hPos : IsSymbolOrder1D m aPos) (hNeg : IsSymbolOrder1D m aNeg) :
    IsSymbolOrder1D m (Microlocal.parityFoldSymbol aPos aNeg) := fun x ↦
  let ⟨C₁, hC₁, h₁⟩ := hPos x; let ⟨C₂, _, h₂⟩ := hNeg x
  ⟨max C₁ C₂, le_trans hC₁ (le_max_left _ _), fun ξ hξ ↦ by
    by_cases hgt : 0 < ξ
    · rw [parityFoldSymbol_of_pos _ _ _ hgt]
      exact (h₁ ξ hξ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · rw [parityFoldSymbol_of_nonpos _ _ _ (not_lt.mp hgt)]
      simpa only [abs_neg] using (h₂ (-ξ) (by simpa only [abs_neg] using hξ)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩

lemma IsSmoothSymbol1D.parityFoldSymbol {m : ℝ} {aPos aNeg : X → ℝ → ℂ}
    (hPos : IsSmoothSymbol1D m aPos) (hNeg : IsSmoothSymbol1D m aNeg) :
    IsSmoothSymbol1D m (Microlocal.parityFoldSymbol aPos aNeg) :=
  (hPos.signBranch fun x ↦ ⟨fun ξ hξ ↦ ((hNeg x).1 (-ξ) (by simpa using hξ)).comp ξ
      contDiff_neg.contDiffAt, fun β ↦ let ⟨C, hC, hb⟩ := (hNeg x).2 β
      ⟨C, hC, fun ξ hξ ↦ by
        change ‖iteratedDeriv β (fun t ↦ aNeg x (-t)) ξ‖ ≤ _
        rw [iteratedDeriv_comp_neg, norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one,
          one_pow, one_mul]; simpa using hb (-ξ) (by simpa using hξ)⟩⟩).congr fun _ _ ↦ rfl

/-- `parityFoldSymbol` preserves polyhomogeneous expansions of order $m$. -/
theorem HasPolyhomogeneousExpansion.parityFoldSymbol {m : ℝ} {aPos aNeg : X → ℝ → ℂ}
    {termsPos termsNeg : ℕ → X → ℝ → ℂ} (hPos : HasPolyhomogeneousExpansion m aPos termsPos)
    (hNeg : HasPolyhomogeneousExpansion m aNeg termsNeg) :
    HasPolyhomogeneousExpansion m (Microlocal.parityFoldSymbol aPos aNeg)
      (fun j ↦ Microlocal.parityFoldSymbol (termsPos j) (termsNeg j)) :=
  ⟨fun j x ↦ isHomogeneous1D_parityFold (hPos.1 j x) (hNeg.1 j x), fun N ↦
    ((hPos.2 N).parityFoldSymbol (hNeg.2 N)).congr fun x ξ ↦ by
      by_cases hgt : 0 < ξ <;>
        simp [parityFoldSymbol_of_pos, parityFoldSymbol_of_nonpos, hgt, not_lt.mp]⟩

/-- `parityFoldSymbol` preserves `IsPolyhomogeneous1D m`. -/
theorem IsPolyhomogeneous1D.parityFoldSymbol {m : ℝ} {aPos aNeg : X → ℝ → ℂ}
    (hPos : IsPolyhomogeneous1D m aPos) (hNeg : IsPolyhomogeneous1D m aNeg) :
    IsPolyhomogeneous1D m (Microlocal.parityFoldSymbol aPos aNeg) :=
  ⟨_, hPos.choose_spec.parityFoldSymbol hNeg.choose_spec⟩
end ConormalAndParityFolding

section HyperbolicSaddleStationaryPhase
/-- The 2D hyperbolic-saddle oscillatory integral
$I_{\mathrm{hyp}}(f, g; \omega) = \iint_{\mathbb{R}^2} e^{i \omega u v} f(u) g(v)\,dv\,du$. -/
noncomputable def hyperbolicSaddleIntegral (f g : ℝ → ℂ) (w : ℝ) : ℂ :=
  ∫ u : ℝ, ∫ v : ℝ, Complex.exp (Complex.I * ((w * u * v : ℝ) : ℂ)) * f u * g v

lemma hyperbolicSaddleIntegral_def (f g : ℝ → ℂ) (w : ℝ) : hyperbolicSaddleIntegral f g w =
    ∫ u : ℝ, ∫ v : ℝ, Complex.exp (Complex.I * ((w * u * v : ℝ) : ℂ)) * f u * g v := rfl

/-- The $k$-th stationary-phase term
$\frac{2\pi}{|w|} \frac{i^k}{k!\,w^k} f^{(k)}(0) g^{(k)}(0)$. -/
noncomputable def hyperbolicSaddleTerm (k : ℕ) (f g : ℝ → ℂ) (w : ℝ) : ℂ :=
  (((2 * Real.pi / |w|) : ℝ) : ℂ) *
    ((Complex.I ^ k / ((k ! : ℂ) * (w : ℂ) ^ k)) * iteratedDeriv k f 0 * iteratedDeriv k g 0)

lemma hyperbolicSaddleTerm_def (k : ℕ) (f g : ℝ → ℂ) (w : ℝ) :
    hyperbolicSaddleTerm k f g w = (((2 * Real.pi / |w|) : ℝ) : ℂ) *
      ((Complex.I ^ k / ((k ! : ℂ) * (w : ℂ) ^ k)) * iteratedDeriv k f 0 * iteratedDeriv k g 0) :=
  rfl

@[simp] lemma hyperbolicSaddleTerm_zero (f g : ℝ → ℂ) (w : ℝ) :
    hyperbolicSaddleTerm 0 f g w = (((2 * Real.pi / |w|) : ℝ) : ℂ) * (f 0 * g 0) := by
  simp [hyperbolicSaddleTerm_def]

lemma isHomogeneous1D_hyperbolicSaddleTerm (k : ℕ) (f g : ℝ → ℂ) :
    IsHomogeneous1D ((-1 : ℝ) - k) (hyperbolicSaddleTerm k f g) := fun ξ hξ t ht ↦ by
  have : ((t ^ ((-1 : ℝ) - k) : ℝ) : ℂ) = ((t : ℂ)⁻¹ * ((t : ℂ) ^ k)⁻¹) := by
    rw [Real.rpow_sub ht, Real.rpow_neg_one, Real.rpow_natCast]; push_cast; ring
  rw [hyperbolicSaddleTerm_def, hyperbolicSaddleTerm_def, this, abs_mul, abs_of_pos ht]
  have := abs_ne_zero.mpr hξ; have := Complex.ofReal_ne_zero.mpr ht.ne'
  have := Complex.ofReal_ne_zero.mpr hξ
  have := Nat.cast_ne_zero (R := ℂ).mpr (Nat.factorial_ne_zero k)
  push_cast; rw [mul_pow]; field_simp

/-- Exact Fourier-transform representation of `hyperbolicSaddleIntegral` for $\omega \neq 0$. -/
theorem hyperbolicSaddleIntegral_eq_fourier_scale (f g : ℝ → ℂ) {w : ℝ} (hw : w ≠ 0) :
    hyperbolicSaddleIntegral f g w =
      (((2 * Real.pi / |w|) : ℝ) : ℂ) * ∫ ζ : ℝ, f (2 * Real.pi * ζ / w) * (𝓕⁻ g ζ) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hinner : ∀ u : ℝ, ∫ v : ℝ, Complex.exp (Complex.I * ((w * u * v : ℝ) : ℂ)) * f u * g v =
      f u * 𝓕⁻ g (w * u / (2 * Real.pi)) := fun u ↦ by
    rw [Real.fourierInv_eq', ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    simp only [RCLike.inner_apply', conj_trivial, smul_eq_mul,
      show 2 * Real.pi * (v * (w * u / (2 * Real.pi))) = w * u * v by field_simp [h2pi.ne'],
      mul_comm Complex.I ((w * u * v : ℝ) : ℂ)]; ring
  rw [hyperbolicSaddleIntegral_def]; simp_rw [hinner]; let c : ℝ := w / (2 * Real.pi)
  rw [show (fun u : ℝ ↦ f u * 𝓕⁻ g (w * u / (2 * Real.pi))) =
      fun u : ℝ ↦ f (2 * Real.pi * (c * u) / w) * 𝓕⁻ g (c * u) by
    ext u; dsimp [c]; rw [show 2 * Real.pi * (w / (2 * Real.pi) * u) / w = u by
      field_simp [hw, h2pi.ne'], mul_div_right_comm],
    Measure.integral_comp_mul_left (fun ζ ↦ f (2 * Real.pi * ζ / w) * 𝓕⁻ g ζ) c,
    show |c⁻¹| = 2 * Real.pi / |w| by dsimp [c]; rw [inv_div, abs_div, abs_of_pos h2pi],
    Complex.real_smul]

lemma integrable_iteratedDeriv_schwartz (g : 𝓢(ℝ, ℂ)) (j : ℕ) :
    Integrable (iteratedDeriv j (g : ℝ → ℂ)) :=
  (integrable_norm_iff ((g.smooth ⊤).continuous_iteratedDeriv j
    (mod_cast le_top)).aestronglyMeasurable).mp (by
      simpa [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using
        g.integrable_pow_mul_iteratedFDeriv volume 0 j)

lemma integrable_pow_mul_fourierInv_schwartz (g : 𝓢(ℝ, ℂ)) (k : ℕ) :
    Integrable (fun ζ : ℝ ↦ ((2 * Real.pi * ζ : ℝ) : ℂ) ^ k * 𝓕⁻ (g : ℝ → ℂ) ζ) :=
  (((𝓕⁻ g : 𝓢(ℝ, ℂ)).integrable_pow_mul volume k).const_mul ((2 * Real.pi) ^ k)).mono'
    ((((Complex.ofRealCLM.continuous.comp (continuous_const.mul continuous_id)).pow k).mul
      (by simpa [SchwartzMap.fourierInv_coe] using
        (𝓕⁻ g : 𝓢(ℝ, ℂ)).continuous)).aestronglyMeasurable)
    (Eventually.of_forall fun ζ ↦ by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_pos (by positivity : 0 < 2 * Real.pi), mul_pow, ← Real.norm_eq_abs,
        ← SchwartzMap.fourierInv_coe, mul_assoc])

/-- Moment identity $\int_{\mathbb{R}} (2\pi \zeta)^k (\mathcal{F}^{-1} g)(\zeta)\,d\zeta =
i^k g^{(k)}(0)$ for $g \in \mathcal{S}(\mathbb{R}, \mathbb{C})$. -/
theorem integral_two_pi_pow_mul_fourierInv_schwartz (g : 𝓢(ℝ, ℂ)) (k : ℕ) :
    ∫ ζ : ℝ, ((2 * Real.pi * ζ : ℝ) : ℂ) ^ k * (𝓕⁻ (g : ℝ → ℂ) ζ) =
      Complex.I ^ k * iteratedDeriv k (g : ℝ → ℂ) 0 := by
  have hderiv : 𝓕 (iteratedDeriv k (g : ℝ → ℂ)) =
      fun x : ℝ ↦ (2 * Real.pi * Complex.I * x) ^ k • 𝓕 (g : ℝ → ℂ) x :=
    Real.fourier_iteratedDeriv (N := (k : ℕ∞)) ((g.smooth ⊤).of_le (mod_cast le_top))
      (fun j _ ↦ integrable_iteratedDeriv_schwartz g j) le_rfl
  have hintF : Integrable (𝓕 (iteratedDeriv k (g : ℝ → ℂ))) := hderiv ▸
    (((𝓕 g : 𝓢(ℝ, ℂ)).integrable_pow_mul volume k).const_mul ((2 * Real.pi) ^ k)).mono'
      (((continuous_const.mul Complex.ofRealCLM.continuous).pow k).smul
        (by simpa [SchwartzMap.fourier_coe] using
          (𝓕 g : 𝓢(ℝ, ℂ)).continuous)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [norm_smul, norm_pow, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one,
          Complex.norm_real, ← SchwartzMap.fourier_coe, mul_pow, mul_assoc])
  have hinv := congrFun (((g.smooth ⊤).continuous_iteratedDeriv k
    (mod_cast le_top)).fourierInv_fourier_eq (integrable_iteratedDeriv_schwartz g k) hintF) 0
  rw [Real.fourierInv_eq] at hinv
  have h0 : iteratedDeriv k (g : ℝ → ℂ) 0 =
      ∫ x : ℝ, (2 * Real.pi * Complex.I * x) ^ k * 𝓕 (g : ℝ → ℂ) x := by
    simpa [hderiv, smul_eq_mul] using hinv.symm
  have hneg : ∫ x : ℝ, (2 * Real.pi * Complex.I * x) ^ k * 𝓕 (g : ℝ → ℂ) x =
      ∫ ζ : ℝ, (2 * Real.pi * Complex.I * (-ζ : ℝ)) ^ k * 𝓕⁻ (g : ℝ → ℂ) ζ := by
    have hcomp := Measure.integral_comp_mul_left
      (fun x : ℝ ↦ (2 * Real.pi * Complex.I * x) ^ k * 𝓕 (g : ℝ → ℂ) x) (-1 : ℝ)
    simp only [inv_neg, inv_one, abs_neg, abs_one, one_smul, neg_mul, one_mul] at hcomp
    rw [← hcomp]; exact integral_congr_ae (Eventually.of_forall fun ζ ↦ by
      dsimp only; rw [Real.fourierInv_eq_fourier_neg])
  rw [h0, hneg, show (fun ζ : ℝ ↦ ((2 * Real.pi * ζ : ℝ) : ℂ) ^ k * 𝓕⁻ (g : ℝ → ℂ) ζ) =
      fun ζ : ℝ ↦ Complex.I ^ k * ((2 * Real.pi * Complex.I * (-ζ : ℝ)) ^ k * 𝓕⁻ (g : ℝ → ℂ) ζ) by
    ext ζ; rw [← mul_assoc, ← mul_pow]; congr 2; push_cast
    rw [show Complex.I * (2 * (Real.pi : ℂ) * Complex.I * -(ζ : ℂ)) =
      -(Complex.I * Complex.I) * (2 * (Real.pi : ℂ) * (ζ : ℂ)) by ring, Complex.I_mul_I]
    ring, integral_const_mul]

/-- Differentiating a dominated parameter-dependent Bochner integral at every order on an open
set $U \subseteq \mathbb{R}$. -/
theorem hasDerivAt_and_contDiffOn_integral_of_dominated {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {U : Set ℝ} (hU : IsOpen U) (F : ℕ → ℝ → α → ℂ)
    (hmeas : ∀ k, ∀ s ∈ U, AEStronglyMeasurable (F k s) μ)
    (hdom : ∀ k, ∀ s₀ ∈ U, ∃ V ∈ 𝓝 s₀, ∃ b : α → ℝ, Integrable b μ ∧
      ∀ s ∈ V, ∀ a, ‖F k s a‖ ≤ b a)
    (hdiff : ∀ k a, ∀ s ∈ U, HasDerivAt (fun t ↦ F k t a) (F (k + 1) s a) s) :
    (∀ k, ∀ s ∈ U, HasDerivAt (fun t ↦ ∫ a, F k t a ∂μ) (∫ a, F (k + 1) s a ∂μ) s) ∧
    (∀ k, ∀ s ∈ U, iteratedDeriv k (fun t ↦ ∫ a, F 0 t a ∂μ) s = ∫ a, F k s a ∂μ) ∧
    (∀ k, ∀ s ∈ U, ContDiffAt ℝ ∞ (fun t ↦ ∫ a, F k t a ∂μ) s) := by
  have hhas : ∀ k, ∀ s ∈ U,
      HasDerivAt (fun t ↦ ∫ a, F k t a ∂μ) (∫ a, F (k + 1) s a ∂μ) s := fun k s hs ↦ by
    obtain ⟨V₀, hV₀, b₀, hb₀_int, hb₀⟩ := hdom k s hs
    obtain ⟨V₁, hV₁, b₁, hb₁_int, hb₁⟩ := hdom (k + 1) s hs
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F k) (F' := F (k + 1))
      (Filter.inter_mem hV₁ (hU.mem_nhds hs))
      (eventually_of_mem (hU.mem_nhds hs) fun t ht ↦ hmeas k t ht)
      (hb₀_int.mono' (hmeas k s hs) (Eventually.of_forall fun a ↦ hb₀ s (mem_of_mem_nhds hV₀) a))
      (hmeas (k + 1) s hs) (Eventually.of_forall fun a t ht ↦ hb₁ t ht.1 a) hb₁_int
      (Eventually.of_forall fun a t ht ↦ hdiff k a t ht.2)).2
  have hiter : ∀ k, ∀ s ∈ U, iteratedDeriv k (fun t ↦ ∫ a, F 0 t a ∂μ) s = ∫ a, F k s a ∂μ := by
    intro k; induction k with
    | zero => intro s _; simp
    | succ k ih =>
      intro s hs
      have hloc : iteratedDeriv k (fun t ↦ ∫ a, F 0 t a ∂μ) =ᶠ[𝓝 s] fun t ↦ ∫ a, F k t a ∂μ :=
        eventually_of_mem (hU.mem_nhds hs) fun t ht ↦ ih t ht
      rw [iteratedDeriv_succ, hloc.deriv_eq, (hhas k s hs).deriv]
  have hcd : ∀ n : ℕ, ∀ k, ContDiffOn ℝ n (fun t ↦ ∫ a, F k t a ∂μ) U := by
    intro n; induction n with
    | zero => intro k; exact contDiffOn_zero.mpr fun s hs ↦
        (hhas k s hs).continuousAt.continuousWithinAt
    | succ n ih =>
      intro k; exact (contDiffOn_succ_iff_deriv_of_isOpen hU).mpr
        ⟨fun s hs ↦ (hhas k s hs).differentiableAt.differentiableWithinAt,
          fun h ↦ by simp at h, (ih (k + 1)).congr fun s hs ↦ (hhas k s hs).deriv⟩
  exact ⟨hhas, hiter, fun k s hs ↦ contDiffAt_infty.mpr fun n ↦
    (hcd n k s hs).contDiffAt (hU.mem_nhds hs)⟩

private lemma contDiff_iteratedDeriv_infty {H : ℝ → ℂ} (hH : ContDiff ℝ ∞ H) (j : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv j H) := by
  induction j with
  | zero => simpa using hH
  | succ _ ih => rw [iteratedDeriv_succ]; exact (ih.of_le (by simp)).deriv'

private lemma norm_le_pow_of_vanish_derivs {H : ℝ → ℂ} (hH : ContDiff ℝ ∞ H) (N : ℕ)
    (hvan : ∀ k < N, iteratedDeriv k H 0 = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℝ, |s| ≤ 1 → ‖H s‖ ≤ M * |s| ^ N := by
  induction N generalizing H with
  | zero =>
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hH.continuous.continuousOn (s := Icc (-1 : ℝ) 1))
    exact ⟨max C 0, le_max_right _ _, fun s hs ↦ by
      rw [pow_zero, mul_one]; exact (hC s (abs_le.mp hs)).trans (le_max_left _ _)⟩
  | succ n ih =>
    obtain ⟨M, hM, hb⟩ := ih (contDiff_iteratedDeriv_infty hH 1) fun k hk ↦ by
      rw [iteratedDeriv_one, ← iteratedDeriv_succ']; exact hvan (k + 1) (Nat.succ_lt_succ hk)
    refine ⟨M, hM, fun s hs ↦ ?_⟩
    have hseg : ∀ t ∈ uIcc (0 : ℝ) s, ‖deriv H t‖ ≤ M * |s| ^ n := fun t ht ↦ by
      have hts : |t| ≤ |s| := by
        rcases le_total 0 s with h0s | hs0
        · rw [uIcc_of_le h0s] at ht; rw [abs_of_nonneg ht.1, abs_of_nonneg h0s]; exact ht.2
        · rw [uIcc_of_ge hs0] at ht; rw [abs_of_nonpos ht.2, abs_of_nonpos hs0]; linarith [ht.1]
      exact (by simpa [iteratedDeriv_one] using hb t (hts.trans hs) : ‖deriv H t‖ ≤ _).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg t) hts n) hM)
    have hmvt := (convex_uIcc (0 : ℝ) s).norm_image_sub_le_of_norm_deriv_le
      (fun t _ ↦ (hH.differentiable (by simp)).differentiableAt) hseg left_mem_uIcc right_mem_uIcc
    simpa [show H 0 = 0 from by simpa using hvan 0 (Nat.zero_lt_succ n), pow_succ, mul_assoc]
      using hmvt

/-- If $H : \mathbb{R} \to \mathbb{C}$ is $C^\infty$ and vanishes to order $N$ at $0$, then
$w \mapsto H(w^{-1})$ is a smooth 1D symbol of order $-N$. -/
theorem isSmoothSymbol1D_comp_inv_of_vanish {X : Type*} {H : ℝ → ℂ} (hH : ContDiff ℝ ∞ H) (N : ℕ)
    (hvan : ∀ k < N, iteratedDeriv k H 0 = 0) :
    IsSmoothSymbol1D (-(N : ℝ)) (fun (_ : X) (w : ℝ) ↦ H w⁻¹) := by
  have hmain : ∀ β p j : ℕ, j ≤ p → ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℝ, 1 ≤ |w| →
      ‖iteratedDeriv β (fun t : ℝ ↦ ((t ^ p : ℝ) : ℂ)⁻¹ * iteratedDeriv j H t⁻¹) w‖ ≤
        C * |w| ^ (-(N : ℝ) - ((p - j : ℕ) : ℝ) - β) := by
    intro β; induction β with
    | zero =>
      intro p j hjp
      obtain ⟨M, hM, hb⟩ := norm_le_pow_of_vanish_derivs (contDiff_iteratedDeriv_infty hH j)
          (N - j) fun k hk ↦ by
        simp only [iteratedDeriv_eq_iterate, ← Function.iterate_add_apply]
        simpa [iteratedDeriv_eq_iterate] using hvan (k + j) (by omega)
      refine ⟨M, hM, fun w hw ↦ ?_⟩
      have hwpos : 0 < |w| := lt_of_lt_of_le zero_lt_one hw
      rw [iteratedDeriv_zero, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_pow]
      have h1 := hb w⁻¹ (by rw [abs_inv]; exact inv_le_one_of_one_le₀ hw)
      rw [abs_inv, inv_pow] at h1
      refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
      rw [← mul_assoc, mul_comm ((|w| ^ p)⁻¹) M, mul_assoc, ← mul_inv, ← pow_add,
        ← Real.rpow_natCast, ← Real.rpow_neg hwpos.le]
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hw ?_) hM
      have hle : N + (p - j) ≤ p + (N - j) := by omega
      have hle' := Nat.cast_le (α := ℝ).mpr hle
      rw [Nat.cast_add, Nat.cast_add] at hle'; push_cast; linarith
    | succ k ih =>
      intro p j hjp
      obtain ⟨C₁, _, h₁⟩ := ih (p + 1) j (by omega)
      obtain ⟨C₂, _, h₂⟩ := ih (p + 2) (j + 1) (by omega)
      refine ⟨(p : ℝ) * C₁ + C₂, by positivity, fun w hw ↦ ?_⟩
      have hwne : w ≠ 0 := abs_pos.mp (lt_of_lt_of_le zero_lt_one hw)
      have hloc : deriv (fun t : ℝ ↦ ((t ^ p : ℝ) : ℂ)⁻¹ * iteratedDeriv j H t⁻¹) =ᶠ[𝓝 w]
          fun t : ℝ ↦ (-(p : ℂ)) * (((t ^ (p + 1) : ℝ) : ℂ)⁻¹ * iteratedDeriv j H t⁻¹) +
            (-1 : ℂ) * (((t ^ (p + 2) : ℝ) : ℂ)⁻¹ * iteratedDeriv (j + 1) H t⁻¹) := by
        filter_upwards [isOpen_ne.mem_nhds hwne] with t ht
        have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
        have hd1 : HasDerivAt (fun x : ℝ ↦ ((x ^ p : ℝ) : ℂ)⁻¹)
            ((-(p : ℂ)) * ((t ^ (p + 1) : ℝ) : ℂ)⁻¹) t := by
          refine ((((hasDerivAt_pow p (t : ℂ)).comp_ofReal).inv
            (pow_ne_zero p htC)).congr_of_eventuallyEq
            (Eventually.of_forall fun _ ↦ by simp)).congr_deriv ?_
          cases p with | zero => simp | succ _ => push_cast; field_simp; ring
        have hd2 : HasDerivAt (fun x : ℝ ↦ iteratedDeriv j H x⁻¹)
            ((-1 : ℂ) * (((t ^ 2 : ℝ) : ℂ)⁻¹ * iteratedDeriv (j + 1) H t⁻¹)) t := by
          have hHd : HasDerivAt (iteratedDeriv j H) (iteratedDeriv (j + 1) H t⁻¹) t⁻¹ := by
            rw [iteratedDeriv_succ]
            exact (hH.differentiable_iteratedDeriv j
              (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top j)) t⁻¹).hasDerivAt
          exact (hHd.scomp t (hasDerivAt_inv ht)).congr_deriv
            (by rw [Complex.real_smul]; push_cast; ring)
        have hmul : HasDerivAt (fun x : ℝ ↦ ((x ^ p : ℝ) : ℂ)⁻¹ * iteratedDeriv j H x⁻¹) _ t :=
          hd1.mul hd2
        rw [hmul.deriv]; push_cast; field_simp; ring
      have hcd : ∀ q r : ℕ, ContDiffAt ℝ k
          (fun t : ℝ ↦ ((t ^ q : ℝ) : ℂ)⁻¹ * iteratedDeriv r H t⁻¹) w := fun q r ↦
        (((Complex.ofRealCLM.contDiff.contDiffAt.comp w (contDiffAt_id.pow q)).inv
            (by simpa [Function.comp] using pow_ne_zero q hwne)).mul
          ((contDiff_iteratedDeriv_infty hH r).contDiffAt.comp w
            (contDiffAt_inv (𝕜 := ℝ) hwne))).of_le (mod_cast le_top)
      rw [iteratedDeriv_succ', hloc.iteratedDeriv_eq k,
        iteratedDeriv_fun_add (contDiffAt_const.mul (hcd (p + 1) j))
          (contDiffAt_const.mul (hcd (p + 2) (j + 1))),
        iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
      have hb1 := h₁ w hw; have hb2 := h₂ w hw
      rw [show -(N : ℝ) - ((p + 1 - j : ℕ) : ℝ) - k = -(N : ℝ) - ((p - j : ℕ) : ℝ) - (k + 1 : ℕ) by
        rw [Nat.cast_sub (by omega), Nat.cast_sub hjp]; push_cast; ring] at hb1
      rw [show -(N : ℝ) - ((p + 2 - (j + 1) : ℕ) : ℝ) - k =
          -(N : ℝ) - ((p - j : ℕ) : ℝ) - (k + 1 : ℕ) by
        rw [Nat.cast_sub (by omega), Nat.cast_sub hjp]; push_cast; ring] at hb2
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_neg, norm_neg, Complex.norm_natCast, norm_one, one_mul]
      linarith [mul_le_mul_of_nonneg_left hb1 (Nat.cast_nonneg p)]
  refine fun _ ↦ ⟨fun w hw ↦ hH.contDiffAt.comp w (contDiffAt_inv (𝕜 := ℝ)
      (abs_pos.mp (lt_of_lt_of_le zero_lt_one hw))), fun β ↦
    let ⟨C, hC, hb⟩ := hmain β 0 0 le_rfl; ⟨C, hC, fun w hw ↦ by simpa using hb w hw⟩⟩

/-- Any $C^\infty$ function $H : \mathbb{R} \to \mathbb{C}$ composed with $w \mapsto w^{-1}$
admits a full smooth polyhomogeneous expansion of order $0$. -/
theorem hasPolyhomogeneousExpansion_comp_inv {X : Type*} {H : ℝ → ℂ} (hH : ContDiff ℝ ∞ H) :
    HasPolyhomogeneousExpansion (0 : ℝ) (fun (_ : X) (w : ℝ) ↦ H w⁻¹)
      (fun k _ w ↦ ((w ^ k : ℝ) : ℂ)⁻¹ / (k ! : ℂ) * iteratedDeriv k H 0) := by
  refine ⟨fun k _ ξ _ t ht ↦ by
      push_cast; rw [mul_pow, mul_inv, Real.rpow_sub ht, Real.rpow_zero, Real.rpow_natCast]
      push_cast; ring, fun N ↦ ?_⟩
  let P : ℝ → ℂ := fun s ↦ ∑ k ∈ Finset.range N, (iteratedDeriv k H 0 / (k ! : ℂ)) * (s : ℂ) ^ k
  have hPt : ∀ k, ContDiff ℝ ∞ (fun s : ℝ ↦ (iteratedDeriv k H 0 / (k ! : ℂ)) * (s : ℂ) ^ k) :=
    fun k ↦ contDiff_const.mul (Complex.ofRealCLM.contDiff.pow k)
  have hpow : ∀ m n : ℕ, iteratedDeriv m (fun s : ℝ ↦ (s : ℂ) ^ n) 0 =
      if n = m then (m ! : ℂ) else 0 := by
    intro m; induction m with
    | zero => intro n; cases n <;> simp
    | succ m ih =>
      intro n; cases n with
      | zero => simp [iteratedDeriv_succ', deriv_const']
      | succ n =>
        rw [iteratedDeriv_succ', show deriv (fun s : ℝ ↦ (s : ℂ) ^ (n + 1)) =
            fun s : ℝ ↦ ((n + 1 : ℕ) : ℂ) * (s : ℂ) ^ n by
          ext s; simpa using ((hasDerivAt_pow (n + 1) (s : ℂ)).comp_ofReal).deriv,
          iteratedDeriv_const_mul_field, ih n]
        by_cases hnm : n = m <;> simp [hnm, Nat.factorial_succ]
  have hvan : ∀ j < N, iteratedDeriv j (fun s ↦ H s - P s) 0 = 0 := fun j hj ↦ by
    rw [iteratedDeriv_fun_sub (hH.contDiffAt.of_le (mod_cast le_top))
      ((ContDiff.sum fun k _ ↦ hPt k).contDiffAt.of_le (mod_cast le_top)),
      iteratedDeriv_fun_sum (fun k _ ↦ (hPt k).contDiffAt.of_le (mod_cast le_top)),
      Finset.sum_eq_single j (fun k _ hkj ↦ by simp [iteratedDeriv_const_mul_field, hpow j k, hkj])
        (fun hjN ↦ absurd (Finset.mem_range.mpr hj) hjN),
      iteratedDeriv_const_mul_field, hpow j j]; simp [Nat.factorial_ne_zero j]
  have hsym := isSmoothSymbol1D_comp_inv_of_vanish (X := X)
    (hH.sub (ContDiff.sum fun k _ ↦ hPt k)) N hvan
  exact (by simpa only [zero_sub] using hsym : IsSmoothSymbol1D ((0 : ℝ) - N) _).congr fun _ w ↦ by
    dsimp only [P]; congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; push_cast; rw [inv_pow]; ring

/-- Parametric inverse-composition expansion for $H : X \to \mathbb{R} \to \mathbb{C}$ with
$H(x, \cdot) \in C^\infty(\mathbb{R}, \mathbb{C})$ for every $x \in X$. -/
theorem hasPolyhomogeneousExpansion_comp_inv_param {X : Type*} {H : X → ℝ → ℂ}
    (hH : ∀ x : X, ContDiff ℝ ∞ (H x)) :
    HasPolyhomogeneousExpansion (0 : ℝ) (fun x w ↦ H x w⁻¹)
      (fun k x w ↦ ((w ^ k : ℝ) : ℂ)⁻¹ / (k ! : ℂ) * iteratedDeriv k (H x) 0) :=
  ⟨fun k x ↦ (hasPolyhomogeneousExpansion_comp_inv (X := Unit) (hH x)).1 k (),
   fun N x ↦ (hasPolyhomogeneousExpansion_comp_inv (X := Unit) (hH x)).2 N ()⟩

/-- Two-dimensional hyperbolic-saddle stationary phase (full smooth polyhomogeneous expansion). -/
theorem hasPolyhomogeneousExpansion_hyperbolicSaddleIntegral (f g : 𝓢(ℝ, ℂ)) :
    HasPolyhomogeneousExpansion (-1 : ℝ)
      (fun (_ : Unit) (w : ℝ) ↦ hyperbolicSaddleIntegral f g w)
      (fun k _ w ↦ hyperbolicSaddleTerm k f g w) := by
  let F : ℕ → ℝ → ℝ → ℂ := fun k s ζ ↦
    ((2 * Real.pi * ζ : ℝ) : ℂ) ^ k * iteratedDeriv k (f : ℝ → ℂ) (2 * Real.pi * ζ * s) *
      𝓕⁻ (g : ℝ → ℂ) ζ
  have hdom := hasDerivAt_and_contDiffOn_integral_of_dominated (μ := volume) isOpen_univ F
    (fun k s _ ↦ ((((Complex.ofRealCLM.continuous.comp
        (continuous_const.mul continuous_id)).pow k).mul
      (((f.smooth ⊤).continuous_iteratedDeriv k (mod_cast le_top)).comp
        ((continuous_const.mul continuous_id).mul continuous_const))).mul
      (by simpa [SchwartzMap.fourierInv_coe] using
        (𝓕⁻ g : 𝓢(ℝ, ℂ)).continuous)).aestronglyMeasurable)
    (fun k _ _ ↦ ⟨univ, univ_mem, fun ζ ↦
      SchwartzMap.seminorm ℝ 0 k f * ‖((2 * Real.pi * ζ : ℝ) : ℂ) ^ k * 𝓕⁻ (g : ℝ → ℂ) ζ‖,
      (integrable_pow_mul_fourierInv_schwartz g k).norm.const_mul _, fun s _ ζ ↦ by
        dsimp only [F]; rw [show ((2 * Real.pi * ζ : ℝ) : ℂ) ^ k *
            iteratedDeriv k (f : ℝ → ℂ) (2 * Real.pi * ζ * s) * 𝓕⁻ (g : ℝ → ℂ) ζ =
            iteratedDeriv k (f : ℝ → ℂ) (2 * Real.pi * ζ * s) *
            (((2 * Real.pi * ζ : ℝ) : ℂ) ^ k * 𝓕⁻ (g : ℝ → ℂ) ζ) by ring, norm_mul]
        exact mul_le_mul_of_nonneg_right (by simpa using f.le_seminorm' ℝ 0 k (2 * Real.pi * ζ * s))
          (norm_nonneg _)⟩)
    (fun k ζ s _ ↦ by
      have h1 : HasDerivAt (iteratedDeriv k (f : ℝ → ℂ))
          (iteratedDeriv (k + 1) (f : ℝ → ℂ) (2 * Real.pi * ζ * s)) (2 * Real.pi * ζ * s) := by
        rw [iteratedDeriv_succ]
        exact ((f.smooth ⊤).differentiable_iteratedDeriv k
          (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k)) _).hasDerivAt
      have hlin : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * ζ * t) (2 * Real.pi * ζ) s := by
        simpa using (hasDerivAt_id s).const_mul (2 * Real.pi * ζ)
      refine (((h1.scomp s hlin).const_mul (((2 * Real.pi * ζ : ℝ) : ℂ) ^ k)).mul_const
        (𝓕⁻ (g : ℝ → ℂ) ζ)).congr_deriv ?_
      dsimp only [F]; rw [Complex.real_smul, pow_succ]; ring)
  let H : ℝ → ℂ := fun s ↦ ∫ ζ : ℝ, F 0 s ζ
  have hH_deriv0 : ∀ k : ℕ, iteratedDeriv k H 0 =
      Complex.I ^ k * iteratedDeriv k (f : ℝ → ℂ) 0 * iteratedDeriv k (g : ℝ → ℂ) 0 := fun k ↦ by
    rw [hdom.2.1 k 0 (mem_univ 0), show (fun ζ : ℝ ↦ F k 0 ζ) = fun ζ : ℝ ↦
        iteratedDeriv k (f : ℝ → ℂ) 0 * (((2 * Real.pi * ζ : ℝ) : ℂ) ^ k * 𝓕⁻ (g : ℝ → ℂ) ζ) by
      ext ζ; simp only [F, mul_zero]; ring, integral_const_mul,
      integral_two_pi_pow_mul_fourierInv_schwartz g k]; ring
  have hexp : HasPolyhomogeneousExpansion (-1 : ℝ)
      (fun (_ : Unit) (w : ℝ) ↦ ((2 * Real.pi : ℝ) : ℂ) * (((|w| ^ (-1 : ℝ) : ℝ) : ℂ) * H w⁻¹))
      (fun k _ w ↦ hyperbolicSaddleTerm k f g w) := by
    convert ((hasPolyhomogeneousExpansion_comp_inv (X := Unit)
      (contDiff_iff_contDiffAt.mpr fun s ↦ hdom.2.2 0 s (mem_univ s))).shift_rpow_abs
      (s := (-1 : ℝ))).smul (fun _ ↦ ((2 * Real.pi : ℝ) : ℂ)) using 1
    · ring
    · ext k _ w; rw [hyperbolicSaddleTerm_def, hH_deriv0 k, Real.rpow_neg_one]; push_cast; ring
  exact hexp.congr_ne_zero fun _ w hw ↦ by
    rw [hyperbolicSaddleIntegral_eq_fourier_scale f g hw, Real.rpow_neg_one]
    simp only [H, F, pow_zero, one_mul, iteratedDeriv_zero, div_eq_mul_inv]; push_cast; ring

/-- `hyperbolicSaddleIntegral f g` is polyhomogeneous of order $-1$ for Schwartz $f, g$. -/
theorem isPolyhomogeneous1D_hyperbolicSaddleIntegral (f g : 𝓢(ℝ, ℂ)) :
    IsPolyhomogeneous1D (-1 : ℝ) (fun (_ : Unit) (w : ℝ) ↦ hyperbolicSaddleIntegral f g w) :=
  ⟨_, hasPolyhomogeneousExpansion_hyperbolicSaddleIntegral f g⟩

/-- The principal symbol of `hyperbolicSaddleIntegral f g` is $\frac{2\pi}{|\omega|} f(0) g(0)$. -/
theorem principalSymbol_hyperbolicSaddleIntegral (f g : 𝓢(ℝ, ℂ)) {w : ℝ} (hw : w ≠ 0) :
    principalSymbol (-1 : ℝ) (fun (_ : Unit) (ξ : ℝ) ↦ hyperbolicSaddleIntegral f g ξ) () w =
      (((2 * Real.pi / |w|) : ℝ) : ℂ) * (f 0 * g 0) := by
  rw [(hasPolyhomogeneousExpansion_hyperbolicSaddleIntegral f g).principalSymbol_eq_of_expansion
    () hw, hyperbolicSaddleTerm_zero]
end HyperbolicSaddleStationaryPhase

section CausalRayAndDuhamel
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
/-- Causal ray FTC (finite cutoff): $F(R) = 0 \implies F(0) = -\int_0^R F'(s)\,ds$. -/
theorem eval_zero_eq_neg_integral_of_causal {F F' : ℝ → E} {R : ℝ}
    (hderiv : ∀ s ∈ uIcc (0 : ℝ) R, HasDerivAt F (F' s) s)
    (hint : IntervalIntegrable F' volume 0 R) (hzero : F R = 0) :
    F 0 = -∫ s in (0 : ℝ)..R, F' s := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [hzero, zero_sub] at hftc; rw [hftc, neg_neg]

/-- Causal ray FTC (improper half-line integral). -/
theorem eval_zero_eq_neg_integral_Ioi_of_causal {F F' : ℝ → E} {R₀ : ℝ} (hR₀ : 0 ≤ R₀)
    (hderiv : ∀ s ∈ uIcc (0 : ℝ) R₀, HasDerivAt F (F' s) s)
    (hint : IntervalIntegrable F' volume 0 R₀)
    (hF0 : F R₀ = 0) (hF'0 : ∀ s : ℝ, R₀ < s → F' s = 0) :
    F 0 = -∫ s in Ioi (0 : ℝ), F' s := by
  rw [eval_zero_eq_neg_integral_of_causal hderiv hint hF0]; congr 1
  rw [intervalIntegral.integral_of_le hR₀, ← Ioc_union_Ioi_eq_Ioi hR₀,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR₀).mp hint)
      ((integrableOn_zero (μ := volume) (s := Ioi R₀)).congr_fun
        (fun s hs ↦ (hF'0 s (mem_Ioi.mp hs)).symm) measurableSet_Ioi),
    setIntegral_congr_fun measurableSet_Ioi (fun s hs ↦ hF'0 s (mem_Ioi.mp hs)), integral_zero,
    add_zero]

/-- Abstract Banach-valued Duhamel / variation-of-constants identity. -/
theorem duhamel_variation_of_constants {W W' : ℝ → (E →L[ℝ] E)} {v v' : ℝ → E} {t : ℝ}
    (hW : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt W (W' (t - s)) (t - s))
    (hv : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt v (v' s) s)
    (hint : IntervalIntegrable (fun s ↦ W (t - s) (v' s) - W' (t - s) (v s)) volume 0 t) :
    W 0 (v t) - W t (v 0) = ∫ s in (0 : ℝ)..t, (W (t - s) (v' s) - W' (t - s) (v s)) := by
  have hcomp : ∀ s ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun τ ↦ W (t - τ) (v τ)) (W (t - s) (v' s) - W' (t - s) (v s)) s := fun s hs ↦ by
    have hsub : HasDerivAt (fun τ : ℝ ↦ t - τ) (-1 : ℝ) s := by
      have h := (hasDerivAt_const s t).sub (hasDerivAt_id s); rwa [zero_sub] at h
    have hWs : HasDerivAt (fun τ : ℝ ↦ W (t - τ)) (-W' (t - s)) s := by
      have h := (hW s hs).scomp s hsub; rwa [neg_one_smul] at h
    simpa [sub_eq_add_neg, add_comm] using hWs.clm_apply (hv s hs)
  simpa only [sub_self, sub_zero] using
    (intervalIntegral.integral_eq_sub_of_hasDerivAt hcomp hint).symm
end CausalRayAndDuhamel

section Witnesses
/-- For every order $m \in \mathbb{R}$, $(x, \xi) \mapsto e^{|\xi|}$ is not `IsSymbolOrder1D m`. -/
theorem not_isSymbolOrder1D_exp_abs {X : Type*} [Nonempty X] (m : ℝ) :
    ¬ IsSymbolOrder1D m (fun (_ : X) (ξ : ℝ) ↦ ((Real.exp |ξ| : ℝ) : ℂ)) := by
  intro h; obtain ⟨x₀⟩ := ‹Nonempty X›; obtain ⟨C, _, hbound⟩ := h x₀
  have hmul : Tendsto (fun t : ℝ ↦ C * (t ^ m / Real.exp t)) atTop (𝓝 0) := by
    simpa using (isLittleO_rpow_exp_atTop m).tendsto_div_nhds_zero.const_mul C
  obtain ⟨t, ht1, ht_lt⟩ :=
    ((eventually_ge_atTop (1 : ℝ)).and ((tendsto_order.mp hmul).2 1 zero_lt_one)).exists
  have habs_t : |t| = t := abs_of_pos (lt_of_lt_of_le zero_lt_one ht1)
  have hb := hbound t (by rwa [habs_t]); dsimp only at hb
  rw [habs_t, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos t)] at hb
  linarith [show 1 ≤ C * (t ^ m / Real.exp t) by
    rw [mul_div_assoc', le_div_iff₀ (Real.exp_pos t), one_mul]; exact hb]

/-- Sharpness witness for derivative decay: $\xi \mapsto e^{i \xi^2}$ is bounded
(`IsSymbolOrder1D 0`) yet fails `IsSmoothSymbol1D 0` and `IsPolyhomogeneous1D 0`. -/
theorem isSymbolOrder1D_exp_I_sq_and_not_isSmoothSymbol1D {X : Type*} [Nonempty X] :
    IsSymbolOrder1D 0 (fun (_ : X) (ξ : ℝ) ↦ Complex.exp (Complex.I * ((ξ ^ 2 : ℝ) : ℂ))) ∧
    ¬ IsSmoothSymbol1D 0 (fun (_ : X) (ξ : ℝ) ↦ Complex.exp (Complex.I * ((ξ ^ 2 : ℝ) : ℂ))) ∧
    ¬ IsPolyhomogeneous1D 0
        (fun (_ : X) (ξ : ℝ) ↦ Complex.exp (Complex.I * ((ξ ^ 2 : ℝ) : ℂ))) := by
  have hord : IsSymbolOrder1D 0
      (fun (_ : X) (ξ : ℝ) ↦ Complex.exp (Complex.I * ((ξ ^ 2 : ℝ) : ℂ))) :=
    fun _ ↦ ⟨1, zero_le_one, fun ξ _ ↦ by
      dsimp only; rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, Real.rpow_zero, mul_one]⟩
  have hnot : ¬ IsSmoothSymbol1D 0
      (fun (_ : X) (ξ : ℝ) ↦ Complex.exp (Complex.I * ((ξ ^ 2 : ℝ) : ℂ))) := by
    intro h; obtain ⟨x₀⟩ := ‹Nonempty X›; obtain ⟨C, hC, hb⟩ := (h x₀).2 1
    let ξ : ℝ := max 1 (C + 1)
    have hξ1 : 1 ≤ |ξ| := by
      rw [abs_of_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 (C + 1)))]; exact le_max_left _ _
    have hderiv : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * ((t ^ 2 : ℝ) : ℂ)))
        (Complex.exp (Complex.I * ((ξ ^ 2 : ℝ) : ℂ)) * (Complex.I * (2 * (ξ : ℂ)))) ξ := by
      have hsq : HasDerivAt (fun t : ℝ ↦ ((t ^ 2 : ℝ) : ℂ)) (2 * (ξ : ℂ)) ξ := by
        simpa using ((hasDerivAt_pow 2 (ξ : ℂ)).comp_ofReal)
      exact (hsq.const_mul Complex.I).cexp
    have hval := hb ξ hξ1
    rw [iteratedDeriv_one, hderiv.deriv, norm_mul, norm_mul, norm_mul,
      mul_comm Complex.I ((ξ ^ 2 : ℝ) : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul,
      Complex.norm_I, one_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      show (0 : ℝ) - (1 : ℕ) = -1 by norm_num, Real.rpow_neg_one] at hval
    have hξpos : 0 < ξ := lt_of_lt_of_le zero_lt_one (le_max_left 1 (C + 1))
    rw [abs_of_pos hξpos] at hval
    have hinv : ξ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_max_left 1 (C + 1))
    have hCge : C * ξ⁻¹ ≤ C := by nlinarith
    have hge : C + 1 ≤ ξ := le_max_right 1 (C + 1)
    linarith
  exact ⟨hord, hnot, fun hp ↦ hnot hp.to_isSmoothSymbol1D⟩

/-- Non-vacuity witness on `ℝ`: $|\xi|^m$ is polyhomogeneous, $e^{|\xi|}$ is not. -/
theorem exists_isPolyhomogeneous1D_and_not (m : ℝ) :
    (∃ a : ℝ → ℝ → ℂ, IsPolyhomogeneous1D m a) ∧
    (∃ b : ℝ → ℝ → ℂ, ¬ IsPolyhomogeneous1D m b) :=
  ⟨⟨fun _ ξ ↦ ((|ξ| ^ m : ℝ) : ℂ), IsPolyhomogeneous1D.of_isHomogeneous1D
      fun _ ↦ isHomogeneous1D_rpow_abs m⟩,
   ⟨fun _ ξ ↦ ((Real.exp |ξ| : ℝ) : ℂ), fun h ↦ not_isSymbolOrder1D_exp_abs m h.to_isSymbolOrder1D⟩⟩

/-- Concrete Schwartz Gaussian witness for 2D hyperbolic-saddle stationary phase. -/
theorem hyperbolicSaddleIntegral_gaussian_principal {w : ℝ} (hw : w ≠ 0) :
    let g : 𝓢(ℝ, ℂ) := SchwartzMap.gaussian (V := ℝ) (b := (1 : ℂ)) (by norm_num)
    principalSymbol (-1 : ℝ) (fun (_ : Unit) (ξ : ℝ) ↦ hyperbolicSaddleIntegral g g ξ) () w =
      (((2 * Real.pi / |w|) : ℝ) : ℂ) := by
  intro g; rw [principalSymbol_hyperbolicSaddleIntegral g g hw]; simp [g]
end Witnesses

end Microlocal
