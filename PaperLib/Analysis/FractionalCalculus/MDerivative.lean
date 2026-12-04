module

public import PaperLib.Analysis.FractionalCalculus.KernelDerivative
public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Local M-Derivative and M-Integral of Sousa and Capelas de Oliveira

Formalizes the two-parameter local $M$-derivative ${}_i\mathcal{D}_M^{\alpha,\beta}$ of order
$\alpha$ and Mittag-Leffler index $\beta > 0$ introduced by J. Vanterler da C. Sousa and
E. Capelas de Oliveira (*On the local M-derivative*, *Progr. Fract. Differ. Appl.* 4 (2018),
no. 4, 479–492). On $(0, \infty)$, the operator is defined via the one-parameter Mittag-Leffler
perturbation path $m_{\alpha,\beta}(t, \varepsilon) = t\,E_\beta(\varepsilon t^{-\alpha})$, and
at $t = 0$ it is extended by the right-hand limit $\lim_{s \to 0^+} {}_i\mathcal{D}_M^{\alpha,\beta}
f(s)$. Establishes the derivative bridge with classical differentiation on $(0, \infty)$ in real
normed spaces, linearity, Leibniz product and quotient rules, power and elementary formulas, the
scaled-coordinate substitution $\xi(t) = \frac{\Gamma(\beta+1)}{\alpha} t^\alpha$ intertwining
iterated $M$-derivatives with ordinary derivatives, the $M$-integral ${}_M\mathcal{I}_a^{\alpha,
\beta}$, both Fundamental Theorems of Calculus, and integration by parts.

## Main declarations

* `FractionalCalculus.mPath`, `FractionalCalculus.mPath_zero_right`,
  `FractionalCalculus.hasDerivAt_mPath_zero`, `FractionalCalculus.mDiffQuot`,
  `FractionalCalculus.mDiffQuot_eq_pathDiffQuot`.
* `FractionalCalculus.HasMDerivAtPos`, `FractionalCalculus.MDifferentiableAtPos`,
  `FractionalCalculus.mDerivPos`, `FractionalCalculus.HasMDerivAt`,
  `FractionalCalculus.MDifferentiableAt`, `FractionalCalculus.mDeriv`,
  `FractionalCalculus.iteratedMDeriv`.
* `FractionalCalculus.hasMDerivAtPos_iff_hasDerivAt`,
  `FractionalCalculus.hasDerivAt_hasMDerivAtPos`,
  `FractionalCalculus.mDifferentiableAtPos_iff_differentiableAt`,
  `FractionalCalculus.mDeriv_eq_smul_deriv`, `FractionalCalculus.mDeriv_eq_mul_deriv`,
  `FractionalCalculus.hasMDerivAt_zero_of_continuousWithinAt_deriv`.
* `FractionalCalculus.hasMDerivAt_const`, `FractionalCalculus.mDeriv_const`,
  `FractionalCalculus.HasMDerivAtPos.add`, `FractionalCalculus.HasMDerivAtPos.sub`,
  `FractionalCalculus.HasMDerivAtPos.const_smul`, `FractionalCalculus.HasMDerivAtPos.const_mul`,
  `FractionalCalculus.mDeriv_linear_comb`, `FractionalCalculus.HasMDerivAtPos.mul`,
  `FractionalCalculus.mDeriv_mul`, `FractionalCalculus.HasMDerivAtPos.div`,
  `FractionalCalculus.mDeriv_div`, `FractionalCalculus.hasMDerivAtPos_rpow`,
  `FractionalCalculus.mDeriv_rpow`, `FractionalCalculus.mDeriv_sin_rpow_div`,
  `FractionalCalculus.mDeriv_cos_rpow_div`, `FractionalCalculus.mDeriv_exp_rpow_div`.
* `FractionalCalculus.mCoord`, `FractionalCalculus.mDeriv_comp_mCoord`,
  `FractionalCalculus.iteratedMDeriv_comp_mCoord`.
* `FractionalCalculus.mIntegral`, `FractionalCalculus.hasMDerivAtPos_mIntegral`,
  `FractionalCalculus.mDeriv_mIntegral`, `FractionalCalculus.mIntegral_mDeriv_eq_sub`,
  `FractionalCalculus.mIntegral_mul_mDeriv_eq_sub`.
-/

public section

open Filter Set MeasureTheory
open scoped ContDiff Nat Real Topology

namespace FractionalCalculus

/-! ### 1. Mittag-Leffler Perturbation Path and $M$-Difference Quotient -/

section PathAndDiffQuot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- One-parameter Mittag-Leffler perturbation path $m_{\alpha,\beta}(t, \varepsilon) =
t\,E_\beta(\varepsilon t^{-\alpha})$ used to define the local $M$-derivative. -/
@[expose] noncomputable def mPath (α β t ε : ℝ) : ℝ :=
  t * Real.mittagLefflerOne β (ε * t ^ (-α))

/-- Definitional unfolding formula for `mPath`. -/
theorem mPath_def (α β t ε : ℝ) :
    mPath α β t ε = t * Real.mittagLefflerOne β (ε * t ^ (-α)) := rfl

/-- Pointwise evaluation formula for `mPath`. -/
@[simp, grind =] theorem mPath_apply (α β t ε : ℝ) :
    mPath α β t ε = t * Real.mittagLefflerOne β (ε * t ^ (-α)) := rfl

/-- At $\varepsilon = 0$, the Mittag-Leffler perturbation path satisfies
$m_{\alpha,\beta}(t, 0) = t$. -/
@[simp high] theorem mPath_zero_right (α β t : ℝ) : mPath α β t 0 = t := by
  simp [mPath_apply]

/-- Derivative of $\varepsilon \mapsto m_{\alpha,\beta}(t, \varepsilon)$ at $\varepsilon = 0$: for
$t > 0$ and $\beta > 0$, $\left.\frac{\partial}{\partial \varepsilon} m_{\alpha,\beta}(t,
\varepsilon)\right|_{\varepsilon = 0} = \frac{t^{1 - \alpha}}{\Gamma(\beta + 1)}$. -/
theorem hasDerivAt_mPath_zero (α : ℝ) {β t : ℝ} (hβ : 0 < β) (ht : 0 < t) :
    HasDerivAt (mPath α β t) (t ^ (1 - α) / Real.Gamma (β + 1)) 0 := by
  have hin : HasDerivAt (fun ε : ℝ ↦ ε * t ^ (-α)) (t ^ (-α)) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (t ^ (-α))
  have hout : HasDerivAt (Real.mittagLefflerOne β) (Real.Gamma (β + 1))⁻¹ (0 * t ^ (-α)) := by
    rw [show Real.mittagLefflerOne β = Real.mittagLeffler β 1 from
      funext (Real.mittagLefflerOne_def β), zero_mul]
    have hd := Real.hasDerivAt_mittagLeffler hβ 1 0
    rwa [Real.prabhakar_zero] at hd
  have hcomp := (hout.comp 0 hin).const_mul t
  refine hcomp.congr_deriv ?_
  have hpow : t * t ^ (-α) = t ^ (1 - α) := by
    calc t * t ^ (-α) = t ^ (1 : ℝ) * t ^ (-α) := by rw [Real.rpow_one]
      _ = t ^ (1 - α) := (Real.rpow_add ht 1 (-α)).symm
  calc t * ((Real.Gamma (β + 1))⁻¹ * t ^ (-α)) = (t * t ^ (-α)) * (Real.Gamma (β + 1))⁻¹ := by ring
    _ = t ^ (1 - α) / Real.Gamma (β + 1) := by rw [hpow, div_eq_mul_inv]

/-- The $M$-difference quotient $\varepsilon^{-1} \cdot (f(t\,E_\beta(\varepsilon t^{-\alpha}))
- f(t))$. -/
@[expose] noncomputable def mDiffQuot (α β : ℝ) (f : ℝ → E) (t ε : ℝ) : E :=
  ε⁻¹ • (f (mPath α β t ε) - f t)

/-- Definitional unfolding formula for `mDiffQuot`. -/
theorem mDiffQuot_def (α β : ℝ) (f : ℝ → E) (t ε : ℝ) :
    mDiffQuot α β f t ε = ε⁻¹ • (f (mPath α β t ε) - f t) := rfl

/-- Pointwise evaluation formula for `mDiffQuot`. -/
@[simp, grind =] theorem mDiffQuot_apply (α β : ℝ) (f : ℝ → E) (t ε : ℝ) :
    mDiffQuot α β f t ε = ε⁻¹ • (f (mPath α β t ε) - f t) := rfl

/-- At $\varepsilon = 0$, `mDiffQuot` vanishes. -/
@[simp high] theorem mDiffQuot_zero (α β : ℝ) (f : ℝ → E) (t : ℝ) :
    mDiffQuot α β f t 0 = 0 := by
  simp [mDiffQuot_apply]

/-- Identification of `mDiffQuot` with the Mingarelli path difference quotient along `mPath α β`.
-/
theorem mDiffQuot_eq_pathDiffQuot (α β : ℝ) (f : ℝ → E) (t ε : ℝ) :
    mDiffQuot α β f t ε = pathDiffQuot (mPath α β) f t ε := rfl

/-- Scalar division form of `mDiffQuot` for real-valued functions. -/
theorem mDiffQuot_real_apply (α β : ℝ) (f : ℝ → ℝ) (t ε : ℝ) :
    mDiffQuot α β f t ε = (f (mPath α β t ε) - f t) / ε := by
  rw [mDiffQuot_apply, smul_eq_mul, div_eq_inv_mul]

end PathAndDiffQuot

/-! ### 2. Positive-Ray and Extended Local $M$-Differentiability -/

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `f : ℝ → E` has positive-ray local $M$-derivative `f'` of order `α` and index `β` at `t > 0`.
-/
@[expose] def HasMDerivAtPos (α β : ℝ) (f : ℝ → E) (f' : E) (t : ℝ) : Prop :=
  0 < t ∧ Tendsto (mDiffQuot α β f t) (nhdsWithin 0 {0}ᶜ) (nhds f')

/-- Definitional characterization of `HasMDerivAtPos`. -/
theorem hasMDerivAtPos_def {α β : ℝ} {f : ℝ → E} {f' : E} {t : ℝ} :
    HasMDerivAtPos α β f f' t ↔ 0 < t ∧ Tendsto (mDiffQuot α β f t) (𝓝[≠] 0) (𝓝 f') :=
  Iff.rfl

/-- Simp characterization of `HasMDerivAtPos`. -/
@[simp, grind =] theorem hasMDerivAtPos_iff {α β : ℝ} {f : ℝ → E} {f' : E} {t : ℝ} :
    HasMDerivAtPos α β f f' t ↔ 0 < t ∧ Tendsto (mDiffQuot α β f t) (𝓝[≠] 0) (𝓝 f') :=
  Iff.rfl

/-- Positivity of the base point `t` from `HasMDerivAtPos`. -/
theorem HasMDerivAtPos.pos {α β : ℝ} {f : ℝ → E} {f' : E} {t : ℝ}
    (h : HasMDerivAtPos α β f f' t) : 0 < t := h.1

/-- Limit characterization of `HasMDerivAtPos`. -/
theorem HasMDerivAtPos.tendsto {α β : ℝ} {f : ℝ → E} {f' : E} {t : ℝ}
    (h : HasMDerivAtPos α β f f' t) : Tendsto (mDiffQuot α β f t) (𝓝[≠] 0) (𝓝 f') := h.2

/-- Replace the derivative value of `HasMDerivAtPos` by an equal value. -/
theorem HasMDerivAtPos.congr_deriv {α β : ℝ} {f : ℝ → E} {f₁' f₂' : E} {t : ℝ}
    (h : HasMDerivAtPos α β f f₁' t) (heq : f₁' = f₂') :
    HasMDerivAtPos α β f f₂' t := heq ▸ h

/-- Uniqueness of the positive-ray local $M$-derivative at `t`. -/
theorem HasMDerivAtPos.unique {α β : ℝ} {f : ℝ → E} {f₁' f₂' : E} {t : ℝ}
    (h₁ : HasMDerivAtPos α β f f₁' t) (h₂ : HasMDerivAtPos α β f f₂' t) :
    f₁' = f₂' := tendsto_nhds_unique h₁.2 h₂.2

/-- Equivalence between `HasMDerivAtPos` and `HasPathDerivAt (mPath α β)` on `(0, ∞)`. -/
theorem hasMDerivAtPos_iff_hasPathDerivAt {α β : ℝ} {f : ℝ → E} {f' : E} {t : ℝ} :
    HasMDerivAtPos α β f f' t ↔ 0 < t ∧ HasPathDerivAt (mPath α β) f f' t :=
  Iff.rfl

/-- `f : ℝ → E` is positive-ray `(α, β)`-locally $M$-differentiable at `t`. -/
@[expose] def MDifferentiableAtPos (α β : ℝ) (f : ℝ → E) (t : ℝ) : Prop :=
  ∃ f' : E, HasMDerivAtPos α β f f' t

/-- Definitional characterization of `MDifferentiableAtPos`. -/
theorem mDifferentiableAtPos_def {α β : ℝ} {f : ℝ → E} {t : ℝ} :
    MDifferentiableAtPos α β f t ↔ ∃ f' : E, HasMDerivAtPos α β f f' t := Iff.rfl

/-- Equational characterization of `MDifferentiableAtPos` for `grind`. -/
@[grind =] theorem mDifferentiableAtPos_iff {α β : ℝ} {f : ℝ → E} {t : ℝ} :
    MDifferentiableAtPos α β f t ↔ ∃ f' : E, HasMDerivAtPos α β f f' t := Iff.rfl

/-- Witness of `MDifferentiableAtPos` from `HasMDerivAtPos`. -/
theorem HasMDerivAtPos.mDifferentiableAtPos {α β : ℝ} {f : ℝ → E} {f' : E} {t : ℝ}
    (h : HasMDerivAtPos α β f f' t) : MDifferentiableAtPos α β f t := ⟨f', h⟩

/-- Positivity of `t` from `MDifferentiableAtPos`. -/
theorem MDifferentiableAtPos.pos {α β : ℝ} {f : ℝ → E} {t : ℝ}
    (h : MDifferentiableAtPos α β f t) : 0 < t := h.choose_spec.pos

/-- Positive-ray local $M$-derivative of `f : ℝ → E` at `t`, with `0` fallback. -/
noncomputable def mDerivPos (α β : ℝ) (f : ℝ → E) (t : ℝ) : E := by
  classical exact if h : MDifferentiableAtPos α β f t then h.choose else 0

/-- Definitional unfolding formula for `mDerivPos`. -/
theorem mDerivPos_def (α β : ℝ) (f : ℝ → E) (t : ℝ)
    [Decidable (MDifferentiableAtPos α β f t)] :
    mDerivPos α β f t = if h : MDifferentiableAtPos α β f t then h.choose else 0 :=
  dite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- `mDerivPos α β f t` is the positive-ray local $M$-derivative when differentiable. -/
theorem MDifferentiableAtPos.hasMDerivAtPos {α β : ℝ} {f : ℝ → E} {t : ℝ}
    (h : MDifferentiableAtPos α β f t) :
    HasMDerivAtPos α β f (mDerivPos α β f t) t := by
  classical
  rw [mDerivPos_def, dite_eq_left h]
  exact h.choose_spec

/-- Any positive-ray local $M$-derivative `f'` of `f` at `t` equals `mDerivPos α β f t`. -/
theorem HasMDerivAtPos.mDerivPos {α β : ℝ} {f : ℝ → E} {f' : E} {t : ℝ}
    (h : HasMDerivAtPos α β f f' t) :
    mDerivPos α β f t = f' := h.mDifferentiableAtPos.hasMDerivAtPos.unique h

/-- Totalized fallback: `mDerivPos α β f t = 0` when not positive-ray $M$-differentiable. -/
theorem mDerivPos_zero_of_not_mDifferentiableAtPos {α β : ℝ} {f : ℝ → E} {t : ℝ}
    (h : ¬ MDifferentiableAtPos α β f t) :
    mDerivPos α β f t = 0 := by
  classical
  rw [mDerivPos_def, dite_eq_right h]

/-- `f : ℝ → E` has local $M$-derivative `f'` of order `α` and index `β` at `t ≥ 0` (via
`HasMDerivAtPos` for `t > 0` and via the right-hand limit at `t = 0`). -/
@[expose] def HasMDerivAt (α β : ℝ) (f : ℝ → E) (f' : E) (t : ℝ) : Prop :=
  if 0 < t then HasMDerivAtPos α β f f' t
  else if t = 0 then
    ∃ a > 0, (∀ s ∈ Set.Ioo 0 a, MDifferentiableAtPos α β f s) ∧
      Filter.Tendsto (mDerivPos α β f) (nhdsWithin 0 (Set.Ioi 0)) (nhds f')
  else False

/-- Definitional unfolding characterization of `HasMDerivAt`. -/
theorem hasMDerivAt_def {α β : ℝ} {f : ℝ → E} {f' : E} {t : ℝ} :
    HasMDerivAt α β f f' t ↔
      if 0 < t then HasMDerivAtPos α β f f' t
      else if t = 0 then
        ∃ a > 0, (∀ s ∈ Set.Ioo 0 a, MDifferentiableAtPos α β f s) ∧
          Filter.Tendsto (mDerivPos α β f) (𝓝[>] 0) (𝓝 f')
      else False := Iff.rfl

/-- Characterization of `HasMDerivAt` at strictly positive points `t > 0`. -/
theorem hasMDerivAt_of_pos {α β : ℝ} {f : ℝ → E} {f' : E} {t : ℝ} (ht : 0 < t) :
    HasMDerivAt α β f f' t ↔ HasMDerivAtPos α β f f' t := by
  rw [hasMDerivAt_def]; split_ifs; rfl

/-- Characterization of `HasMDerivAt` at the origin `t = 0`. -/
theorem hasMDerivAt_zero_iff {α β : ℝ} {f : ℝ → E} {f' : E} :
    HasMDerivAt α β f f' 0 ↔
      ∃ a > 0, (∀ s ∈ Set.Ioo 0 a, MDifferentiableAtPos α β f s) ∧
        Filter.Tendsto (mDerivPos α β f) (𝓝[>] 0) (𝓝 f') := by
  rw [hasMDerivAt_def]; split_ifs <;> simp_all

/-- `HasMDerivAt` is false for strictly negative `t < 0`. -/
theorem hasMDerivAt_of_neg {α β : ℝ} {f : ℝ → E} {f' : E} {t : ℝ} (ht : t < 0) :
    ¬ HasMDerivAt α β f f' t := by
  simp [hasMDerivAt_def, not_lt.mpr ht.le, ht.ne]

/-- Any base point `t` with `HasMDerivAt α β f f' t` satisfies `0 ≤ t`. -/
theorem HasMDerivAt.nonneg {α β : ℝ} {f : ℝ → E} {f' : E} {t : ℝ}
    (h : HasMDerivAt α β f f' t) : 0 ≤ t := by
  by_contra ht
  exact hasMDerivAt_of_neg (not_le.mp ht) h

/-- Convert `HasMDerivAt` at `t > 0` to `HasMDerivAtPos`. -/
theorem HasMDerivAt.hasMDerivAtPos {α β : ℝ} {f : ℝ → E} {f' : E} {t : ℝ}
    (ht : 0 < t) (h : HasMDerivAt α β f f' t) : HasMDerivAtPos α β f f' t :=
  (hasMDerivAt_of_pos ht).mp h

/-- Convert `HasMDerivAtPos` to `HasMDerivAt`. -/
theorem HasMDerivAtPos.hasMDerivAt {α β : ℝ} {f : ℝ → E} {f' : E} {t : ℝ}
    (h : HasMDerivAtPos α β f f' t) : HasMDerivAt α β f f' t :=
  (hasMDerivAt_of_pos h.pos).mpr h

/-- Replace the derivative value of `HasMDerivAt` by an equal value. -/
theorem HasMDerivAt.congr_deriv {α β : ℝ} {f : ℝ → E} {f₁' f₂' : E} {t : ℝ}
    (h : HasMDerivAt α β f f₁' t) (heq : f₁' = f₂') :
    HasMDerivAt α β f f₂' t := heq ▸ h

/-- Uniqueness of the local $M$-derivative at every `t : ℝ`. -/
theorem HasMDerivAt.unique {α β : ℝ} {f : ℝ → E} {f₁' f₂' : E} {t : ℝ}
    (h₁ : HasMDerivAt α β f f₁' t) (h₂ : HasMDerivAt α β f f₂' t) :
    f₁' = f₂' := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · exact False.elim (hasMDerivAt_of_neg ht h₁)
  · obtain ⟨_, _, _, ht₁⟩ := hasMDerivAt_zero_iff.mp h₁
    obtain ⟨_, _, _, ht₂⟩ := hasMDerivAt_zero_iff.mp h₂
    exact tendsto_nhds_unique ht₁ ht₂
  · exact (h₁.hasMDerivAtPos ht).unique (h₂.hasMDerivAtPos ht)

/-- `f : ℝ → E` is `(α, β)`-locally $M$-differentiable at `t`. -/
@[expose] def MDifferentiableAt (α β : ℝ) (f : ℝ → E) (t : ℝ) : Prop :=
  ∃ f' : E, HasMDerivAt α β f f' t

/-- Definitional characterization of `MDifferentiableAt`. -/
theorem mDifferentiableAt_def {α β : ℝ} {f : ℝ → E} {t : ℝ} :
    MDifferentiableAt α β f t ↔ ∃ f' : E, HasMDerivAt α β f f' t := Iff.rfl

/-- Equational characterization of `MDifferentiableAt` for `grind`. -/
@[grind =] theorem mDifferentiableAt_iff {α β : ℝ} {f : ℝ → E} {t : ℝ} :
    MDifferentiableAt α β f t ↔ ∃ f' : E, HasMDerivAt α β f f' t := Iff.rfl

/-- Witness of `MDifferentiableAt` from `HasMDerivAt`. -/
theorem HasMDerivAt.mDifferentiableAt {α β : ℝ} {f : ℝ → E} {f' : E} {t : ℝ}
    (h : HasMDerivAt α β f f' t) : MDifferentiableAt α β f t := ⟨f', h⟩

/-- Characterization of `MDifferentiableAt` at strictly positive points `t > 0`. -/
theorem mDifferentiableAt_of_pos {α β : ℝ} {f : ℝ → E} {t : ℝ} (ht : 0 < t) :
    MDifferentiableAt α β f t ↔ MDifferentiableAtPos α β f t :=
  ⟨fun ⟨_, h⟩ ↦ (h.hasMDerivAtPos ht).mDifferentiableAtPos,
   fun ⟨_, h⟩ ↦ h.hasMDerivAt.mDifferentiableAt⟩

/-- The local $M$-derivative ${}_i\mathcal{D}_M^{\alpha,\beta} f(t)$ on $[0, \infty)$, with `0`
fallback outside the domain of $M$-differentiability. -/
noncomputable def mDeriv (α β : ℝ) (f : ℝ → E) (t : ℝ) : E := by
  classical exact if h : MDifferentiableAt α β f t then h.choose else 0

/-- Definitional unfolding formula for `mDeriv`. -/
theorem mDeriv_def (α β : ℝ) (f : ℝ → E) (t : ℝ)
    [Decidable (MDifferentiableAt α β f t)] :
    mDeriv α β f t = if h : MDifferentiableAt α β f t then h.choose else 0 :=
  dite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- `mDeriv α β f t` is the local $M$-derivative when `MDifferentiableAt α β f t`. -/
theorem MDifferentiableAt.hasMDerivAt {α β : ℝ} {f : ℝ → E} {t : ℝ}
    (h : MDifferentiableAt α β f t) :
    HasMDerivAt α β f (mDeriv α β f t) t := by
  classical
  rw [mDeriv_def, dite_eq_left h]
  exact h.choose_spec

/-- Any local $M$-derivative `f'` of `f` at `t` equals `mDeriv α β f t`. -/
theorem HasMDerivAt.mDeriv {α β : ℝ} {f : ℝ → E} {f' : E} {t : ℝ}
    (h : HasMDerivAt α β f f' t) :
    mDeriv α β f t = f' := h.mDifferentiableAt.hasMDerivAt.unique h

/-- Totalized fallback: `mDeriv α β f t = 0` when not $M$-differentiable at `t`. -/
theorem mDeriv_zero_of_not_mDifferentiableAt {α β : ℝ} {f : ℝ → E} {t : ℝ}
    (h : ¬ MDifferentiableAt α β f t) :
    mDeriv α β f t = 0 := by
  classical
  rw [mDeriv_def, dite_eq_right h]

/-- Totalized fallback: `mDeriv α β f t = 0` for `t < 0`. -/
theorem mDeriv_zero_of_neg {α β : ℝ} {f : ℝ → E} {t : ℝ} (ht : t < 0) :
    mDeriv α β f t = 0 :=
  mDeriv_zero_of_not_mDifferentiableAt fun ⟨_, h⟩ ↦ hasMDerivAt_of_neg ht h

/-- On `(0, ∞)`, `mDeriv` agrees with `mDerivPos`. -/
theorem mDeriv_eq_mDerivPos {α β : ℝ} {f : ℝ → E} {t : ℝ} (ht : 0 < t) :
    mDeriv α β f t = mDerivPos α β f t := by
  by_cases h : MDifferentiableAtPos α β f t
  · exact h.hasMDerivAtPos.hasMDerivAt.mDeriv
  · rw [mDerivPos_zero_of_not_mDifferentiableAtPos h,
      mDeriv_zero_of_not_mDifferentiableAt (fun hc ↦ h ((mDifferentiableAt_of_pos ht).mp hc))]

/-- The $n$-th iterated local $M$-derivative $({}_i\mathcal{D}_M^{\alpha,\beta})^n f$. -/
@[expose] noncomputable def iteratedMDeriv (n : ℕ) (α β : ℝ) (f : ℝ → E) : ℝ → E :=
  (mDeriv α β)^[n] f

/-- Definitional unfolding formula for `iteratedMDeriv`. -/
theorem iteratedMDeriv_def (n : ℕ) (α β : ℝ) (f : ℝ → E) :
    iteratedMDeriv n α β f = (mDeriv α β)^[n] f := rfl

/-- Zeroth iterated local $M$-derivative is the function itself. -/
@[simp] theorem iteratedMDeriv_zero (α β : ℝ) (f : ℝ → E) :
    iteratedMDeriv 0 α β f = f := rfl

/-- First iterated local $M$-derivative equals `mDeriv`. -/
@[simp] theorem iteratedMDeriv_one (α β : ℝ) (f : ℝ → E) :
    iteratedMDeriv 1 α β f = mDeriv α β f := rfl

/-- Step recurrence `iteratedMDeriv (n + 1) α β f = mDeriv α β (iteratedMDeriv n α β f)`. -/
theorem iteratedMDeriv_succ_apply (n : ℕ) (α β : ℝ) (f : ℝ → E) :
    iteratedMDeriv (n + 1) α β f = mDeriv α β (iteratedMDeriv n α β f) :=
  Function.iterate_succ_apply' (mDeriv α β) n f

/-- Inner step recurrence `iteratedMDeriv (n + 1) α β f = iteratedMDeriv n α β (mDeriv α β f)`. -/
theorem iteratedMDeriv_succ_apply' (n : ℕ) (α β : ℝ) (f : ℝ → E) :
    iteratedMDeriv (n + 1) α β f = iteratedMDeriv n α β (mDeriv α β f) :=
  Function.iterate_succ_apply (mDeriv α β) n f

/-- Second iterated local $M$-derivative `iteratedMDeriv 2 α β f = mDeriv α β (mDeriv α β f)`. -/
theorem iteratedMDeriv_two (α β : ℝ) (f : ℝ → E) :
    iteratedMDeriv 2 α β f = mDeriv α β (mDeriv α β f) :=
  iteratedMDeriv_succ_apply 1 α β f

end Definitions

/-! ### 3. Derivative Bridge with Ordinary Differentiation -/

section Bridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma contDiff_mPath (α : ℝ) {β : ℝ} (hβ : 0 < β) (t : ℝ) :
    ContDiff ℝ ∞ (mPath α β t) := by
  have h1 : ContDiff ℝ ∞ (fun ε : ℝ ↦ ε * t ^ (-α)) := contDiff_id.mul contDiff_const
  exact contDiff_const.mul ((Real.contDiff_mittagLefflerOne hβ).comp h1)

private lemma mPath_local_inverse (α : ℝ) {β t : ℝ} (hβ : 0 < β) (ht : 0 < t) :
    ∃ g : ℝ → ℝ, g t = 0 ∧ ContinuousAt g t ∧
      (∀ᶠ y in 𝓝 t, mPath α β t (g y) = y) ∧ (∀ᶠ y in 𝓝[≠] t, g y ≠ 0) := by
  let v : ℝ := t ^ (1 - α) / Real.Gamma (β + 1)
  have hv_pos : 0 < v := div_pos (Real.rpow_pos_of_pos ht _) (Real.Gamma_pos_of_pos (by linarith))
  have hv_ne : v ≠ 0 := hv_pos.ne'
  have hd0 : HasDerivAt (mPath α β t) v 0 := hasDerivAt_mPath_zero α hβ ht
  have hs0 : HasStrictDerivAt (mPath α β t) v 0 :=
    ((contDiff_mPath α hβ t).contDiffAt (x := (0 : ℝ))).hasStrictDerivAt hd0 (by simp)
  let g := HasStrictDerivAt.localInverse (mPath α β t) v 0 hs0 hv_ne
  have hleft : g t = 0 := by
    have h0 := (HasStrictDerivAt.eventually_left_inverse hs0 hv_ne).self_of_nhds
    simpa only [mPath_zero_right] using h0
  have hright : ∀ᶠ y in 𝓝 t, mPath α β t (g y) = y := by
    have hr := HasStrictDerivAt.eventually_right_inverse hs0 hv_ne
    rwa [mPath_zero_right] at hr
  have hg_cont : ContinuousAt g t := by
    have hd_inv := HasStrictDerivAt.to_localInverse hs0 hv_ne
    rw [mPath_zero_right] at hd_inv
    exact hd_inv.hasDerivAt.continuousAt
  refine ⟨g, hleft, hg_cont, hright, ?_⟩
  refine eventually_nhdsWithin_iff.mpr ?_
  filter_upwards [hright] with y hy hyt hgy
  apply hyt
  calc y = mPath α β t (g y) := hy.symm
    _ = mPath α β t 0 := by rw [hgy]
    _ = t := mPath_zero_right α β t

/-- **Derivative Bridge on $(0, \infty)$**: for $t > 0$ and $\beta > 0$, $f : \mathbb{R} \to E$ has
local $M$-derivative $f'$ at $t$ if and only if $f$ has ordinary derivative
$\frac{\Gamma(\beta + 1)}{t^{1 - \alpha}} \cdot f'$ at $t$. -/
theorem hasMDerivAtPos_iff_hasDerivAt {α β : ℝ} {f : ℝ → E} {f' : E} {t : ℝ}
    (hβ : 0 < β) (ht : 0 < t) :
    HasMDerivAtPos α β f f' t ↔ HasDerivAt f ((Real.Gamma (β + 1) / t ^ (1 - α)) • f') t := by
  have hG_pos : 0 < Real.Gamma (β + 1) := Real.Gamma_pos_of_pos (by linarith)
  have ht_pos : 0 < t ^ (1 - α) := Real.rpow_pos_of_pos ht _
  have hG_ne : Real.Gamma (β + 1) ≠ 0 := hG_pos.ne'
  have ht_ne : t ^ (1 - α) ≠ 0 := ht_pos.ne'
  let v : ℝ := t ^ (1 - α) / Real.Gamma (β + 1)
  have hv_ne : v ≠ 0 := div_ne_zero ht_ne hG_ne
  refine ⟨fun h ↦ ?_, fun hf ↦ ?_⟩
  · have hm0 : HasDerivAt (mPath α β t) v 0 := hasDerivAt_mPath_zero α hβ ht
    have hslope_m : Tendsto (fun ε : ℝ ↦ ε⁻¹ * (mPath α β t ε - t)) (𝓝[≠] 0) (𝓝 v) := by
      have hs := hasDerivAt_iff_tendsto_slope_zero.mp hm0
      simpa only [mPath_zero_right, vsub_eq_sub, smul_eq_mul, zero_add] using hs
    have hslope_inv : Tendsto (fun ε : ℝ ↦ (ε⁻¹ * (mPath α β t ε - t))⁻¹) (𝓝[≠] 0) (𝓝 v⁻¹) :=
      hslope_m.inv₀ hv_ne
    have hcomp_slope : Tendsto (fun ε : ℝ ↦ slope f t (mPath α β t ε)) (𝓝[≠] 0) (𝓝 (v⁻¹ • f')) := by
      have hprod := hslope_inv.smul h.2
      refine hprod.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε0
      rw [slope_def_module, mDiffQuot_apply, smul_smul]
      congr 1
      field_simp [hε0]
      simpa only [mul_one] using mul_div_mul_left 1 (mPath α β t ε - t) hε0
    obtain ⟨g, hgt, hg_cont, hgm, hg_ne⟩ := mPath_local_inverse α hβ ht
    have hg_tendsto : Tendsto g (𝓝[≠] t) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨by simpa [hgt] using hg_cont.tendsto.mono_left nhdsWithin_le_nhds, hg_ne⟩
    have hf_slope : Tendsto (slope f t) (𝓝[≠] t) (𝓝 (v⁻¹ • f')) := by
      refine (hcomp_slope.comp hg_tendsto).congr' ?_
      filter_upwards [nhdsWithin_le_nhds hgm] with y hy
      simp only [Function.comp_apply, hy]
    have hv_inv : v⁻¹ = Real.Gamma (β + 1) / t ^ (1 - α) := inv_div _ _
    rw [hv_inv] at hf_slope
    exact hasDerivAt_iff_tendsto_slope.mpr hf_slope
  · refine ⟨ht, ?_⟩
    have hp := hasDerivAt_comp_hasPathDerivAt (hasDerivAt_mPath_zero α hβ ht)
      (mPath_zero_right α β t) hf
    rw [hasPathDerivAt_iff] at hp
    have hcancel : (t ^ (1 - α) / Real.Gamma (β + 1)) * (Real.Gamma (β + 1) / t ^ (1 - α)) = 1 :=
      (div_mul_div_cancel₀ hG_ne).trans (div_self ht_ne)
    rw [smul_smul, hcancel, one_smul] at hp
    exact hp

/-- Forward derivative bridge on $(0, \infty)$: ordinary differentiability implies local
$M$-differentiability with ${}_i\mathcal{D}_M^{\alpha,\beta} f(t) =
\frac{t^{1 - \alpha}}{\Gamma(\beta + 1)} \cdot f'(t)$. -/
theorem hasDerivAt_hasMDerivAtPos {α β : ℝ} {f : ℝ → E} {df : E} {t : ℝ}
    (hβ : 0 < β) (ht : 0 < t) (hf : HasDerivAt f df t) :
    HasMDerivAtPos α β f ((t ^ (1 - α) / Real.Gamma (β + 1)) • df) t := by
  refine (hasMDerivAtPos_iff_hasDerivAt hβ ht).mpr ?_
  have hG_ne : Real.Gamma (β + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have ht_ne : t ^ (1 - α) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
  have hcancel : (Real.Gamma (β + 1) / t ^ (1 - α)) * (t ^ (1 - α) / Real.Gamma (β + 1)) = 1 :=
    (div_mul_div_cancel₀ ht_ne).trans (div_self hG_ne)
  rw [smul_smul, hcancel, one_smul]
  exact hf

/-- Combined derivative bridge for `HasMDerivAt` on $(0, \infty)$. -/
theorem hasMDerivAt_iff_hasDerivAt {α β : ℝ} {f : ℝ → E} {f' : E} {t : ℝ}
    (hβ : 0 < β) (ht : 0 < t) :
    HasMDerivAt α β f f' t ↔ HasDerivAt f ((Real.Gamma (β + 1) / t ^ (1 - α)) • f') t :=
  (hasMDerivAt_of_pos ht).trans (hasMDerivAtPos_iff_hasDerivAt hβ ht)

/-- On $(0, \infty)$, `MDifferentiableAtPos` is equivalent to ordinary `DifferentiableAt ℝ`. -/
theorem mDifferentiableAtPos_iff_differentiableAt {α β : ℝ} {f : ℝ → E} {t : ℝ}
    (hβ : 0 < β) (ht : 0 < t) :
    MDifferentiableAtPos α β f t ↔ DifferentiableAt ℝ f t := by
  refine ⟨fun ⟨_, h⟩ ↦ ((hasMDerivAtPos_iff_hasDerivAt hβ ht).mp h).differentiableAt,
    fun h ↦ (hasDerivAt_hasMDerivAtPos hβ ht h.hasDerivAt).mDifferentiableAtPos⟩

/-- On $(0, \infty)$, `MDifferentiableAt` is equivalent to ordinary `DifferentiableAt ℝ`. -/
theorem mDifferentiableAt_iff_differentiableAt {α β : ℝ} {f : ℝ → E} {t : ℝ}
    (hβ : 0 < β) (ht : 0 < t) :
    MDifferentiableAt α β f t ↔ DifferentiableAt ℝ f t :=
  (mDifferentiableAt_of_pos ht).trans (mDifferentiableAtPos_iff_differentiableAt hβ ht)

/-- Evaluated bridge on $(0, \infty)$: `mDerivPos α β f t =
(t ^ (1 - α) / Real.Gamma (β + 1)) • deriv f t`. -/
theorem mDerivPos_eq_smul_deriv (α : ℝ) {β : ℝ} (f : ℝ → E) {t : ℝ}
    (hβ : 0 < β) (ht : 0 < t) :
    mDerivPos α β f t = (t ^ (1 - α) / Real.Gamma (β + 1)) • deriv f t := by
  by_cases hf : DifferentiableAt ℝ f t
  · exact (hasDerivAt_hasMDerivAtPos hβ ht hf.hasDerivAt).mDerivPos
  · rw [mDerivPos_zero_of_not_mDifferentiableAtPos
      (fun hc ↦ hf ((mDifferentiableAtPos_iff_differentiableAt hβ ht).mp hc)),
      deriv_zero_of_not_differentiableAt hf, smul_zero]

/-- Evaluated bridge on $(0, \infty)$: `mDeriv α β f t =
(t ^ (1 - α) / Real.Gamma (β + 1)) • deriv f t`. -/
theorem mDeriv_eq_smul_deriv (α : ℝ) {β : ℝ} (f : ℝ → E) {t : ℝ}
    (hβ : 0 < β) (ht : 0 < t) :
    mDeriv α β f t = (t ^ (1 - α) / Real.Gamma (β + 1)) • deriv f t := by
  rw [mDeriv_eq_mDerivPos ht, mDerivPos_eq_smul_deriv α f hβ ht]

/-- Scalar evaluated bridge on $(0, \infty)$: `mDeriv α β f t =
(t ^ (1 - α) / Real.Gamma (β + 1)) * deriv f t`. -/
theorem mDeriv_eq_mul_deriv (α : ℝ) {β : ℝ} (f : ℝ → ℝ) {t : ℝ}
    (hβ : 0 < β) (ht : 0 < t) :
    mDeriv α β f t = (t ^ (1 - α) / Real.Gamma (β + 1)) * deriv f t :=
  mDeriv_eq_smul_deriv α f hβ ht

/-- Sufficient criterion for `HasMDerivAt` at the origin $t = 0$: if $f$ is differentiable on
$(0, a)$ for some $a > 0$ and $s \mapsto \frac{s^{1 - \alpha}}{\Gamma(\beta + 1)} \cdot f'(s)$
tends to $f'$ as $s \to 0^+$, then `HasMDerivAt α β f f' 0`. -/
theorem hasMDerivAt_zero_of_continuousWithinAt_deriv {α β a : ℝ} {f : ℝ → E} {f' : E}
    (hβ : 0 < β) (ha : 0 < a) (hdiff : ∀ s ∈ Set.Ioo 0 a, DifferentiableAt ℝ f s)
    (htend : Tendsto (fun s : ℝ ↦ (s ^ (1 - α) / Real.Gamma (β + 1)) • deriv f s)
      (𝓝[>] 0) (𝓝 f')) :
    HasMDerivAt α β f f' 0 := by
  refine hasMDerivAt_zero_iff.mpr ⟨a, ha, ?_, ?_⟩
  · exact fun s hs ↦ (mDifferentiableAtPos_iff_differentiableAt hβ hs.1).mpr (hdiff s hs)
  · refine htend.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT ha] with s hs
    exact (mDerivPos_eq_smul_deriv α f hβ hs.1).symm

/-- Evaluated local $M$-derivative at the origin $t = 0$ from the right-hand limit of
$s \mapsto \frac{s^{1 - \alpha}}{\Gamma(\beta + 1)} \cdot f'(s)$. -/
theorem mDeriv_zero_of_continuousWithinAt_deriv {α β a : ℝ} {f : ℝ → E} {f' : E}
    (hβ : 0 < β) (ha : 0 < a) (hdiff : ∀ s ∈ Set.Ioo 0 a, DifferentiableAt ℝ f s)
    (htend : Tendsto (fun s : ℝ ↦ (s ^ (1 - α) / Real.Gamma (β + 1)) • deriv f s)
      (𝓝[>] 0) (𝓝 f')) :
    mDeriv α β f 0 = f' :=
  (hasMDerivAt_zero_of_continuousWithinAt_deriv hβ ha hdiff htend).mDeriv

end Bridge

/-! ### 4. Calculus Rules and Elementary Functions -/

section Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Constant functions have positive-ray local $M$-derivative `0` at every `t > 0`. -/
theorem hasMDerivAtPos_const (α β : ℝ) (c : E) {t : ℝ} (ht : 0 < t) :
    HasMDerivAtPos α β (fun _ ↦ c) 0 t :=
  ⟨ht, tendsto_const_nhds.congr fun ε ↦ by simp [mDiffQuot_apply]⟩

/-- Constant functions have local $M$-derivative `0` at every `t ≥ 0`. -/
theorem hasMDerivAt_const (α β : ℝ) (c : E) {t : ℝ} (ht : 0 ≤ t) :
    HasMDerivAt α β (fun _ ↦ c) 0 t := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · refine hasMDerivAt_zero_iff.mpr ⟨1, zero_lt_one, ?_, ?_⟩
    · exact fun s hs ↦ (hasMDerivAtPos_const α β c hs.1).mDifferentiableAtPos
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      exact ((hasMDerivAtPos_const α β c hs).mDerivPos).symm
  · exact (hasMDerivAtPos_const α β c hpos).hasMDerivAt

/-- The local $M$-derivative of a constant function is `0` everywhere on $\mathbb{R}$. -/
@[simp] theorem mDeriv_const (α β : ℝ) (c : E) (t : ℝ) :
    mDeriv α β (fun _ ↦ c) t = 0 := by
  by_cases ht : 0 ≤ t
  · exact (hasMDerivAt_const α β c ht).mDeriv
  · exact mDeriv_zero_of_neg (not_le.mp ht)

/-- Pointwise addition rule for `HasMDerivAtPos`. -/
theorem HasMDerivAtPos.add {α β : ℝ} {f g : ℝ → E} {f' g' : E} {t : ℝ}
    (hf : HasMDerivAtPos α β f f' t) (hg : HasMDerivAtPos α β g g' t) :
    HasMDerivAtPos α β (fun s ↦ f s + g s) (f' + g') t :=
  ⟨hf.pos, (hf.tendsto.add hg.tendsto).congr fun ε ↦ by
    simp only [mDiffQuot_apply, ← smul_add, add_sub_add_comm]⟩

/-- Pointwise subtraction rule for `HasMDerivAtPos`. -/
theorem HasMDerivAtPos.sub {α β : ℝ} {f g : ℝ → E} {f' g' : E} {t : ℝ}
    (hf : HasMDerivAtPos α β f f' t) (hg : HasMDerivAtPos α β g g' t) :
    HasMDerivAtPos α β (fun s ↦ f s - g s) (f' - g') t :=
  ⟨hf.pos, (hf.tendsto.sub hg.tendsto).congr fun ε ↦ by
    simp only [mDiffQuot_apply, ← smul_sub, sub_sub_sub_comm]⟩

/-- Pointwise negation rule for `HasMDerivAtPos`. -/
theorem HasMDerivAtPos.neg {α β : ℝ} {f : ℝ → E} {f' : E} {t : ℝ}
    (hf : HasMDerivAtPos α β f f' t) :
    HasMDerivAtPos α β (fun s ↦ -f s) (-f') t :=
  ⟨hf.pos, hf.tendsto.neg.congr fun ε ↦ by
    rw [mDiffQuot_apply, mDiffQuot_apply, ← smul_neg, neg_sub, neg_sub_neg]⟩

/-- Left scalar multiplication rule for `HasMDerivAtPos`. -/
theorem HasMDerivAtPos.const_smul {α β : ℝ} (c : ℝ) {f : ℝ → E} {f' : E} {t : ℝ}
    (hf : HasMDerivAtPos α β f f' t) :
    HasMDerivAtPos α β (fun s ↦ c • f s) (c • f') t :=
  ⟨hf.pos, (hf.tendsto.const_smul c).congr fun ε ↦ by
    simp only [mDiffQuot_apply, ← smul_sub, smul_comm c]⟩

/-- Left scalar multiplication rule for `HasMDerivAtPos` on `ℝ → ℝ`. -/
theorem HasMDerivAtPos.const_mul {α β : ℝ} (c : ℝ) {f : ℝ → ℝ} {f' t : ℝ}
    (hf : HasMDerivAtPos α β f f' t) :
    HasMDerivAtPos α β (fun s ↦ c * f s) (c * f') t := by
  simpa [smul_eq_mul] using hf.const_smul c

/-- Pointwise addition rule for `HasMDerivAt` at every `t : ℝ`. -/
theorem HasMDerivAt.add {α β : ℝ} {f g : ℝ → E} {f' g' : E} {t : ℝ}
    (hf : HasMDerivAt α β f f' t) (hg : HasMDerivAt α β g g' t) :
    HasMDerivAt α β (fun s ↦ f s + g s) (f' + g') t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · exact False.elim (hasMDerivAt_of_neg ht hf)
  · obtain ⟨a₁, ha₁, hd₁, ht₁⟩ := hasMDerivAt_zero_iff.mp hf
    obtain ⟨a₂, ha₂, hd₂, ht₂⟩ := hasMDerivAt_zero_iff.mp hg
    refine hasMDerivAt_zero_iff.mpr ⟨min a₁ a₂, lt_min ha₁ ha₂, ?_, ?_⟩
    · intro s hs
      exact ((hd₁ s ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩).hasMDerivAtPos.add
        (hd₂ s ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_right _ _)⟩).hasMDerivAtPos).mDifferentiableAtPos
    · refine (ht₁.add ht₂).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (lt_min ha₁ ha₂)] with s hs
      have h1 := (hd₁ s ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩).hasMDerivAtPos
      have h2 := (hd₂ s ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_right _ _)⟩).hasMDerivAtPos
      exact (h1.add h2).mDerivPos.symm
  · exact ((hf.hasMDerivAtPos ht).add (hg.hasMDerivAtPos ht)).hasMDerivAt

/-- Pointwise subtraction rule for `HasMDerivAt` at every `t : ℝ`. -/
theorem HasMDerivAt.sub {α β : ℝ} {f g : ℝ → E} {f' g' : E} {t : ℝ}
    (hf : HasMDerivAt α β f f' t) (hg : HasMDerivAt α β g g' t) :
    HasMDerivAt α β (fun s ↦ f s - g s) (f' - g') t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · exact False.elim (hasMDerivAt_of_neg ht hf)
  · obtain ⟨a₁, ha₁, hd₁, ht₁⟩ := hasMDerivAt_zero_iff.mp hf
    obtain ⟨a₂, ha₂, hd₂, ht₂⟩ := hasMDerivAt_zero_iff.mp hg
    refine hasMDerivAt_zero_iff.mpr ⟨min a₁ a₂, lt_min ha₁ ha₂, ?_, ?_⟩
    · intro s hs
      exact ((hd₁ s ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩).hasMDerivAtPos.sub
        (hd₂ s ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_right _ _)⟩).hasMDerivAtPos).mDifferentiableAtPos
    · refine (ht₁.sub ht₂).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (lt_min ha₁ ha₂)] with s hs
      have h1 := (hd₁ s ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩).hasMDerivAtPos
      have h2 := (hd₂ s ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_right _ _)⟩).hasMDerivAtPos
      exact (h1.sub h2).mDerivPos.symm
  · exact ((hf.hasMDerivAtPos ht).sub (hg.hasMDerivAtPos ht)).hasMDerivAt

/-- Pointwise negation rule for `HasMDerivAt` at every `t : ℝ`. -/
theorem HasMDerivAt.neg {α β : ℝ} {f : ℝ → E} {f' : E} {t : ℝ}
    (hf : HasMDerivAt α β f f' t) :
    HasMDerivAt α β (fun s ↦ -f s) (-f') t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · exact False.elim (hasMDerivAt_of_neg ht hf)
  · obtain ⟨a, ha, hd, htend⟩ := hasMDerivAt_zero_iff.mp hf
    refine hasMDerivAt_zero_iff.mpr ⟨a, ha, ?_, ?_⟩
    · exact fun s hs ↦ (hd s hs).hasMDerivAtPos.neg.mDifferentiableAtPos
    · refine htend.neg.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT ha] with s hs
      exact ((hd s hs).hasMDerivAtPos.neg.mDerivPos).symm
  · exact (hf.hasMDerivAtPos ht).neg.hasMDerivAt

/-- Left scalar multiplication rule for `HasMDerivAt` at every `t : ℝ`. -/
theorem HasMDerivAt.const_smul {α β : ℝ} (c : ℝ) {f : ℝ → E} {f' : E} {t : ℝ}
    (hf : HasMDerivAt α β f f' t) :
    HasMDerivAt α β (fun s ↦ c • f s) (c • f') t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · exact False.elim (hasMDerivAt_of_neg ht hf)
  · obtain ⟨a, ha, hd, htend⟩ := hasMDerivAt_zero_iff.mp hf
    refine hasMDerivAt_zero_iff.mpr ⟨a, ha, ?_, ?_⟩
    · exact fun s hs ↦ ((hd s hs).hasMDerivAtPos.const_smul c).mDifferentiableAtPos
    · refine (htend.const_smul c).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT ha] with s hs
      exact (((hd s hs).hasMDerivAtPos.const_smul c).mDerivPos).symm
  · exact ((hf.hasMDerivAtPos ht).const_smul c).hasMDerivAt

/-- Left scalar multiplication rule for `HasMDerivAt` on `ℝ → ℝ`. -/
theorem HasMDerivAt.const_mul {α β : ℝ} (c : ℝ) {f : ℝ → ℝ} {f' t : ℝ}
    (hf : HasMDerivAt α β f f' t) :
    HasMDerivAt α β (fun s ↦ c * f s) (c * f') t := by
  simpa [smul_eq_mul] using hf.const_smul c

/-- Additivity of `mDeriv` when both summands are $M$-differentiable at `t`. -/
theorem mDeriv_add {α β t : ℝ} {f g : ℝ → E}
    (hf : MDifferentiableAt α β f t) (hg : MDifferentiableAt α β g t) :
    mDeriv α β (fun s ↦ f s + g s) t = mDeriv α β f t + mDeriv α β g t :=
  (hf.hasMDerivAt.add hg.hasMDerivAt).mDeriv

/-- Subtraction rule for `mDeriv` when both terms are $M$-differentiable at `t`. -/
theorem mDeriv_sub {α β t : ℝ} {f g : ℝ → E}
    (hf : MDifferentiableAt α β f t) (hg : MDifferentiableAt α β g t) :
    mDeriv α β (fun s ↦ f s - g s) t = mDeriv α β f t - mDeriv α β g t :=
  (hf.hasMDerivAt.sub hg.hasMDerivAt).mDeriv

/-- Negation rule for `mDeriv`. -/
theorem mDeriv_neg {α β t : ℝ} {f : ℝ → E} (hf : MDifferentiableAt α β f t) :
    mDeriv α β (fun s ↦ -f s) t = -mDeriv α β f t :=
  hf.hasMDerivAt.neg.mDeriv

/-- Scalar multiplication rule for `mDeriv` on vector-valued functions. -/
theorem mDeriv_const_smul {α β c t : ℝ} {f : ℝ → E} (hf : MDifferentiableAt α β f t) :
    mDeriv α β (fun s ↦ c • f s) t = c • mDeriv α β f t :=
  (hf.hasMDerivAt.const_smul c).mDeriv

/-- Scalar multiplication rule for `mDeriv` on real-valued functions. -/
theorem mDeriv_const_mul {α β c t : ℝ} {f : ℝ → ℝ} (hf : MDifferentiableAt α β f t) :
    mDeriv α β (fun s ↦ c * f s) t = c * mDeriv α β f t :=
  (hf.hasMDerivAt.const_mul c).mDeriv

/-- `ℝ`-linearity of `mDeriv` on linear combinations `a • f s + b • g s`. -/
theorem mDeriv_linear_comb {α β a b t : ℝ} {f g : ℝ → E}
    (hf : MDifferentiableAt α β f t) (hg : MDifferentiableAt α β g t) :
    mDeriv α β (fun s ↦ a • f s + b • g s) t =
      a • mDeriv α β f t + b • mDeriv α β g t :=
  ((hf.hasMDerivAt.const_smul a).add (hg.hasMDerivAt.const_smul b)).mDeriv

/-- **Leibniz Product Rule** for `HasMDerivAtPos` on `(0, ∞)` when `β > 0`. -/
theorem HasMDerivAtPos.mul {α β : ℝ} {f g : ℝ → ℝ} {df dg t : ℝ} (hβ : 0 < β)
    (hf : HasMDerivAtPos α β f df t) (hg : HasMDerivAtPos α β g dg t) :
    HasMDerivAtPos α β (fun s ↦ f s * g s) (f t * dg + g t * df) t := by
  have ht : 0 < t := hf.pos
  refine (hasMDerivAtPos_iff_hasDerivAt hβ ht).mpr ?_
  convert ((hasMDerivAtPos_iff_hasDerivAt hβ ht).mp hf).mul
    ((hasMDerivAtPos_iff_hasDerivAt hβ ht).mp hg) using 1
  simp only [smul_eq_mul]; ring

/-- Evaluated Leibniz product rule for `mDeriv` at `t > 0` when `β > 0`. -/
theorem mDeriv_mul {α β : ℝ} {f g : ℝ → ℝ} {t : ℝ} (hβ : 0 < β) (ht : 0 < t)
    (hf : MDifferentiableAt α β f t) (hg : MDifferentiableAt α β g t) :
    mDeriv α β (fun s ↦ f s * g s) t =
      f t * mDeriv α β g t + g t * mDeriv α β f t :=
  ((hf.hasMDerivAt.hasMDerivAtPos ht).mul hβ
    (hg.hasMDerivAt.hasMDerivAtPos ht)).hasMDerivAt.mDeriv

/-- **Quotient Rule** for `HasMDerivAtPos` on `(0, ∞)` when `β > 0` and `g t ≠ 0`. -/
theorem HasMDerivAtPos.div {α β : ℝ} {f g : ℝ → ℝ} {df dg t : ℝ} (hβ : 0 < β)
    (hf : HasMDerivAtPos α β f df t) (hg : HasMDerivAtPos α β g dg t) (hg0 : g t ≠ 0) :
    HasMDerivAtPos α β (fun s ↦ f s / g s) ((g t * df - f t * dg) / (g t) ^ 2) t := by
  have ht : 0 < t := hf.pos
  refine (hasMDerivAtPos_iff_hasDerivAt hβ ht).mpr ?_
  convert ((hasMDerivAtPos_iff_hasDerivAt hβ ht).mp hf).div
    ((hasMDerivAtPos_iff_hasDerivAt hβ ht).mp hg) hg0 using 1
  simp only [smul_eq_mul]; ring

/-- Evaluated quotient rule for `mDeriv` at `t > 0` when `β > 0` and `g t ≠ 0`. -/
theorem mDeriv_div {α β : ℝ} {f g : ℝ → ℝ} {t : ℝ} (hβ : 0 < β) (ht : 0 < t)
    (hf : MDifferentiableAt α β f t) (hg : MDifferentiableAt α β g t) (hg0 : g t ≠ 0) :
    mDeriv α β (fun s ↦ f s / g s) t =
      (g t * mDeriv α β f t - f t * mDeriv α β g t) / (g t) ^ 2 :=
  ((hf.hasMDerivAt.hasMDerivAtPos ht).div hβ
    (hg.hasMDerivAt.hasMDerivAtPos ht) hg0).hasMDerivAt.mDeriv

/-- Power rule for `HasMDerivAtPos`: for $t > 0$ and $\beta > 0$,
${}_i\mathcal{D}_M^{\alpha,\beta}(s^a)(t) = \frac{a}{\Gamma(\beta + 1)} t^{a - \alpha}$. -/
theorem hasMDerivAtPos_rpow (α β a : ℝ) {t : ℝ} (hβ : 0 < β) (ht : 0 < t) :
    HasMDerivAtPos α β (fun s : ℝ ↦ s ^ a) ((a / Real.Gamma (β + 1)) * t ^ (a - α)) t := by
  have hd := hasDerivAt_hasMDerivAtPos (α := α) hβ ht
    (Real.hasDerivAt_rpow_const (x := t) (p := a) (Or.inl ht.ne'))
  rw [smul_eq_mul] at hd
  refine hd.congr_deriv ?_
  have hpow : t ^ (1 - α) * t ^ (a - 1) = t ^ (a - α) := by
    rw [← Real.rpow_add ht]; congr 1; ring
  calc (t ^ (1 - α) / Real.Gamma (β + 1)) * (a * t ^ (a - 1))
      = (a / Real.Gamma (β + 1)) * (t ^ (1 - α) * t ^ (a - 1)) := by ring
    _ = (a / Real.Gamma (β + 1)) * t ^ (a - α) := by rw [hpow]

/-- Evaluated power rule for `mDeriv`: for $t > 0$ and $\beta > 0$,
${}_i\mathcal{D}_M^{\alpha,\beta}(s^a)(t) = \frac{a}{\Gamma(\beta + 1)} t^{a - \alpha}$. -/
theorem mDeriv_rpow (α β a : ℝ) {t : ℝ} (hβ : 0 < β) (ht : 0 < t) :
    mDeriv α β (fun s : ℝ ↦ s ^ a) t = (a / Real.Gamma (β + 1)) * t ^ (a - α) :=
  (hasMDerivAtPos_rpow α β a hβ ht).hasMDerivAt.mDeriv

/-- Local $M$-derivative of $s \mapsto \sin(s^\alpha / \alpha)$ on $(0, \infty)$ for
$\alpha \ne 0$ and $\beta > 0$. -/
theorem hasMDerivAtPos_sin_rpow_div {α β t : ℝ} (hα : α ≠ 0) (hβ : 0 < β) (ht : 0 < t) :
    HasMDerivAtPos α β (fun s : ℝ ↦ Real.sin (s ^ α / α))
      (Real.cos (t ^ α / α) / Real.Gamma (β + 1)) t := by
  have hin : HasDerivAt (fun s : ℝ ↦ s ^ α / α) (t ^ (α - 1)) t := by
    have hp := (Real.hasDerivAt_rpow_const (p := α) (Or.inl ht.ne')).div_const α
    refine hp.congr_deriv ?_
    field_simp [hα]
  have hd := hasDerivAt_hasMDerivAtPos (α := α) hβ ht ((Real.hasDerivAt_sin (t ^ α / α)).comp t hin)
  rw [smul_eq_mul] at hd
  refine hd.congr_deriv ?_
  have hpow : t ^ (1 - α) * t ^ (α - 1) = 1 := by
    rw [← Real.rpow_add ht, sub_add_sub_cancel', sub_self, Real.rpow_zero]
  calc (t ^ (1 - α) / Real.Gamma (β + 1)) * (Real.cos (t ^ α / α) * t ^ (α - 1))
      = (Real.cos (t ^ α / α) / Real.Gamma (β + 1)) * (t ^ (1 - α) * t ^ (α - 1)) := by ring
    _ = Real.cos (t ^ α / α) / Real.Gamma (β + 1) := by rw [hpow, mul_one]

/-- Evaluated local $M$-derivative of $s \mapsto \sin(s^\alpha / \alpha)$ on $(0, \infty)$. -/
theorem mDeriv_sin_rpow_div {α β t : ℝ} (hα : α ≠ 0) (hβ : 0 < β) (ht : 0 < t) :
    mDeriv α β (fun s : ℝ ↦ Real.sin (s ^ α / α)) t =
      Real.cos (t ^ α / α) / Real.Gamma (β + 1) :=
  (hasMDerivAtPos_sin_rpow_div hα hβ ht).hasMDerivAt.mDeriv

/-- Local $M$-derivative of $s \mapsto \cos(s^\alpha / \alpha)$ on $(0, \infty)$ for
$\alpha \ne 0$ and $\beta > 0$. -/
theorem hasMDerivAtPos_cos_rpow_div {α β t : ℝ} (hα : α ≠ 0) (hβ : 0 < β) (ht : 0 < t) :
    HasMDerivAtPos α β (fun s : ℝ ↦ Real.cos (s ^ α / α))
      (-Real.sin (t ^ α / α) / Real.Gamma (β + 1)) t := by
  have hin : HasDerivAt (fun s : ℝ ↦ s ^ α / α) (t ^ (α - 1)) t := by
    have hp := (Real.hasDerivAt_rpow_const (p := α) (Or.inl ht.ne')).div_const α
    refine hp.congr_deriv ?_
    field_simp [hα]
  have hd := hasDerivAt_hasMDerivAtPos (α := α) hβ ht ((Real.hasDerivAt_cos (t ^ α / α)).comp t hin)
  rw [smul_eq_mul] at hd
  refine hd.congr_deriv ?_
  have hpow : t ^ (1 - α) * t ^ (α - 1) = 1 := by
    rw [← Real.rpow_add ht, sub_add_sub_cancel', sub_self, Real.rpow_zero]
  calc (t ^ (1 - α) / Real.Gamma (β + 1)) * (-Real.sin (t ^ α / α) * t ^ (α - 1))
      = (-Real.sin (t ^ α / α) / Real.Gamma (β + 1)) * (t ^ (1 - α) * t ^ (α - 1)) := by ring
    _ = -Real.sin (t ^ α / α) / Real.Gamma (β + 1) := by rw [hpow, mul_one]

/-- Evaluated local $M$-derivative of $s \mapsto \cos(s^\alpha / \alpha)$ on $(0, \infty)$. -/
theorem mDeriv_cos_rpow_div {α β t : ℝ} (hα : α ≠ 0) (hβ : 0 < β) (ht : 0 < t) :
    mDeriv α β (fun s : ℝ ↦ Real.cos (s ^ α / α)) t =
      -Real.sin (t ^ α / α) / Real.Gamma (β + 1) :=
  (hasMDerivAtPos_cos_rpow_div hα hβ ht).hasMDerivAt.mDeriv

/-- Local $M$-derivative of $s \mapsto \exp(s^\alpha / \alpha)$ on $(0, \infty)$ for
$\alpha \ne 0$ and $\beta > 0$. -/
theorem hasMDerivAtPos_exp_rpow_div {α β t : ℝ} (hα : α ≠ 0) (hβ : 0 < β) (ht : 0 < t) :
    HasMDerivAtPos α β (fun s : ℝ ↦ Real.exp (s ^ α / α))
      (Real.exp (t ^ α / α) / Real.Gamma (β + 1)) t := by
  have hin : HasDerivAt (fun s : ℝ ↦ s ^ α / α) (t ^ (α - 1)) t := by
    have hp := (Real.hasDerivAt_rpow_const (p := α) (Or.inl ht.ne')).div_const α
    refine hp.congr_deriv ?_
    field_simp [hα]
  have hd := hasDerivAt_hasMDerivAtPos (α := α) hβ ht ((Real.hasDerivAt_exp (t ^ α / α)).comp t hin)
  rw [smul_eq_mul] at hd
  refine hd.congr_deriv ?_
  have hpow : t ^ (1 - α) * t ^ (α - 1) = 1 := by
    rw [← Real.rpow_add ht, sub_add_sub_cancel', sub_self, Real.rpow_zero]
  calc (t ^ (1 - α) / Real.Gamma (β + 1)) * (Real.exp (t ^ α / α) * t ^ (α - 1))
      = (Real.exp (t ^ α / α) / Real.Gamma (β + 1)) * (t ^ (1 - α) * t ^ (α - 1)) := by ring
    _ = Real.exp (t ^ α / α) / Real.Gamma (β + 1) := by rw [hpow, mul_one]

/-- Evaluated local $M$-derivative of $s \mapsto \exp(s^\alpha / \alpha)$ on $(0, \infty)$. -/
theorem mDeriv_exp_rpow_div {α β t : ℝ} (hα : α ≠ 0) (hβ : 0 < β) (ht : 0 < t) :
    mDeriv α β (fun s : ℝ ↦ Real.exp (s ^ α / α)) t =
      Real.exp (t ^ α / α) / Real.Gamma (β + 1) :=
  (hasMDerivAtPos_exp_rpow_div hα hβ ht).hasMDerivAt.mDeriv

end Calculus

/-! ### 5. Scaled-Coordinate Substitution and Higher-Order $M$-Derivatives -/

section ScaledCoordinate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Canonical scaled coordinate $\xi_{\alpha,\beta}(t) = \frac{\Gamma(\beta + 1)}{\alpha}
t^\alpha$ straightening the local $M$-derivative into ordinary differentiation. -/
@[expose] noncomputable def mCoord (α β t : ℝ) : ℝ :=
  (Real.Gamma (β + 1) / α) * t ^ α

/-- Definitional unfolding formula for `mCoord`. -/
theorem mCoord_def (α β t : ℝ) :
    mCoord α β t = (Real.Gamma (β + 1) / α) * t ^ α := rfl

/-- Pointwise evaluation formula for `mCoord`. -/
@[simp, grind =] theorem mCoord_apply (α β t : ℝ) :
    mCoord α β t = (Real.Gamma (β + 1) / α) * t ^ α := rfl

/-- Ordinary derivative of `mCoord α β` at `t > 0` for `α ≠ 0`. -/
theorem hasDerivAt_mCoord {α t : ℝ} (β : ℝ) (hα : α ≠ 0) (ht : 0 < t) :
    HasDerivAt (mCoord α β) (Real.Gamma (β + 1) * t ^ (α - 1)) t := by
  have hd := (Real.hasDerivAt_rpow_const (p := α) (Or.inl ht.ne')).const_mul
    (Real.Gamma (β + 1) / α)
  refine hd.congr_deriv ?_
  field_simp [hα]

/-- **First-order scaled-coordinate substitution**: for $\alpha > 0$, $\beta > 0$, $t > 0$, and
$Y : \mathbb{R} \to E$ differentiable at $\xi_{\alpha,\beta}(t)$,
${}_i\mathcal{D}_M^{\alpha,\beta}(Y \circ \xi_{\alpha,\beta})(t) = Y'(\xi_{\alpha,\beta}(t))$. -/
theorem mDeriv_comp_mCoord {α β t : ℝ} {Y : ℝ → E} (hα : 0 < α) (hβ : 0 < β) (ht : 0 < t)
    (hY : DifferentiableAt ℝ Y (mCoord α β t)) :
    mDeriv α β (fun s ↦ Y (mCoord α β s)) t = deriv Y (mCoord α β t) := by
  have hG_ne : Real.Gamma (β + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hcomp : HasDerivAt (fun s ↦ Y (mCoord α β s))
      ((Real.Gamma (β + 1) * t ^ (α - 1)) • deriv Y (mCoord α β t)) t :=
    hY.hasDerivAt.scomp t (hasDerivAt_mCoord β hα.ne' ht)
  rw [mDeriv_eq_smul_deriv α _ hβ ht, hcomp.deriv, smul_smul]
  have hpow : t ^ (1 - α) * t ^ (α - 1) = 1 := by
    rw [← Real.rpow_add ht, sub_add_sub_cancel', sub_self, Real.rpow_zero]
  have hcoeff : (t ^ (1 - α) / Real.Gamma (β + 1)) * (Real.Gamma (β + 1) * t ^ (α - 1)) = 1 := by
    calc (t ^ (1 - α) / Real.Gamma (β + 1)) * (Real.Gamma (β + 1) * t ^ (α - 1))
        = (Real.Gamma (β + 1) / Real.Gamma (β + 1)) * (t ^ (1 - α) * t ^ (α - 1)) := by ring
      _ = 1 := by rw [div_self hG_ne, hpow, mul_one]
  rw [hcoeff, one_smul]

private lemma contDiffAt_one_iteratedDeriv {k : ℕ} {Y : ℝ → E} {x : ℝ}
    (hY : ContDiffAt ℝ (k + 1) Y x) :
    ContDiffAt ℝ 1 (iteratedDeriv k Y) x := by
  induction k generalizing Y with
  | zero => simpa using hY
  | succ k ih =>
    rw [iteratedDeriv_succ']
    apply ih
    obtain ⟨f', ⟨u, hu, hf'⟩, hf'_cd⟩ :=
      (contDiffAt_succ_iff_hasFDerivAt (n := k + 1)).mp hY
    have heq : deriv Y =ᶠ[𝓝 x] fun y ↦ f' y 1 := by
      filter_upwards [hu] with y hy
      exact (hf' y hy).hasDerivAt.deriv
    exact (hf'_cd.clm_apply contDiffAt_const).congr_of_eventuallyEq heq

/-- **Higher-order scaled-coordinate substitution**: for $\alpha > 0$, $\beta > 0$, $t > 0$, and
$Y \in C^k$ at $\xi_{\alpha,\beta}(t)$,
$({}_i\mathcal{D}_M^{\alpha,\beta})^k(Y \circ \xi_{\alpha,\beta})(t) =
Y^{(k)}(\xi_{\alpha,\beta}(t))$. -/
theorem iteratedMDeriv_comp_mCoord (k : ℕ) {α β t : ℝ} {Y : ℝ → E}
    (hα : 0 < α) (hβ : 0 < β) (ht : 0 < t)
    (hY : ContDiffAt ℝ k Y (mCoord α β t)) :
    iteratedMDeriv k α β (fun s ↦ Y (mCoord α β s)) t = iteratedDeriv k Y (mCoord α β t) := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [iteratedMDeriv_succ_apply]
    have hcont : ContinuousAt (mCoord α β) t := (hasDerivAt_mCoord β hα.ne' ht).continuousAt
    have hev_cd : ∀ᶠ y in 𝓝 (mCoord α β t), ContDiffAt ℝ (k + 1) Y y :=
      hY.eventually (by simp)
    have hev_eq : iteratedMDeriv k α β (fun s ↦ Y (mCoord α β s)) =ᶠ[𝓝 t]
        fun s ↦ iteratedDeriv k Y (mCoord α β s) := by
      filter_upwards [Ioi_mem_nhds ht, hcont.preimage_mem_nhds hev_cd] with s hs hYs
      change ContDiffAt ℝ (k + 1) Y (mCoord α β s) at hYs
      exact ih hs (hYs.of_le (Nat.cast_le.mpr (Nat.le_succ k)))
    have hderiv_eq : deriv (iteratedMDeriv k α β (fun s ↦ Y (mCoord α β s))) t =
        deriv (fun s ↦ iteratedDeriv k Y (mCoord α β s)) t :=
      hev_eq.deriv_eq
    rw [mDeriv_eq_smul_deriv α _ hβ ht, hderiv_eq, ← mDeriv_eq_smul_deriv α _ hβ ht,
      mDeriv_comp_mCoord hα hβ ht ((contDiffAt_one_iteratedDeriv hY).differentiableAt one_ne_zero),
      iteratedDeriv_succ]

end ScaledCoordinate

/-! ### 6. $M$-Integral, Fundamental Theorems of Calculus, and Integration by Parts -/

section Integral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The local $M$-integral ${}_M\mathcal{I}_a^{\alpha,\beta} f(t) = \Gamma(\beta + 1)
\int_a^t x^{\alpha - 1} f(x)\,\mathrm{d}x$. -/
@[expose] noncomputable def mIntegral (α β a : ℝ) (f : ℝ → E) (t : ℝ) : E :=
  Real.Gamma (β + 1) • ∫ x in a..t, x ^ (α - 1) • f x

/-- Definitional unfolding formula for `mIntegral`. -/
theorem mIntegral_def (α β a : ℝ) (f : ℝ → E) (t : ℝ) :
    mIntegral α β a f t = Real.Gamma (β + 1) • ∫ x in a..t, x ^ (α - 1) • f x := rfl

/-- Pointwise evaluation formula for `mIntegral`. -/
@[simp, grind =] theorem mIntegral_apply (α β a : ℝ) (f : ℝ → E) (t : ℝ) :
    mIntegral α β a f t = Real.Gamma (β + 1) • ∫ x in a..t, x ^ (α - 1) • f x := rfl

/-- At `t = a`, `mIntegral α β a f a = 0`. -/
@[simp high] theorem mIntegral_same (α β a : ℝ) (f : ℝ → E) :
    mIntegral α β a f a = 0 := by
  simp [mIntegral_apply]

/-- Additivity of `mIntegral`. -/
theorem mIntegral_add {α β a t : ℝ} {f g : ℝ → E}
    (hf : IntervalIntegrable (fun x ↦ x ^ (α - 1) • f x) volume a t)
    (hg : IntervalIntegrable (fun x ↦ x ^ (α - 1) • g x) volume a t) :
    mIntegral α β a (fun x ↦ f x + g x) t =
      mIntegral α β a f t + mIntegral α β a g t := by
  simp only [mIntegral_apply, smul_add]
  rw [intervalIntegral.integral_add hf hg, smul_add]

/-- Negation rule for `mIntegral`. -/
theorem mIntegral_neg (α β a : ℝ) (f : ℝ → E) (t : ℝ) :
    mIntegral α β a (fun x ↦ -f x) t = -mIntegral α β a f t := by
  simp only [mIntegral_apply, smul_neg, intervalIntegral.integral_neg]

/-- Scalar multiplication rule for `mIntegral`. -/
theorem mIntegral_const_smul (α β a c : ℝ) (f : ℝ → E) (t : ℝ) :
    mIntegral α β a (fun x ↦ c • f x) t = c • mIntegral α β a f t := by
  simp only [mIntegral_apply, smul_comm _ c]
  rw [intervalIntegral.integral_smul, smul_comm]

/-- `ℝ`-linearity of `mIntegral` on linear combinations `c₁ • f x + c₂ • g x`. -/
theorem mIntegral_linear_comb {α β a c₁ c₂ t : ℝ} {f g : ℝ → E}
    (hf : IntervalIntegrable (fun x ↦ x ^ (α - 1) • f x) volume a t)
    (hg : IntervalIntegrable (fun x ↦ x ^ (α - 1) • g x) volume a t) :
    mIntegral α β a (fun x ↦ c₁ • f x + c₂ • g x) t =
      c₁ • mIntegral α β a f t + c₂ • mIntegral α β a g t := by
  rw [mIntegral_add ((hf.smul c₁).congr fun x _ ↦ smul_comm c₁ _ _)
      ((hg.smul c₂).congr fun x _ ↦ smul_comm c₂ _ _),
    mIntegral_const_smul, mIntegral_const_smul]

private lemma continuousOn_rpow_sub_one_Ioi (α : ℝ) :
    ContinuousOn (fun x : ℝ ↦ x ^ (α - 1)) (Ioi 0) :=
  continuousOn_id.rpow_const fun _ hx ↦ Or.inl (mem_Ioi.mp hx).ne'

private lemma stronglyMeasurableAtFilter_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {w : ℝ → ℝ} {f : ℝ → F} {l : Filter ℝ} {μ : Measure ℝ}
    (hw : StronglyMeasurableAtFilter w l μ) (hf : StronglyMeasurableAtFilter f l μ) :
    StronglyMeasurableAtFilter (fun x ↦ w x • f x) l μ := by
  rcases hw with ⟨s₁, hs₁, hw₁⟩; rcases hf with ⟨s₂, hs₂, hf₂⟩
  exact ⟨s₁ ∩ s₂, inter_mem hs₁ hs₂,
    (hw₁.mono_set inter_subset_left).smul (hf₂.mono_set inter_subset_right)⟩

/-- **First Fundamental Theorem of Calculus for ${}_M\mathcal{I}_a^{\alpha,\beta}$** (integrable
form). -/
theorem hasMDerivAtPos_mIntegral_of_intervalIntegrable [CompleteSpace E] {α β a t : ℝ}
    {f : ℝ → E} (hβ : 0 < β) (ht : 0 < t)
    (hint : IntervalIntegrable (fun x ↦ x ^ (α - 1) • f x) volume a t)
    (hmeas : StronglyMeasurableAtFilter f (𝓝 t)) (hcont : ContinuousAt f t) :
    HasMDerivAtPos α β (mIntegral α β a f) (f t) t := by
  have hint_deriv : HasDerivAt (fun s ↦ ∫ x in a..s, x ^ (α - 1) • f x) (t ^ (α - 1) • f t) t :=
    intervalIntegral.integral_hasDerivAt_right hint
      (stronglyMeasurableAtFilter_smul
        ((continuousOn_rpow_sub_one_Ioi α).stronglyMeasurableAtFilter isOpen_Ioi t ht) hmeas)
      (((continuousOn_rpow_sub_one_Ioi α).continuousAt (Ioi_mem_nhds ht)).smul hcont)
  have hd := hasDerivAt_hasMDerivAtPos (α := α) hβ ht (hint_deriv.const_smul (Real.Gamma (β + 1)))
  refine hd.congr_deriv ?_
  have hG_ne : Real.Gamma (β + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hpow : t ^ (1 - α) * t ^ (α - 1) = 1 := by
    rw [← Real.rpow_add ht, sub_add_sub_cancel', sub_self, Real.rpow_zero]
  have hcoeff :
      (t ^ (1 - α) / Real.Gamma (β + 1)) * (Real.Gamma (β + 1) * t ^ (α - 1)) = 1 := by
    calc (t ^ (1 - α) / Real.Gamma (β + 1)) * (Real.Gamma (β + 1) * t ^ (α - 1))
        = (Real.Gamma (β + 1) / Real.Gamma (β + 1)) * (t ^ (1 - α) * t ^ (α - 1)) := by ring
      _ = 1 := by rw [div_self hG_ne, hpow, mul_one]
  rw [smul_smul, smul_smul, mul_assoc (t ^ (1 - α) / Real.Gamma (β + 1)), hcoeff, one_smul]

/-- **First Fundamental Theorem of Calculus for ${}_M\mathcal{I}_a^{\alpha,\beta}$** on
$[a, \infty)$ with $a \ge 0$ (including $a = 0$ via integrability of $x^{\alpha - 1}$ for
$\alpha > 0$). -/
theorem hasMDerivAtPos_mIntegral [CompleteSpace E] {α β a t : ℝ} {f : ℝ → E}
    (ha : 0 ≤ a) (hat : a < t) (hα : 0 < α) (hβ : 0 < β)
    (hf : ContinuousOn f (Ici a)) :
    HasMDerivAtPos α β (mIntegral α β a f) (f t) t := by
  have hint_rpow : IntervalIntegrable (fun x : ℝ ↦ x ^ (α - 1)) volume a t :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hf_uIcc : ContinuousOn f (uIcc a t) := by
    rw [uIcc_of_le hat.le]
    exact hf.mono Icc_subset_Ici_self
  exact hasMDerivAtPos_mIntegral_of_intervalIntegrable hβ (ha.trans_lt hat)
    (hint_rpow.smul_continuousOn hf_uIcc)
    ((hf.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t hat)
    (hf.continuousAt (Ici_mem_nhds hat))

/-- Evaluated First Fundamental Theorem of Calculus:
`mDeriv α β (mIntegral α β a f) t = f t` for $0 \le a < t$, $\alpha > 0$, $\beta > 0$. -/
theorem mDeriv_mIntegral [CompleteSpace E] {α β a t : ℝ} {f : ℝ → E}
    (ha : 0 ≤ a) (hat : a < t) (hα : 0 < α) (hβ : 0 < β)
    (hf : ContinuousOn f (Ici a)) :
    mDeriv α β (mIntegral α β a f) t = f t :=
  (hasMDerivAtPos_mIntegral ha hat hα hβ hf).hasMDerivAt.mDeriv

/-- **Second Fundamental Theorem of Calculus for ${}_M\mathcal{I}_a^{\alpha,\beta}$**:
`mIntegral α β a df b = f b - f a` for $0 < a \le b$ and $\beta > 0$. -/
theorem mIntegral_mDeriv_eq_sub [CompleteSpace E] {α β a b : ℝ} {f df : ℝ → E}
    (ha : 0 < a) (hab : a ≤ b) (hβ : 0 < β)
    (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ x ∈ Ioo a b, HasMDerivAtPos α β f (df x) x)
    (hint : IntervalIntegrable (fun x ↦ x ^ (α - 1) • df x) volume a b) :
    mIntegral α β a df b = f b - f a := by
  have hint' :
      IntervalIntegrable (fun x ↦ (Real.Gamma (β + 1) / x ^ (1 - α)) • df x) volume a b := by
    refine (hint.smul (Real.Gamma (β + 1))).congr fun x hx ↦ ?_
    rw [uIoc_of_le hab] at hx
    have hx_pos : 0 < x := ha.trans hx.1
    rw [Pi.smul_apply, smul_smul, div_eq_mul_inv, ← Real.rpow_neg hx_pos.le, neg_sub]
  have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont
    (fun x hx ↦ (hasMDerivAtPos_iff_hasDerivAt hβ (ha.trans hx.1)).mp (hderiv x hx)) hint'
  rw [mIntegral_apply, ← hsub, ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le hab] at hx
  have hx_pos : 0 < x := ha.trans_le hx.1
  rw [smul_smul, div_eq_mul_inv, ← Real.rpow_neg hx_pos.le, neg_sub]

/-- **Integration by Parts for the $M$-Integral and Local $M$-Derivative**: for $0 < a \le b$,
$\beta > 0$, and $C^1$ functions $f, g : \mathbb{R} \to \mathbb{R}$ on $[a, b]$,
${}_M\mathcal{I}_a^{\alpha,\beta}(f \cdot {}_i\mathcal{D}_M^{\alpha,\beta} g)(b) =
f(b)g(b) - f(a)g(a) - {}_M\mathcal{I}_a^{\alpha,\beta}(g \cdot {}_i\mathcal{D}_M^{\alpha,\beta}
f)(b)$. -/
theorem mIntegral_mul_mDeriv_eq_sub {α β a b : ℝ} {f g : ℝ → ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hβ : 0 < β)
    (hf : ∀ x ∈ Icc a b, DifferentiableAt ℝ f x)
    (hg : ∀ x ∈ Icc a b, DifferentiableAt ℝ g x)
    (hf' : ContinuousOn (deriv f) (Icc a b))
    (hg' : ContinuousOn (deriv g) (Icc a b)) :
    mIntegral α β a (fun x ↦ f x * mDeriv α β g x) b =
      f b * g b - f a * g a - mIntegral α β a (fun x ↦ g x * mDeriv α β f x) b := by
  have hG_ne : Real.Gamma (β + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hf_cont : ContinuousOn f (Icc a b) :=
    fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt
  have hg_cont : ContinuousOn g (Icc a b) :=
    fun x hx ↦ (hg x hx).continuousAt.continuousWithinAt
  have hint1 : IntervalIntegrable (fun x ↦ f x * deriv g x) volume a b :=
    (hf_cont.mul hg').intervalIntegrable_of_Icc hab
  have hint2 : IntervalIntegrable (fun x ↦ deriv f x * g x) volume a b :=
    (hf'.mul hg_cont).intervalIntegrable_of_Icc hab
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (hf_cont.mul hg_cont)
    (fun x hx ↦ ((hf x (Ioo_subset_Icc_self hx)).hasDerivAt).mul
      ((hg x (Ioo_subset_Icc_self hx)).hasDerivAt))
    (hint2.add hint1)
  have h1 : mIntegral α β a (fun x ↦ f x * mDeriv α β g x) b = ∫ x in a..b, f x * deriv g x := by
    rw [mIntegral_apply, smul_eq_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hab] at hx
    have hx_pos : 0 < x := ha.trans_le hx.1
    rw [mDeriv_eq_mul_deriv α g hβ hx_pos, smul_eq_mul]
    have hpow : x ^ (α - 1) * x ^ (1 - α) = 1 := by
      rw [← Real.rpow_add hx_pos, sub_add_sub_cancel', sub_self, Real.rpow_zero]
    calc Real.Gamma (β + 1) *
          (x ^ (α - 1) * (f x * ((x ^ (1 - α) / Real.Gamma (β + 1)) * deriv g x)))
        = (Real.Gamma (β + 1) / Real.Gamma (β + 1)) * (x ^ (α - 1) * x ^ (1 - α)) *
            (f x * deriv g x) := by ring
      _ = f x * deriv g x := by rw [div_self hG_ne, hpow, one_mul, one_mul]
  have h2 : mIntegral α β a (fun x ↦ g x * mDeriv α β f x) b = ∫ x in a..b, deriv f x * g x := by
    rw [mIntegral_apply, smul_eq_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hab] at hx
    have hx_pos : 0 < x := ha.trans_le hx.1
    rw [mDeriv_eq_mul_deriv α f hβ hx_pos, smul_eq_mul]
    have hpow : x ^ (α - 1) * x ^ (1 - α) = 1 := by
      rw [← Real.rpow_add hx_pos, sub_add_sub_cancel', sub_self, Real.rpow_zero]
    calc Real.Gamma (β + 1) *
          (x ^ (α - 1) * (g x * ((x ^ (1 - α) / Real.Gamma (β + 1)) * deriv f x)))
        = (Real.Gamma (β + 1) / Real.Gamma (β + 1)) * (x ^ (α - 1) * x ^ (1 - α)) *
            (deriv f x * g x) := by ring
      _ = deriv f x * g x := by rw [div_self hG_ne, hpow, one_mul, one_mul]
  have hint_sum := intervalIntegral.integral_add hint2 hint1
  rw [hftc, Pi.mul_apply, Pi.mul_apply] at hint_sum
  rw [h1, h2]
  linarith

end Integral

end FractionalCalculus
