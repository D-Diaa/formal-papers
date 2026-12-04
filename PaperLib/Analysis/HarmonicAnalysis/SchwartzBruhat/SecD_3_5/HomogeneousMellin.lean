module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_3_5.AnnihilatorParam
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_1.FourierTransform
public import PaperLib.NumberTheory.HeckeAnalytic.SecB_4_1P1.LogDecayChar
public import Mathlib.Analysis.MellinTransform

import Mathlib.Analysis.MellinInversion
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Kernel-Homogeneous Functions, Fiberwise Jump Averages, and Fourier–Mellin Reduction

This module develops the Fourier–Mellin reduction and fiberwise jump-average infrastructure for
$\chi_0|_{G_1}$-homogeneous functions on an $\mathbb{R}_{>0}$-modulated locally compact abelian
group $(G, |\cdot|_G, \tau)$ (`HarmonicAnalysis.SchwartzBruhat.ModulatedGroup`):

1. **$G_1$-homogeneity and section profiles**:
   `ModulatedGroup.IsKerHomogeneous`, `ModulatedGroup.charTwist` ($\psi(x) = \chi_0(x)\phi(x)$),
   `ModulatedGroup.sectionProfile` ($t \mapsto f(\tau(t))$ for $t > 0$ and $0$ for $t \le 0$), and
   equivalence between $\chi_0|_{G_1}$-homogeneity of $\phi$ and $G_1$-invariance of $\psi$.
2. **Fiberwise one-sided limits and jump-average redefinition**:
   `ModulatedGroup.fiberRightLim`, `ModulatedGroup.fiberLeftLim`, and `ModulatedGroup.fiberJumpAvg`
   redefine $\phi(\tau(t) g_1)$ as the arithmetic mean of its one-sided radial limits
   $\frac{1}{2}(\lim_{u \to t^+} \phi(\tau(u) g_1) + \lim_{u \to t^-} \phi(\tau(u) g_1))$.
   We prove agreement with $\phi$ away from the singularity fibers, almost-everywhere equality
   with respect to `M.haarMeasure` (hence invariance of the Fourier transform), preservation of
   $G_1$-homogeneity, and compatibility with `MeasureTheory.symmLimAvg` on the section profile.
3. **Fourier–Mellin factorization and $G_1$-orthogonality**:
   For $G_1$-invariant integrable $\psi$,
   $\widehat{\psi}(\chi) = (\int_{\mathbb{R}} \psi(\tau(e^u))\chi(\tau(e^u))\,\mathrm{d}u)
   (\int_{G_1} \chi(g_1)\,\mathrm{d}\mu_1(g_1))$,
   which vanishes whenever $\chi|_{G_1} \neq 1$ and equals $\mathcal{M}(\psi \circ \tau)(i r)$
   when $\chi = |\cdot|_G^{i r}$. Consequently, for $\chi_0|_{G_1}$-homogeneous integrable $\phi$,
   $\widehat{\phi}(\chi) = 0$ unless $\chi|_{G_1} = \chi_0|_{G_1}$, and
   $\widehat{\phi}(\chi_0 |\cdot|_G^{i r}) = \mathcal{M}((\chi_0\phi) \circ \tau)(i r)$.
4. **Regularity, super-exponential decay transfer, and automatic Haar integrability**:
   Multiplying the section profile of $\phi$ by $t \mapsto \chi_0(\tau(t))$ preserves
   `IsPiecewiseC1Pos` and `HasLogSuperExpDecay` and guarantees `Integrable ϕ M.haarMeasure` and
   `Integrable (charTwist χ₀ ϕ) M.haarMeasure`.

## Main declarations

* `HarmonicAnalysis.SchwartzBruhat.ModulatedGroup.IsKerHomogeneous`,
  `HarmonicAnalysis.SchwartzBruhat.ModulatedGroup.isKerHomogeneous_iff_mul`,
  `HarmonicAnalysis.SchwartzBruhat.ModulatedGroup.isKerHomogeneous_iff_charTwist_invariant`.
* `HarmonicAnalysis.SchwartzBruhat.ModulatedGroup.charTwist`,
  `HarmonicAnalysis.SchwartzBruhat.ModulatedGroup.sectionProfile`,
  `HarmonicAnalysis.SchwartzBruhat.ModulatedGroup.sectionProfile_charTwist_realNorm`.
* `HarmonicAnalysis.SchwartzBruhat.ModulatedGroup.fiberRightLim`,
  `HarmonicAnalysis.SchwartzBruhat.ModulatedGroup.fiberLeftLim`,
  `HarmonicAnalysis.SchwartzBruhat.ModulatedGroup.fiberJumpAvg`,
  `HarmonicAnalysis.SchwartzBruhat.ModulatedGroup.fiberJumpAvg_eq_of_continuousAt`,
  `HarmonicAnalysis.SchwartzBruhat.ModulatedGroup.charTwist_fiberJumpAvg_eq_symmLimAvg`,
  `HarmonicAnalysis.SchwartzBruhat.ModulatedGroup.isKerHomogeneous_fiberJumpAvg`,
  `HarmonicAnalysis.SchwartzBruhat.ModulatedGroup.fiberJumpAvg_ae_eq`,
  `HarmonicAnalysis.SchwartzBruhat.ModulatedGroup.fourierTransform_fiberJumpAvg`.
* `HarmonicAnalysis.SchwartzBruhat.ModulatedGroup.fourierTransform_eq_mul_ker_of_kerInvariant`,
  `HarmonicAnalysis.SchwartzBruhat.ModulatedGroup.fourierTransform_eq_zero_of_restrictKer_ne_one`,
  `HarmonicAnalysis.SchwartzBruhat.ModulatedGroup.fourierTransform_normImagChar_eq_mellin`,
  `HarmonicAnalysis.SchwartzBruhat.ModulatedGroup.fourierTransform_eq_zero_of_restrictKer_ne`,
  `HarmonicAnalysis.SchwartzBruhat.ModulatedGroup.fourierTransform_mul_normImagChar_eq_mellin`.
* `HarmonicAnalysis.SchwartzBruhat.ModulatedGroup.isPiecewiseC1Pos_sectionProfile_charTwist`,
  `HarmonicAnalysis.SchwartzBruhat.ModulatedGroup.hasLogSuperExpDecay_sectionProfile_charTwist`,
  `HarmonicAnalysis.SchwartzBruhat.ModulatedGroup.integrable_haarMeasure_of_piecewiseC1`,
  `HarmonicAnalysis.SchwartzBruhat.ModulatedGroup.integrable_charTwist_haarMeasure_of_piecewiseC1`.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Set Topology
open scoped ContDiff FourierTransform NNReal Real

namespace HarmonicAnalysis.SchwartzBruhat

namespace ModulatedGroup

/-! ### 1. Kernel homogeneity, character twist, and section profiles -/

section Homogeneity

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (M : ModulatedGroup G)

/-- A function `ϕ : G → ℂ` is `χ₀|_{G₁}`-homogeneous under the left-translation action of `M.ker`
if `ϕ (k⁻¹ * x) = (χ₀ k : ℂ) * ϕ x` for every `k : M.ker` and `x : G`. -/
def IsKerHomogeneous (χ₀ : PontryaginDual G) (ϕ : G → ℂ) : Prop :=
  ∀ (k : M.ker) (x : G), ϕ ((k : G)⁻¹ * x) = (χ₀ (k : G) : ℂ) * ϕ x

/-- Definitional unfolding of `ModulatedGroup.IsKerHomogeneous`. -/
theorem isKerHomogeneous_def (χ₀ : PontryaginDual G) (ϕ : G → ℂ) :
    M.IsKerHomogeneous χ₀ ϕ ↔
      ∀ (k : M.ker) (x : G), ϕ ((k : G)⁻¹ * x) = (χ₀ (k : G) : ℂ) * ϕ x := by
  rfl

omit [IsTopologicalGroup G] in
/-- Character-twisted function `ψ(x) = χ₀(x) * ϕ(x)`. -/
def charTwist (χ₀ : PontryaginDual G) (ϕ : G → ℂ) (x : G) : ℂ :=
  (χ₀ x : ℂ) * ϕ x

omit [IsTopologicalGroup G] in
/-- Definitional unfolding of `ModulatedGroup.charTwist`. -/
theorem charTwist_def (χ₀ : PontryaginDual G) (ϕ : G → ℂ) :
    charTwist χ₀ ϕ = fun x ↦ (χ₀ x : ℂ) * ϕ x := by
  rfl

omit [IsTopologicalGroup G] in
/-- Pointwise evaluation of `ModulatedGroup.charTwist`. -/
@[simp, grind =]
theorem charTwist_apply (χ₀ : PontryaginDual G) (ϕ : G → ℂ) (x : G) :
    charTwist χ₀ ϕ x = (χ₀ x : ℂ) * ϕ x := by
  rfl

/-- `M.IsKerHomogeneous χ₀ ϕ` is equivalent to `ϕ (k * x) = (χ₀ k : ℂ)⁻¹ * ϕ x` for all
`k : M.ker`, `x : G`. -/
theorem isKerHomogeneous_iff_mul (χ₀ : PontryaginDual G) (ϕ : G → ℂ) :
    M.IsKerHomogeneous χ₀ ϕ ↔
      ∀ (k : M.ker) (x : G), ϕ ((k : G) * x) = (χ₀ (k : G) : ℂ)⁻¹ * ϕ x := by
  rw [isKerHomogeneous_def]
  constructor
  · intro h k x
    have hk := h k⁻¹ x
    simp only [Subgroup.coe_inv, inv_inv, map_inv, Circle.coe_inv] at hk
    exact hk
  · intro h k x
    have hk := h k⁻¹ x
    simp only [Subgroup.coe_inv, map_inv, Circle.coe_inv, inv_inv] at hk
    exact hk

/-- `M.IsKerHomogeneous χ₀ ϕ` is equivalent to `M.ker`-invariance of `charTwist χ₀ ϕ`. -/
theorem isKerHomogeneous_iff_charTwist_invariant (χ₀ : PontryaginDual G) (ϕ : G → ℂ) :
    M.IsKerHomogeneous χ₀ ϕ ↔
      ∀ (k : M.ker) (x : G), charTwist χ₀ ϕ ((k : G) * x) = charTwist χ₀ ϕ x := by
  rw [isKerHomogeneous_iff_mul]
  constructor
  · intro h k x
    rw [charTwist_apply, charTwist_apply, h k x, map_mul, Circle.coe_mul]
    have hk0 : (χ₀ (k : G) : ℂ) ≠ 0 := Circle.coe_ne_zero _
    calc ((χ₀ (k : G) : ℂ) * (χ₀ x : ℂ)) * ((χ₀ (k : G) : ℂ)⁻¹ * ϕ x)
        = ((χ₀ (k : G) : ℂ) * (χ₀ (k : G) : ℂ)⁻¹) * ((χ₀ x : ℂ) * ϕ x) := by ring
      _ = (χ₀ x : ℂ) * ϕ x := by rw [mul_inv_cancel₀ hk0, one_mul]
  · intro h k x
    have hk := h k x
    rw [charTwist_apply, charTwist_apply, map_mul, Circle.coe_mul] at hk
    have hne : (χ₀ x : ℂ) ≠ 0 := Circle.coe_ne_zero _
    have hk0 : (χ₀ (k : G) : ℂ) ≠ 0 := Circle.coe_ne_zero _
    have hmul : (χ₀ x : ℂ) * ϕ ((k : G) * x) = (χ₀ x : ℂ) * ((χ₀ (k : G) : ℂ)⁻¹ * ϕ x) := by
      calc (χ₀ x : ℂ) * ϕ ((k : G) * x)
          = (χ₀ (k : G) : ℂ)⁻¹ * ((χ₀ (k : G) : ℂ) * (χ₀ x : ℂ) * ϕ ((k : G) * x)) := by
              rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hk0, one_mul]
        _ = (χ₀ (k : G) : ℂ)⁻¹ * ((χ₀ x : ℂ) * ϕ x) := by rw [hk]
        _ = (χ₀ x : ℂ) * ((χ₀ (k : G) : ℂ)⁻¹ * ϕ x) := by ring
    exact mul_left_cancel₀ hne hmul

/-- Kernel homogeneity depends only on the restriction of `χ₀` to `M.ker`. -/
theorem isKerHomogeneous_of_restrictKer_eq {χ₀ χ₁ : PontryaginDual G} {ϕ : G → ℂ}
    (heq : M.restrictKer χ₀ = M.restrictKer χ₁) (hϕ : M.IsKerHomogeneous χ₀ ϕ) :
    M.IsKerHomogeneous χ₁ ϕ := by
  intro k x
  have hk : χ₀ (k : G) = χ₁ (k : G) := by
    have := congrArg (fun f : PontryaginDual M.ker ↦ f k) heq
    simpa [M.restrictKer_apply] using this
  rw [← hk]
  exact hϕ k x

private lemma expPosReal_log_coe_unit (u : ℝ≥0ˣ) :
    expPosReal (Real.log ((u : ℝ≥0) : ℝ)) = u := by
  apply Units.ext
  apply NNReal.eq
  change Real.exp (Real.log ((u : ℝ≥0) : ℝ)) = ((u : ℝ≥0) : ℝ)
  exact Real.exp_log (NNReal.coe_pos.mpr u.ne_zero.bot_lt)

private lemma expPosReal_log_realNorm_eq (g : G) :
    expPosReal (Real.log (M.realNorm g)) = M.norm g :=
  expPosReal_log_coe_unit (M.norm g)

/-- The positive-ray section profile of `f : G → ℂ`: `t ↦ f (M.sectionHom t)` for `t > 0`
and `0` for `t ≤ 0`. -/
def sectionProfile (f : G → ℂ) (t : ℝ) : ℂ :=
  if 0 < t then f (M.sectionHom (expPosReal (Real.log t))) else 0

/-- Definitional unfolding of `ModulatedGroup.sectionProfile`. -/
theorem sectionProfile_def (f : G → ℂ) (t : ℝ) :
    M.sectionProfile f t = if 0 < t then f (M.sectionHom (expPosReal (Real.log t))) else 0 := by
  rfl

/-- On positive inputs `t = ((u : ℝ≥0) : ℝ)`, `M.sectionProfile f t = f (M.sectionHom u)`. -/
@[simp]
theorem sectionProfile_coe_unit (f : G → ℂ) (u : ℝ≥0ˣ) :
    M.sectionProfile f ((u : ℝ≥0) : ℝ) = f (M.sectionHom u) := by
  have hu : 0 < ((u : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr u.ne_zero.bot_lt
  simp only [sectionProfile_def, hu, ↓reduceIte, expPosReal_log_coe_unit]

/-- Evaluation of `M.sectionProfile f` at `Real.exp u`. -/
@[simp]
theorem sectionProfile_exp (f : G → ℂ) (u : ℝ) :
    M.sectionProfile f (Real.exp u) = f (M.sectionHom (expPosReal u)) := by
  simp only [sectionProfile_def, Real.exp_pos u, ↓reduceIte, Real.log_exp]

/-- Evaluation of `M.sectionProfile f` at `M.realNorm g`. -/
@[simp]
theorem sectionProfile_realNorm (f : G → ℂ) (g : G) :
    M.sectionProfile f (M.realNorm g) = f (M.sectionHom (M.norm g)) := by
  simp only [sectionProfile_def, M.realNorm_pos g, ↓reduceIte, M.expPosReal_log_realNorm_eq]

/-- Evaluation of `M.sectionProfile f` for `t ≤ 0`. -/
@[simp]
theorem sectionProfile_of_nonpos (f : G → ℂ) {t : ℝ} (ht : t ≤ 0) :
    M.sectionProfile f t = 0 := by
  simp only [sectionProfile_def, not_lt.mpr ht, ↓reduceIte]

/-- For a `M.ker`-invariant function `ψ`, `M.sectionProfile ψ (M.realNorm x) = ψ x`. -/
theorem sectionProfile_realNorm_of_kerInvariant {ψ : G → ℂ}
    (hψ : ∀ (k : M.ker) (x : G), ψ ((k : G) * x) = ψ x) (x : G) :
    M.sectionProfile ψ (M.realNorm x) = ψ x := by
  rw [M.sectionProfile_realNorm]
  have hx : x = ((M.splitEquiv x).1 : G) * M.sectionHom (M.norm x) := by
    have h1 := M.splitEquiv.symm_apply_apply x
    rw [M.splitEquiv_symm_apply, M.splitEquiv_snd] at h1
    exact h1.symm
  conv_rhs => rw [hx]
  exact (hψ (M.splitEquiv x).1 (M.sectionHom (M.norm x))).symm

/-- For a `χ₀|_{G₁}`-homogeneous function `ϕ`, `M.sectionProfile (charTwist χ₀ ϕ) (M.realNorm x) =
(χ₀ x : ℂ) * ϕ x`. -/
theorem sectionProfile_charTwist_realNorm {χ₀ : PontryaginDual G} {ϕ : G → ℂ}
    (hϕ : M.IsKerHomogeneous χ₀ ϕ) (x : G) :
    M.sectionProfile (charTwist χ₀ ϕ) (M.realNorm x) = (χ₀ x : ℂ) * ϕ x :=
  M.sectionProfile_realNorm_of_kerInvariant
    ((M.isKerHomogeneous_iff_charTwist_invariant χ₀ ϕ).mp hϕ) x

/-- Pointwise factorization of `ϕ` on `G` from `M.IsKerHomogeneous χ₀ ϕ`:
`ϕ (k * M.sectionHom t) = (χ₀ k : ℂ)⁻¹ * ϕ (M.sectionHom t)`. -/
theorem apply_mul_sectionHom_of_isKerHomogeneous {χ₀ : PontryaginDual G} {ϕ : G → ℂ}
    (hϕ : M.IsKerHomogeneous χ₀ ϕ) (k : M.ker) (t : ℝ≥0ˣ) :
    ϕ ((k : G) * M.sectionHom t) = (χ₀ (k : G) : ℂ)⁻¹ * ϕ (M.sectionHom t) :=
  (M.isKerHomogeneous_iff_mul χ₀ ϕ).mp hϕ k (M.sectionHom t)

end Homogeneity

/-! ### 2. Fiberwise one-sided limits and jump-average redefinition -/

section FiberJumpAvg

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (M : ModulatedGroup G)

/-- Fiberwise radial profile `t ↦ ϕ (M.sectionHom t * k)` along a kernel fiber `k : M.ker`. -/
private def fiberProfile (ϕ : G → ℂ) (k : M.ker) (t : ℝ) : ℂ :=
  if 0 < t then ϕ (M.sectionHom (expPosReal (Real.log t)) * (k : G)) else 0

/-- Right radial limit `lim_{t → |x|⁺} ϕ (τ(t) * g₁)` along the `M.ker`-fiber of `x`. -/
def fiberRightLim (ϕ : G → ℂ) (x : G) : ℂ :=
  rightLim (M.fiberProfile ϕ (M.splitEquiv x).1) (M.realNorm x)

/-- Definitional unfolding of `ModulatedGroup.fiberRightLim`. -/
theorem fiberRightLim_def (ϕ : G → ℂ) (x : G) :
    M.fiberRightLim ϕ x =
      rightLim (fun t : ℝ ↦ if 0 < t then
          ϕ (M.sectionHom (expPosReal (Real.log t)) * ((M.splitEquiv x).1 : G)) else 0)
        (M.realNorm x) := by
  rfl

/-- Left radial limit `lim_{t → |x|⁻} ϕ (τ(t) * g₁)` along the `M.ker`-fiber of `x`. -/
def fiberLeftLim (ϕ : G → ℂ) (x : G) : ℂ :=
  leftLim (M.fiberProfile ϕ (M.splitEquiv x).1) (M.realNorm x)

/-- Definitional unfolding of `ModulatedGroup.fiberLeftLim`. -/
theorem fiberLeftLim_def (ϕ : G → ℂ) (x : G) :
    M.fiberLeftLim ϕ x =
      leftLim (fun t : ℝ ↦ if 0 < t then
          ϕ (M.sectionHom (expPosReal (Real.log t)) * ((M.splitEquiv x).1 : G)) else 0)
        (M.realNorm x) := by
  rfl

/-- Arithmetic mean of the one-sided radial limits along the `M.ker`-fiber of `x`:
`fiberJumpAvg ϕ (τ(t) * g₁) = (lim_{u → t⁺} ϕ (τ(u) g₁) + lim_{u → t⁻} ϕ (τ(u) g₁)) / 2`. -/
def fiberJumpAvg (ϕ : G → ℂ) (x : G) : ℂ :=
  (M.fiberRightLim ϕ x + M.fiberLeftLim ϕ x) / 2

/-- Definitional unfolding of `ModulatedGroup.fiberJumpAvg`. -/
theorem fiberJumpAvg_def (ϕ : G → ℂ) (x : G) :
    M.fiberJumpAvg ϕ x = (M.fiberRightLim ϕ x + M.fiberLeftLim ϕ x) / 2 := by
  rfl

/-- At `x = M.sectionHom u * k` with `k : M.ker`, `M.fiberJumpAvg ϕ x` equals the symmetric
one-sided limit average of `t ↦ ϕ (M.sectionHom (expPosReal (Real.log t)) * k)` at `u`. -/
theorem fiberJumpAvg_sectionHom_mul (ϕ : G → ℂ) (u : ℝ≥0ˣ) (k : M.ker) :
    M.fiberJumpAvg ϕ (M.sectionHom u * (k : G)) =
      symmLimAvg (fun t : ℝ ↦ if 0 < t then
          ϕ (M.sectionHom (expPosReal (Real.log t)) * (k : G)) else 0)
        ((u : ℝ≥0) : ℝ) := by
  have hfst : (M.splitEquiv (M.sectionHom u * (k : G))).1 = k := by
    apply Subtype.ext
    rw [M.coe_splitEquiv_fst, map_mul, M.norm_sectionHom u, M.mem_ker_iff.mp k.2, mul_one,
      mul_comm (M.sectionHom u) (k : G), mul_inv_cancel_right]
  have hnorm : M.realNorm (M.sectionHom u * (k : G)) = ((u : ℝ≥0) : ℝ) := by
    rw [M.realNorm_mul, M.realNorm_sectionHom, (M.realNorm_eq_one_iff_mem_ker k.1).mpr k.2, mul_one]
  rw [fiberJumpAvg_def, fiberRightLim, fiberLeftLim, hfst, hnorm, symmLimAvg_apply]
  rfl

/-- For `M.IsKerHomogeneous χ₀ ϕ`, the fiberwise radial profile satisfies
`fiberProfile ϕ k t = (χ₀ k : ℂ)⁻¹ * M.sectionProfile ϕ t`. -/
private lemma fiberProfile_eq_inv_mul_sectionProfile {χ₀ : PontryaginDual G} {ϕ : G → ℂ}
    (hϕ : M.IsKerHomogeneous χ₀ ϕ) (k : M.ker) (t : ℝ) :
    M.fiberProfile ϕ k t = (χ₀ (k : G) : ℂ)⁻¹ * M.sectionProfile ϕ t := by
  unfold fiberProfile
  rw [M.sectionProfile_def]
  split_ifs with ht
  · rw [mul_comm, M.apply_mul_sectionHom_of_isKerHomogeneous hϕ k (expPosReal (Real.log t))]
  · simp

/-- Along the section `M.sectionHom`, every continuous unitary character `χ₀` has the form
`χ₀ (M.sectionHom (expPosReal (Real.log t))) = t^{i α}` for a unique real number `α`. -/
private lemma exists_section_char_phase (χ₀ : PontryaginDual G) :
    ∃ α : ℝ, ∀ t : ℝ, 0 < t →
      (χ₀ (M.sectionHom (expPosReal (Real.log t))) : ℂ) = (t : ℂ) ^ (Complex.I * (α : ℂ)) := by
  let ψ : ℝ≥0ˣ →ₜ* ℂˣ :=
    { toFun u := Units.mk0 (χ₀ (M.sectionHom u) : ℂ) (Circle.coe_ne_zero _)
      map_one' := Units.ext (by simp)
      map_mul' u₁ u₂ := Units.ext (by simp)
      continuous_toFun := Units.isEmbedding_val₀.continuous_iff.mpr
        (continuous_subtype_val.comp (χ₀.continuous.comp M.sectionHom.continuous)) }
  obtain ⟨s, hs, _⟩ := existsUnique_exp_of_continuousMonoidHom_posReal ψ
  have hs_re : s.re = 0 := by
    have h1 : ‖Complex.exp (s * (1 : ℂ))‖ = 1 := by
      have hψ1 := hs 1
      rw [Complex.ofReal_one] at hψ1
      rw [← hψ1]
      exact Circle.norm_coe _
    rw [mul_one, Complex.norm_exp] at h1
    exact Real.exp_injective (h1.trans Real.exp_zero.symm)
  set α : ℝ := s.im
  have hs_eq : s = Complex.I * (α : ℂ) := by
    apply Complex.ext <;> simp [hs_re, α]
  refine ⟨α, fun t ht ↦ ?_⟩
  have hval : (χ₀ (M.sectionHom (expPosReal (Real.log t))) : ℂ) =
      Complex.exp (s * (Real.log t : ℂ)) := hs (Real.log t)
  rw [hval, hs_eq, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne'),
    ← Complex.ofReal_log ht.le]
  congr 1
  ring

/-- For `M.IsKerHomogeneous χ₀ ϕ`, `M.fiberJumpAvg ϕ` equals `(χ₀ (splitEquiv x).1 : ℂ)⁻¹ *
symmLimAvg (M.sectionProfile ϕ) (M.realNorm x)` whenever `M.sectionProfile ϕ` admits one-sided
limits at `M.realNorm x`. -/
theorem fiberJumpAvg_eq_inv_mul_symmLimAvg {χ₀ : PontryaginDual G} {ϕ : G → ℂ}
    (hϕ : M.IsKerHomogeneous χ₀ ϕ) {x : G}
    (hR : ∃ l, Tendsto (M.sectionProfile ϕ) (𝓝[>] (M.realNorm x)) (𝓝 l))
    (hL : ∃ l, Tendsto (M.sectionProfile ϕ) (𝓝[<] (M.realNorm x)) (𝓝 l)) :
    M.fiberJumpAvg ϕ x =
      (χ₀ ((M.splitEquiv x).1 : G) : ℂ)⁻¹ * symmLimAvg (M.sectionProfile ϕ) (M.realNorm x) := by
  have hprof : M.fiberProfile ϕ (M.splitEquiv x).1 =
      fun t ↦ (χ₀ ((M.splitEquiv x).1 : G) : ℂ)⁻¹ * M.sectionProfile ϕ t :=
    funext fun t ↦ M.fiberProfile_eq_inv_mul_sectionProfile hϕ (M.splitEquiv x).1 t
  rw [fiberJumpAvg_def, fiberRightLim, fiberLeftLim, hprof, ← symmLimAvg_apply]
  exact symmLimAvg_mul_of_continuousAt continuousAt_const hR hL

/-- At any point `x : G` where `M.sectionProfile ϕ` is continuous at `M.realNorm x`,
`M.fiberJumpAvg ϕ x = ϕ x` (for `χ₀|_{G₁}`-homogeneous `ϕ`). -/
theorem fiberJumpAvg_eq_of_continuousAt {χ₀ : PontryaginDual G} {ϕ : G → ℂ}
    (hϕ : M.IsKerHomogeneous χ₀ ϕ) {x : G}
    (hcont : ContinuousAt (M.sectionProfile ϕ) (M.realNorm x)) :
    M.fiberJumpAvg ϕ x = ϕ x := by
  have hR : ∃ l, Tendsto (M.sectionProfile ϕ) (𝓝[>] (M.realNorm x)) (𝓝 l) :=
    ⟨M.sectionProfile ϕ (M.realNorm x), hcont.tendsto.mono_left nhdsWithin_le_nhds⟩
  have hL : ∃ l, Tendsto (M.sectionProfile ϕ) (𝓝[<] (M.realNorm x)) (𝓝 l) :=
    ⟨M.sectionProfile ϕ (M.realNorm x), hcont.tendsto.mono_left nhdsWithin_le_nhds⟩
  rw [M.fiberJumpAvg_eq_inv_mul_symmLimAvg hϕ hR hL, symmLimAvg_eq_of_continuousAt hcont,
    M.sectionProfile_realNorm, ← M.apply_mul_sectionHom_of_isKerHomogeneous hϕ (M.splitEquiv x).1
      (M.norm x)]
  have hx : ((M.splitEquiv x).1 : G) * M.sectionHom (M.norm x) = x := by
    have h1 := M.splitEquiv.symm_apply_apply x
    rw [M.splitEquiv_symm_apply, M.splitEquiv_snd] at h1
    exact h1
  rw [hx]

/-- `M.fiberJumpAvg ϕ` commutes with the character twist `χ₀` and `MeasureTheory.symmLimAvg`:
`(χ₀ x : ℂ) * M.fiberJumpAvg ϕ x = symmLimAvg (M.sectionProfile (charTwist χ₀ ϕ)) (M.realNorm x)`.
-/
theorem charTwist_fiberJumpAvg_eq_symmLimAvg {χ₀ : PontryaginDual G} {ϕ : G → ℂ}
    (hϕ : M.IsKerHomogeneous χ₀ ϕ) {x : G}
    (hR : ∃ l, Tendsto (M.sectionProfile ϕ) (𝓝[>] (M.realNorm x)) (𝓝 l))
    (hL : ∃ l, Tendsto (M.sectionProfile ϕ) (𝓝[<] (M.realNorm x)) (𝓝 l)) :
    (χ₀ x : ℂ) * M.fiberJumpAvg ϕ x =
      symmLimAvg (M.sectionProfile (charTwist χ₀ ϕ)) (M.realNorm x) := by
  obtain ⟨α, hα⟩ := M.exists_section_char_phase χ₀
  have hct : ContinuousAt (fun t : ℝ ↦ (t : ℂ) ^ (Complex.I * (α : ℂ))) (M.realNorm x) :=
    Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr (M.realNorm_ne_zero x))
  have hprof_ev : M.sectionProfile (charTwist χ₀ ϕ) =ᶠ[𝓝 (M.realNorm x)]
      fun t : ℝ ↦ (t : ℂ) ^ (Complex.I * (α : ℂ)) * M.sectionProfile ϕ t := by
    filter_upwards [Ioi_mem_nhds (M.realNorm_pos x)] with t ht
    have ht0 : 0 < t := ht
    simp only [M.sectionProfile_def, ht0, ↓reduceIte, charTwist_apply, hα t ht0]
  have hR_eq : rightLim (M.sectionProfile (charTwist χ₀ ϕ)) (M.realNorm x) =
      rightLim (fun t : ℝ ↦ (t : ℂ) ^ (Complex.I * (α : ℂ)) * M.sectionProfile ϕ t)
        (M.realNorm x) := by
    have hR1 : Tendsto (fun t : ℝ ↦ (t : ℂ) ^ (Complex.I * (α : ℂ)) * M.sectionProfile ϕ t)
        (𝓝[>] (M.realNorm x))
        (𝓝 ((M.realNorm x : ℂ) ^ (Complex.I * (α : ℂ)) *
          rightLim (M.sectionProfile ϕ) (M.realNorm x))) :=
      (hct.tendsto.mono_left nhdsWithin_le_nhds).mul (tendsto_rightLim_of_tendsto hR)
    have hR2 := hR1.congr' ((hprof_ev.filter_mono nhdsWithin_le_nhds).symm)
    rw [rightLim_eq_of_tendsto hR2, rightLim_eq_of_tendsto hR1]
  have hL_eq : leftLim (M.sectionProfile (charTwist χ₀ ϕ)) (M.realNorm x) =
      leftLim (fun t : ℝ ↦ (t : ℂ) ^ (Complex.I * (α : ℂ)) * M.sectionProfile ϕ t)
        (M.realNorm x) := by
    have hL1 : Tendsto (fun t : ℝ ↦ (t : ℂ) ^ (Complex.I * (α : ℂ)) * M.sectionProfile ϕ t)
        (𝓝[<] (M.realNorm x))
        (𝓝 ((M.realNorm x : ℂ) ^ (Complex.I * (α : ℂ)) *
          leftLim (M.sectionProfile ϕ) (M.realNorm x))) :=
      (hct.tendsto.mono_left nhdsWithin_le_nhds).mul (tendsto_leftLim_of_tendsto hL)
    have hL2 := hL1.congr' ((hprof_ev.filter_mono nhdsWithin_le_nhds).symm)
    rw [leftLim_eq_of_tendsto hL2, leftLim_eq_of_tendsto hL1]
  have hsymm : symmLimAvg (M.sectionProfile (charTwist χ₀ ϕ)) (M.realNorm x) =
      (M.realNorm x : ℂ) ^ (Complex.I * (α : ℂ)) *
        symmLimAvg (M.sectionProfile ϕ) (M.realNorm x) := by
    rw [symmLimAvg_apply, hR_eq, hL_eq, ← symmLimAvg_apply,
      symmLimAvg_mul_of_continuousAt hct hR hL]
  have hx : x = ((M.splitEquiv x).1 : G) * M.sectionHom (M.norm x) := by
    have h1 := M.splitEquiv.symm_apply_apply x
    rw [M.splitEquiv_symm_apply, M.splitEquiv_snd] at h1
    exact h1.symm
  have hχx_mul : (χ₀ x : ℂ) =
      (χ₀ ((M.splitEquiv x).1 : G) : ℂ) * (χ₀ (M.sectionHom (M.norm x)) : ℂ) := by
    conv_lhs => rw [hx]
    rw [map_mul, Circle.coe_mul]
  have hχx : (χ₀ x : ℂ) * (χ₀ ((M.splitEquiv x).1 : G) : ℂ)⁻¹ =
      (M.realNorm x : ℂ) ^ (Complex.I * (α : ℂ)) := by
    rw [hχx_mul]
    have hne : (χ₀ ((M.splitEquiv x).1 : G) : ℂ) ≠ 0 := Circle.coe_ne_zero _
    calc (χ₀ ((M.splitEquiv x).1 : G) : ℂ) * (χ₀ (M.sectionHom (M.norm x)) : ℂ) *
            (χ₀ ((M.splitEquiv x).1 : G) : ℂ)⁻¹
        = ((χ₀ ((M.splitEquiv x).1 : G) : ℂ) * (χ₀ ((M.splitEquiv x).1 : G) : ℂ)⁻¹) *
            (χ₀ (M.sectionHom (M.norm x)) : ℂ) := by ring
      _ = (χ₀ (M.sectionHom (M.norm x)) : ℂ) := by rw [mul_inv_cancel₀ hne, one_mul]
      _ = (M.realNorm x : ℂ) ^ (Complex.I * (α : ℂ)) := by
          rw [← M.expPosReal_log_realNorm_eq x]
          exact hα (M.realNorm x) (M.realNorm_pos x)
  rw [M.fiberJumpAvg_eq_inv_mul_symmLimAvg hϕ hR hL, ← mul_assoc, hχx, hsymm]

/-- `M.fiberJumpAvg` preserves `M.IsKerHomogeneous χ₀` whenever `M.sectionProfile ϕ` admits
one-sided limits at every `t > 0`. -/
theorem isKerHomogeneous_fiberJumpAvg {χ₀ : PontryaginDual G} {ϕ : G → ℂ}
    (hϕ : M.IsKerHomogeneous χ₀ ϕ)
    (hR : ∀ t > 0, ∃ l, Tendsto (M.sectionProfile ϕ) (𝓝[>] t) (𝓝 l))
    (hL : ∀ t > 0, ∃ l, Tendsto (M.sectionProfile ϕ) (𝓝[<] t) (𝓝 l)) :
    M.IsKerHomogeneous χ₀ (M.fiberJumpAvg ϕ) := by
  rw [M.isKerHomogeneous_iff_charTwist_invariant]
  intro k x
  rw [charTwist_apply, charTwist_apply,
    M.charTwist_fiberJumpAvg_eq_symmLimAvg hϕ (hR _ (M.realNorm_pos _)) (hL _ (M.realNorm_pos _)),
    M.charTwist_fiberJumpAvg_eq_symmLimAvg hϕ (hR _ (M.realNorm_pos _)) (hL _ (M.realNorm_pos _)),
    M.realNorm_mul, (M.realNorm_eq_one_iff_mem_ker k.1).mpr k.2, one_mul]

/-- If `M.sectionProfile ϕ` is piecewise `C¹` away from a finite set `S : Finset ℝ`, then
`M.fiberJumpAvg ϕ =ᵐ[M.haarMeasure] ϕ`. -/
theorem fiberJumpAvg_ae_eq [MeasurableSpace G] [BorelSpace G]
    {χ₀ : PontryaginDual G} {ϕ : G → ℂ} {S : Finset ℝ}
    (hϕ : M.IsKerHomogeneous χ₀ ϕ) (hreg : IsPiecewiseC1Pos (M.sectionProfile ϕ) S) :
    M.fiberJumpAvg ϕ =ᵐ[M.haarMeasure] ϕ := by
  let E : Set ℝ := Real.log '' (S : Set ℝ)
  have hE_zero : volume E = 0 := (S.finite_toSet.image Real.log).countable.measure_zero volume
  have hmeas_log : Measurable (fun g : G ↦ Real.log (M.realNorm g)) :=
    (M.continuous_realNorm.log M.realNorm_ne_zero).measurable
  have hE_meas : MeasurableSet E := (S.finite_toSet.image Real.log).measurableSet
  have hpre_zero : M.haarMeasure ((fun g : G ↦ Real.log (M.realNorm g)) ⁻¹' E) = 0 := by
    rw [← Measure.map_apply hmeas_log hE_meas, M.haarMeasure_map_logNorm, hE_zero]
  rw [Filter.EventuallyEq, ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) hpre_zero
  by_contra hnot
  apply hx
  have hxnotS : M.realNorm x ∉ (S : Set ℝ) := fun hmem ↦
    hnot ⟨M.realNorm x, hmem, rfl⟩
  have hopen : IsOpen (Ioi (0 : ℝ) \ (S : Set ℝ)) := isOpen_Ioi.sdiff S.finite_toSet.isClosed
  have hcont : ContinuousAt (M.sectionProfile ϕ) (M.realNorm x) :=
    hreg.contDiffOn.continuousOn.continuousAt (hopen.mem_nhds ⟨M.realNorm_pos x, hxnotS⟩)
  exact M.fiberJumpAvg_eq_of_continuousAt hϕ hcont

/-- Redefining `ϕ` on the finitely many singularity fibers via `M.fiberJumpAvg` leaves its
Fourier transform unchanged. -/
theorem fourierTransform_fiberJumpAvg [MeasurableSpace G] [BorelSpace G]
    {χ₀ : PontryaginDual G} {ϕ : G → ℂ} {S : Finset ℝ}
    (hϕ : M.IsKerHomogeneous χ₀ ϕ) (hreg : IsPiecewiseC1Pos (M.sectionProfile ϕ) S)
    (χ : PontryaginDual G) :
    fourierTransform M.haarMeasure (M.fiberJumpAvg ϕ) χ =
      fourierTransform M.haarMeasure ϕ χ :=
  fourierTransform_congr_ae (M.fiberJumpAvg_ae_eq hϕ hreg) χ

end FiberJumpAvg

/-! ### 3. Regularity transfer, Haar integrability, and Fourier–Mellin reduction -/

section FourierMellinReduction

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (M : ModulatedGroup G)

/-- `M.sectionProfile (charTwist χ₀ ϕ)` agrees on `(0, ∞)` with
`t ↦ (t : ℂ) ^ (i α) * M.sectionProfile ϕ t` for the real phase `α` of `χ₀ ∘ M.sectionHom`. -/
private lemma sectionProfile_charTwist_eq_cpow_mul (χ₀ : PontryaginDual G) (ϕ : G → ℂ) :
    ∃ α : ℝ, ∀ t : ℝ,
      M.sectionProfile (charTwist χ₀ ϕ) t =
        (t : ℂ) ^ (Complex.I * (α : ℂ)) * M.sectionProfile ϕ t := by
  obtain ⟨α, hα⟩ := M.exists_section_char_phase χ₀
  refine ⟨α, fun t ↦ ?_⟩
  by_cases ht : 0 < t
  · simp only [M.sectionProfile_def, ht, ↓reduceIte, charTwist_apply, hα t ht]
  · simp only [M.sectionProfile_def, ht, ↓reduceIte, mul_zero]

/-- Multiplying by a continuous unitary character `χ₀` preserves `IsPiecewiseC1Pos` of the
section profile with the same singularity set `S`. -/
theorem isPiecewiseC1Pos_sectionProfile_charTwist {χ₀ : PontryaginDual G} {ϕ : G → ℂ}
    {S : Finset ℝ} (hreg : IsPiecewiseC1Pos (M.sectionProfile ϕ) S) :
    IsPiecewiseC1Pos (M.sectionProfile (charTwist χ₀ ϕ)) S := by
  obtain ⟨α, hα⟩ := M.sectionProfile_charTwist_eq_cpow_mul χ₀ ϕ
  have h1 := hreg.comp_rpow_mul_cpow (a := 1) one_ne_zero (Complex.I * (α : ℂ))
  have hS : S.image (fun t : ℝ ↦ t ^ (1 : ℝ)⁻¹) = S := by
    ext t
    simp only [inv_one, Real.rpow_one, Finset.mem_image, exists_eq_right]
  have hfun : (fun t : ℝ ↦ (t : ℂ) ^ (Complex.I * (α : ℂ)) * M.sectionProfile ϕ (t ^ (1 : ℝ))) =
      M.sectionProfile (charTwist χ₀ ϕ) :=
    funext fun t ↦ by rw [Real.rpow_one, hα t]
  rwa [hS, hfun] at h1

/-- Multiplying by a continuous unitary character `χ₀` preserves `HasLogSuperExpDecay` of the
section profile (given `IsPiecewiseC1Pos`). -/
theorem hasLogSuperExpDecay_sectionProfile_charTwist {χ₀ : PontryaginDual G} {ϕ : G → ℂ}
    {S : Finset ℝ} (hreg : IsPiecewiseC1Pos (M.sectionProfile ϕ) S)
    (hdec : HasLogSuperExpDecay (M.sectionProfile ϕ)) :
    HasLogSuperExpDecay (M.sectionProfile (charTwist χ₀ ϕ)) := by
  obtain ⟨α, hα⟩ := M.sectionProfile_charTwist_eq_cpow_mul χ₀ ϕ
  have h1 := hdec.comp_rpow_mul_cpow hreg (a := 1) one_ne_zero (Complex.I * (α : ℂ))
  have hfun : (fun t : ℝ ↦ (t : ℂ) ^ (Complex.I * (α : ℂ)) * M.sectionProfile ϕ (t ^ (1 : ℝ))) =
      M.sectionProfile (charTwist χ₀ ϕ) :=
    funext fun t ↦ by rw [Real.rpow_one, hα t]
  rwa [hfun] at h1

private lemma integral_comp_exp_mul_cexp_eq_mellin (g : ℝ → ℂ) (r : ℝ) :
    (∫ u : ℝ, g (Real.exp u) * Complex.exp (Complex.I * (r : ℂ) * (u : ℂ))) =
      mellin g (Complex.I * (r : ℂ)) := by
  rw [mellin_eq_fourier_mellinLogPullback, Real.fourier_real_eq_integral_exp_smul,
    ← integral_neg_eq_self
      (fun u : ℝ ↦ g (Real.exp u) * Complex.exp (Complex.I * (r : ℂ) * (u : ℂ)))]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  dsimp only
  have hre : (Complex.I * (r : ℂ)).re = 0 := by simp
  have him : (Complex.I * (r : ℂ)).im = r := by simp
  rw [hre, him, mellinLogPullback_apply, neg_zero, zero_mul, Real.exp_zero, one_smul,
    smul_eq_mul, mul_comm]
  congr 2
  have h2π : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  push_cast
  field_simp [h2π]

variable [MeasurableSpace G] [BorelSpace G]

/-- Any `χ₀|_{G₁}`-homogeneous function `ϕ` whose section profile is piecewise `C¹` with
super-exponential logarithmic decay is integrable with respect to `M.haarMeasure`. -/
theorem integrable_haarMeasure_of_piecewiseC1 {χ₀ : PontryaginDual G} {ϕ : G → ℂ}
    {S : Finset ℝ} (hϕ : M.IsKerHomogeneous χ₀ ϕ)
    (hreg : IsPiecewiseC1Pos (M.sectionProfile ϕ) S)
    (hdec : HasLogSuperExpDecay (M.sectionProfile ϕ)) :
    Integrable ϕ M.haarMeasure := by
  rw [M.integrable_haarMeasure_iff]
  have hconv := mellinConvergent_iff_integrable_mellinLogPullback.mp (hdec.mellinConvergent hreg 0)
  have hcomp_int : Integrable (fun u : ℝ ↦ M.sectionProfile ϕ (Real.exp u)) volume := by
    simpa [mellinLogPullback_apply] using hconv.comp_neg
  have hker_cont : Continuous (fun k : M.ker ↦ (χ₀ (k : G) : ℂ)⁻¹) :=
    (continuous_subtype_val.comp (χ₀.continuous.comp continuous_subtype_val)).inv₀
      fun k ↦ Circle.coe_ne_zero _
  have hker_int : Integrable (fun k : M.ker ↦ (χ₀ (k : G) : ℂ)⁻¹) M.kerHaar :=
    Integrable.of_bound hker_cont.aestronglyMeasurable 1
      (.of_forall fun k ↦ by simp)
  have hprod : Integrable (fun p : M.ker × ℝ ↦
      (χ₀ (p.1 : G) : ℂ)⁻¹ * M.sectionProfile ϕ (Real.exp p.2)) (M.kerHaar.prod volume) :=
    hker_int.mul_prod hcomp_int
  refine hprod.congr (.of_forall fun p ↦ ?_)
  dsimp only
  rw [M.sectionProfile_exp, M.apply_mul_sectionHom_of_isKerHomogeneous hϕ p.1 (expPosReal p.2)]

/-- Any `χ₀|_{G₁}`-homogeneous function `ϕ` whose section profile is piecewise `C¹` with
super-exponential logarithmic decay has integrable twist `charTwist χ₀ ϕ` with respect to
`M.haarMeasure`. -/
theorem integrable_charTwist_haarMeasure_of_piecewiseC1 {χ₀ : PontryaginDual G} {ϕ : G → ℂ}
    {S : Finset ℝ} (hϕ : M.IsKerHomogeneous χ₀ ϕ)
    (hreg : IsPiecewiseC1Pos (M.sectionProfile ϕ) S)
    (hdec : HasLogSuperExpDecay (M.sectionProfile ϕ)) :
    Integrable (charTwist χ₀ ϕ) M.haarMeasure := by
  have hint := M.integrable_haarMeasure_of_piecewiseC1 hϕ hreg hdec
  simpa [charTwist_def, mul_comm] using hint.mul_char χ₀

/-- **Fourier–Mellin factorization for `M.ker`-invariant functions**:
for any `M.ker`-invariant integrable function `ψ : G → ℂ` and any `χ : PontryaginDual G`,
`fourierTransform M.haarMeasure ψ χ = (∫ u : ℝ, ψ (τ(e^u)) * χ (τ(e^u))) * (∫ k : M.ker, χ k)`. -/
theorem fourierTransform_eq_mul_ker_of_kerInvariant {ψ : G → ℂ}
    (hψ : ∀ (k : M.ker) (x : G), ψ ((k : G) * x) = ψ x)
    (hint : Integrable ψ M.haarMeasure) (χ : PontryaginDual G) :
    fourierTransform M.haarMeasure ψ χ =
      (∫ u : ℝ, ψ (M.sectionHom (expPosReal u)) * (χ (M.sectionHom (expPosReal u)) : ℂ)) *
        (∫ k : M.ker, (χ (k : G) : ℂ) ∂M.kerHaar) := by
  rw [fourierTransform_apply, M.integral_haarMeasure_eq (hint.mul_char χ)]
  have hinner : ∀ k : M.ker,
      (∫ u : ℝ, ψ ((k : G) * M.sectionHom (expPosReal u)) *
          (χ ((k : G) * M.sectionHom (expPosReal u)) : ℂ)) =
        (χ (k : G) : ℂ) *
          (∫ u : ℝ, ψ (M.sectionHom (expPosReal u)) * (χ (M.sectionHom (expPosReal u)) : ℂ)) := by
    intro k
    have hpt : ∀ u : ℝ,
        ψ ((k : G) * M.sectionHom (expPosReal u)) *
            (χ ((k : G) * M.sectionHom (expPosReal u)) : ℂ) =
          (χ (k : G) : ℂ) *
            (ψ (M.sectionHom (expPosReal u)) * (χ (M.sectionHom (expPosReal u)) : ℂ)) := fun u ↦ by
      rw [hψ k _, map_mul, Circle.coe_mul]
      ring
    simp_rw [hpt]
    exact integral_const_mul _ _
  simp_rw [hinner]
  rw [integral_mul_const, mul_comm]

/-- For a `M.ker`-invariant integrable function `ψ`, `fourierTransform M.haarMeasure ψ χ = 0`
whenever `M.restrictKer χ ≠ 1`. -/
theorem fourierTransform_eq_zero_of_restrictKer_ne_one {ψ : G → ℂ}
    (hψ : ∀ (k : M.ker) (x : G), ψ ((k : G) * x) = ψ x)
    (hint : Integrable ψ M.haarMeasure) {χ : PontryaginDual G}
    (hχ : M.restrictKer χ ≠ 1) :
    fourierTransform M.haarMeasure ψ χ = 0 := by
  rw [M.fourierTransform_eq_mul_ker_of_kerInvariant hψ hint χ]
  have hzero : (∫ k : M.ker, (M.restrictKer χ k : ℂ) ∂M.kerHaar) = 0 :=
    integral_character_eq_zero_of_ne_one (μ := M.kerHaar) hχ
  have hker : (∫ k : M.ker, (χ (k : G) : ℂ) ∂M.kerHaar) = 0 := by
    simpa only [M.restrictKer_apply] using hzero
  rw [hker, mul_zero]

/-- For a `M.ker`-invariant integrable function `ψ` and `r : ℝ`,
`fourierTransform M.haarMeasure ψ (M.normImagChar r) = mellin (M.sectionProfile ψ) (I * r)`. -/
theorem fourierTransform_normImagChar_eq_mellin {ψ : G → ℂ}
    (hψ : ∀ (k : M.ker) (x : G), ψ ((k : G) * x) = ψ x)
    (hint : Integrable ψ M.haarMeasure) (r : ℝ) :
    fourierTransform M.haarMeasure ψ (M.normImagChar r) =
      mellin (M.sectionProfile ψ) (Complex.I * (r : ℂ)) := by
  rw [M.fourierTransform_eq_mul_ker_of_kerInvariant hψ hint (M.normImagChar r)]
  have hker : (∫ k : M.ker, (M.normImagChar r (k : G) : ℂ) ∂M.kerHaar) = 1 := by
    simp_rw [M.normImagChar_apply_ker]
    simp
  rw [hker, mul_one, ← integral_comp_exp_mul_cexp_eq_mellin (M.sectionProfile ψ) r]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  dsimp only
  rw [M.sectionProfile_exp, M.coe_normImagChar_apply, M.realNorm_sectionHom, expPosReal_coe,
    Real.log_exp]

/-- For a `χ₀|_{G₁}`-homogeneous integrable function `ϕ`, `fourierTransform M.haarMeasure ϕ χ = 0`
whenever `M.restrictKer χ ≠ M.restrictKer χ₀`. -/
theorem fourierTransform_eq_zero_of_restrictKer_ne {χ₀ : PontryaginDual G} {ϕ : G → ℂ}
    (hϕ : M.IsKerHomogeneous χ₀ ϕ) (hint : Integrable ϕ M.haarMeasure)
    {χ : PontryaginDual G} (hχ : M.restrictKer χ ≠ M.restrictKer χ₀) :
    fourierTransform M.haarMeasure ϕ χ = 0 := by
  have hψ_inv := (M.isKerHomogeneous_iff_charTwist_invariant χ₀ ϕ).mp hϕ
  have hψ_int : Integrable (charTwist χ₀ ϕ) M.haarMeasure := by
    simpa [charTwist_def, mul_comm] using hint.mul_char χ₀
  have heq : fourierTransform M.haarMeasure ϕ χ =
      fourierTransform M.haarMeasure (charTwist χ₀ ϕ) (χ * χ₀⁻¹) := by
    rw [fourierTransform_apply, fourierTransform_apply]
    refine integral_congr_ae (.of_forall fun g ↦ ?_)
    dsimp only
    rw [charTwist_apply]
    change ϕ g * (χ g : ℂ) = ((χ₀ g : ℂ) * ϕ g) * ((χ g * (χ₀ g)⁻¹ : Circle) : ℂ)
    rw [Circle.coe_mul, Circle.coe_inv]
    have h0 : (χ₀ g : ℂ) ≠ 0 := Circle.coe_ne_zero _
    calc ϕ g * (χ g : ℂ)
        = ((χ₀ g : ℂ) * (χ₀ g : ℂ)⁻¹) * (ϕ g * (χ g : ℂ)) := by
            rw [mul_inv_cancel₀ h0, one_mul]
      _ = ((χ₀ g : ℂ) * ϕ g) * ((χ g : ℂ) * (χ₀ g : ℂ)⁻¹) := by ring
  rw [heq]
  refine M.fourierTransform_eq_zero_of_restrictKer_ne_one hψ_inv hψ_int ?_
  rw [M.restrictKer_mul, M.restrictKer_inv]
  intro h1
  exact hχ (mul_inv_eq_one.mp h1)

/-- **Fourier–Mellin identity for `χ₀|_{G₁}`-homogeneous functions**:
`fourierTransform M.haarMeasure ϕ (χ₀ * M.normImagChar r) =
mellin (M.sectionProfile (charTwist χ₀ ϕ)) (I * r)`. -/
theorem fourierTransform_mul_normImagChar_eq_mellin {χ₀ : PontryaginDual G} {ϕ : G → ℂ}
    (hϕ : M.IsKerHomogeneous χ₀ ϕ) (hint : Integrable ϕ M.haarMeasure) (r : ℝ) :
    fourierTransform M.haarMeasure ϕ (χ₀ * M.normImagChar r) =
      mellin (M.sectionProfile (charTwist χ₀ ϕ)) (Complex.I * (r : ℂ)) := by
  have hψ_inv := (M.isKerHomogeneous_iff_charTwist_invariant χ₀ ϕ).mp hϕ
  have hψ_int : Integrable (charTwist χ₀ ϕ) M.haarMeasure := by
    simpa [charTwist_def, mul_comm] using hint.mul_char χ₀
  have heq : fourierTransform M.haarMeasure ϕ (χ₀ * M.normImagChar r) =
      fourierTransform M.haarMeasure (charTwist χ₀ ϕ) (M.normImagChar r) := by
    rw [fourierTransform_apply, fourierTransform_apply]
    refine integral_congr_ae (.of_forall fun g ↦ ?_)
    dsimp only
    rw [charTwist_apply]
    change ϕ g * ((χ₀ g * M.normImagChar r g : Circle) : ℂ) =
      ((χ₀ g : ℂ) * ϕ g) * (M.normImagChar r g : ℂ)
    rw [Circle.coe_mul]
    ring
  rw [heq, M.fourierTransform_normImagChar_eq_mellin hψ_inv hψ_int r]

end FourierMellinReduction

end ModulatedGroup

end HarmonicAnalysis.SchwartzBruhat
