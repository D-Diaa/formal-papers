module

public import PaperLib.Analysis.PDE.HirotaBilinear
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Hirota Bilinear Reduction and One-Soliton Solutions for Cubic NLS

This module develops Hirota's bilinear reduction for the (1+1)-dimensional cubic nonlinear
Schrödinger (NLS) equation and constructs its canonical bright and dark one-soliton solutions on
top of `Hirota.hirotaD2` under standard Lean axioms:

1. Classical $C^2$ solutions `Hirota.IsNLS1DSolOn` to
   $i \Phi_\tau = -\frac{1}{2} \Phi_{\xi\xi} + G |\Phi|^2 \Phi$, the focusing Hirota bilinear
   system `Hirota.IsBrightNLSSystem`, and complex plane-wave identities for `Hirota.hirotaD2`.
2. The quotient reduction theorem `Hirota.isNLS1DSolOn_div_of_isBrightNLSSystem` showing
   $\Phi = P / Q$ solves `Hirota.IsNLS1DSolOn J (-1) Φ` on any open set $J \subseteq \mathbb{R}$.
3. The focusing bright one-soliton `Hirota.nlsBrightOneSoliton` ($r_1 \neq 0$), its Hirota
   decomposition `Hirota.nlsBrightOneSolitonP / Hirota.nlsBrightOneSolitonQ`, and its global
   focusing-NLS solution theorem.
4. The defocusing dark one-soliton `Hirota.nlsDarkOneSoliton` ($k^2 \le \mu$), its exact density
   identity `Hirota.norm_sq_nlsDarkOneSoliton`, and its global defocusing-NLS ($G = 1$) theorem.

## Main declarations

* `Hirota.IsNLS1DSolOn`, `Hirota.isNLS1DSolOn_iff`, `Hirota.IsBrightNLSSystem`,
  `Hirota.isBrightNLSSystem_iff`, `Hirota.hirotaD2_one_zero_cexp_linear`,
  `Hirota.hirotaD2_zero_two_cexp_linear`, `Hirota.isNLS1DSolOn_div_of_isBrightNLSSystem`
* `Hirota.nlsBrightOneSoliton`, `Hirota.nlsBrightOneSoliton_def`,
  `Hirota.nlsBrightOneSoliton_apply`, `Hirota.nlsBrightOneSolitonP`,
  `Hirota.nlsBrightOneSolitonP_def`, `Hirota.nlsBrightOneSolitonP_apply`,
  `Hirota.nlsBrightOneSolitonQ`, `Hirota.nlsBrightOneSolitonQ_def`,
  `Hirota.nlsBrightOneSolitonQ_apply`, `Hirota.one_le_nlsBrightOneSolitonQ`,
  `Hirota.nlsBrightOneSolitonQ_pos`, `Hirota.isBrightNLSSystem_nlsBrightOneSoliton`,
  `Hirota.nlsBrightOneSoliton_eq_div`, `Hirota.isNLS1DSolOn_nlsBrightOneSoliton`
* `Hirota.nlsDarkOneSoliton`, `Hirota.nlsDarkOneSoliton_def`, `Hirota.nlsDarkOneSoliton_apply`,
  `Hirota.norm_sq_nlsDarkOneSoliton`, `Hirota.isNLS1DSolOn_nlsDarkOneSoliton`
-/

public section

namespace Hirota

/-! ### 1. Cubic NLS Solutions and Focusing Hirota Bilinear System -/

/-- Classical $C^2$ solution predicate on $J \times \mathbb{R}$ for the (1+1)-dimensional cubic
nonlinear Schrödinger equation
$i\,\partial_\tau \Phi(\tau, \xi) = -\frac{1}{2}\,\partial_\xi^2 \Phi(\tau, \xi) +
G\,|\Phi(\tau, \xi)|^2\,\Phi(\tau, \xi)$. -/
def IsNLS1DSolOn (J : Set ℝ) (G : ℝ) (Φ : ℝ → ℝ → ℂ) : Prop :=
  ContDiffOn ℝ 2 (Function.uncurry Φ) (J ×ˢ Set.univ) ∧
    ∀ τ ∈ J, ∀ ξ : ℝ,
      Complex.I * deriv (fun s ↦ Φ s ξ) τ =
        -(1 / 2 : ℂ) * iteratedDeriv 2 (Φ τ) ξ +
          (G : ℂ) * ((‖Φ τ ξ‖ ^ 2 : ℝ) : ℂ) * Φ τ ξ

/-- Pointwise characterization of `Hirota.IsNLS1DSolOn`. -/
@[simp]
theorem isNLS1DSolOn_iff {J : Set ℝ} {G : ℝ} {Φ : ℝ → ℝ → ℂ} :
    IsNLS1DSolOn J G Φ ↔
      ContDiffOn ℝ 2 (Function.uncurry Φ) (J ×ˢ Set.univ) ∧
        ∀ τ ∈ J, ∀ ξ : ℝ,
          Complex.I * deriv (fun s ↦ Φ s ξ) τ =
            -(1 / 2 : ℂ) * iteratedDeriv 2 (Φ τ) ξ +
              (G : ℂ) * ((‖Φ τ ξ‖ ^ 2 : ℝ) : ℂ) * Φ τ ξ := by rfl

/-- Hirota bilinear system for bright solitons of the focusing (1+1)-dimensional cubic NLS
equation on $J \times \mathbb{R}$: a $C^2$ complex numerator $P$ and nowhere-vanishing $C^2$ real
denominator $Q$ satisfying $(i D_\tau + \frac{1}{2} D_\xi^2)\{P \cdot Q\} = 0$ and
$D_\xi^2\{Q \cdot Q\} = 2 |P|^2$. -/
def IsBrightNLSSystem (J : Set ℝ) (P : ℝ → ℝ → ℂ) (Q : ℝ → ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 (Function.uncurry P) (J ×ˢ Set.univ) ∧
    ContDiffOn ℝ 2 (Function.uncurry Q) (J ×ˢ Set.univ) ∧
    (∀ τ ∈ J, ∀ ξ : ℝ, Q τ ξ ≠ 0) ∧
    (∀ τ ∈ J, ∀ ξ : ℝ,
      Complex.I * hirotaD2 1 0 P (fun s y ↦ (Q s y : ℂ)) τ ξ +
        (1 / 2 : ℂ) * hirotaD2 0 2 P (fun s y ↦ (Q s y : ℂ)) τ ξ = 0) ∧
    (∀ τ ∈ J, ∀ ξ : ℝ,
      hirotaD2 0 2 (fun s y ↦ (Q s y : ℂ)) (fun s y ↦ (Q s y : ℂ)) τ ξ =
        2 * ((‖P τ ξ‖ ^ 2 : ℝ) : ℂ))

/-- Pointwise characterization of `Hirota.IsBrightNLSSystem`. -/
@[simp]
theorem isBrightNLSSystem_iff {J : Set ℝ} {P : ℝ → ℝ → ℂ} {Q : ℝ → ℝ → ℝ} :
    IsBrightNLSSystem J P Q ↔
      ContDiffOn ℝ 2 (Function.uncurry P) (J ×ˢ Set.univ) ∧
        ContDiffOn ℝ 2 (Function.uncurry Q) (J ×ˢ Set.univ) ∧
        (∀ τ ∈ J, ∀ ξ : ℝ, Q τ ξ ≠ 0) ∧
        (∀ τ ∈ J, ∀ ξ : ℝ,
          Complex.I * hirotaD2 1 0 P (fun s y ↦ (Q s y : ℂ)) τ ξ +
            (1 / 2 : ℂ) * hirotaD2 0 2 P (fun s y ↦ (Q s y : ℂ)) τ ξ = 0) ∧
        (∀ τ ∈ J, ∀ ξ : ℝ,
          hirotaD2 0 2 (fun s y ↦ (Q s y : ℂ)) (fun s y ↦ (Q s y : ℂ)) τ ξ =
            2 * ((‖P τ ξ‖ ^ 2 : ℝ) : ℂ)) := by rfl

/-! ### 2. Complex Plane-Wave Identities and Bilinear Reduction -/

private lemma iteratedDeriv_two_eq_deriv_deriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ → E) (x : ℝ) :
    iteratedDeriv 2 f x = deriv (deriv f) x := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]

private lemma hasDerivAt_cexp_affine (c a d : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ c * Complex.exp (a * (y : ℂ) + d))
      (c * a * Complex.exp (a * (x : ℂ) + d)) x := by
  have hy : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id x)
  have hlin : HasDerivAt (fun y : ℝ ↦ a * (y : ℂ) + d) a x := by
    simpa only [mul_one, add_zero] using (hy.const_mul a).fun_add (hasDerivAt_const x d)
  convert hlin.cexp.const_mul c using 1
  ring

private lemma iteratedDeriv_two_cexp_affine (c a d : ℂ) (x : ℝ) :
    iteratedDeriv 2 (fun y : ℝ ↦ c * Complex.exp (a * (y : ℂ) + d)) x =
      c * a ^ 2 * Complex.exp (a * (x : ℂ) + d) := by
  have hd : deriv (fun z : ℝ ↦ c * Complex.exp (a * (z : ℂ) + d)) =
      fun y : ℝ ↦ (c * a) * Complex.exp (a * (y : ℂ) + d) :=
    funext fun y ↦ (hasDerivAt_cexp_affine c a d y).deriv
  rw [iteratedDeriv_two_eq_deriv_deriv, hd, (hasDerivAt_cexp_affine (c * a) a d x).deriv]
  ring

private lemma contDiff_cexp_linear_uncurry (c a b : ℂ) :
    ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ c * Complex.exp (a * (p.2 : ℂ) + b * (p.1 : ℂ))) := by
  have hp1 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ (p.1 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_fst
  have hp2 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ (p.2 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_snd
  exact contDiff_const.mul ((contDiff_const.mul hp2).add (contDiff_const.mul hp1)).cexp

private lemma cexp_linear_mul (a₁ a₂ b₁ b₂ : ℂ) (τ ξ : ℝ) :
    Complex.exp ((a₁ + a₂) * (ξ : ℂ) + (b₁ + b₂) * (τ : ℂ)) =
      Complex.exp (a₁ * (ξ : ℂ) + b₁ * (τ : ℂ)) *
        Complex.exp (a₂ * (ξ : ℂ) + b₂ * (τ : ℂ)) := by
  rw [← Complex.exp_add]
  congr 1
  ring

/-- Complex plane-wave eigenfunction identity for `Hirota.hirotaD2 1 0` on `ℝ → ℝ → ℂ`. -/
theorem hirotaD2_one_zero_cexp_linear (c₁ c₂ a₁ a₂ b₁ b₂ : ℂ) (τ ξ : ℝ) :
    hirotaD2 1 0 (fun s y : ℝ ↦ c₁ * Complex.exp (a₁ * (y : ℂ) + b₁ * (s : ℂ)))
        (fun s y : ℝ ↦ c₂ * Complex.exp (a₂ * (y : ℂ) + b₂ * (s : ℂ))) τ ξ =
      c₁ * c₂ * (b₁ - b₂) *
        Complex.exp ((a₁ + a₂) * (ξ : ℂ) + (b₁ + b₂) * (τ : ℂ)) := by
  have hd₁ : deriv (fun s : ℝ ↦ c₁ * Complex.exp (a₁ * (ξ : ℂ) + b₁ * (s : ℂ))) τ =
      c₁ * b₁ * Complex.exp (a₁ * (ξ : ℂ) + b₁ * (τ : ℂ)) := by
    simpa only [add_comm] using (hasDerivAt_cexp_affine c₁ b₁ (a₁ * (ξ : ℂ)) τ).deriv
  have hd₂ : deriv (fun s : ℝ ↦ c₂ * Complex.exp (a₂ * (ξ : ℂ) + b₂ * (s : ℂ))) τ =
      c₂ * b₂ * Complex.exp (a₂ * (ξ : ℂ) + b₂ * (τ : ℂ)) := by
    simpa only [add_comm] using (hasDerivAt_cexp_affine c₂ b₂ (a₂ * (ξ : ℂ)) τ).deriv
  rw [hirotaD2_one_zero, hd₁, hd₂, cexp_linear_mul]
  ring

/-- Complex plane-wave eigenfunction identity for `Hirota.hirotaD2 0 2` on `ℝ → ℝ → ℂ`. -/
theorem hirotaD2_zero_two_cexp_linear (c₁ c₂ a₁ a₂ b₁ b₂ : ℂ) (τ ξ : ℝ) :
    hirotaD2 0 2 (fun s y : ℝ ↦ c₁ * Complex.exp (a₁ * (y : ℂ) + b₁ * (s : ℂ)))
        (fun s y : ℝ ↦ c₂ * Complex.exp (a₂ * (y : ℂ) + b₂ * (s : ℂ))) τ ξ =
      c₁ * c₂ * (a₁ - a₂) ^ 2 *
        Complex.exp ((a₁ + a₂) * (ξ : ℂ) + (b₁ + b₂) * (τ : ℂ)) := by
  rw [hirotaD2_eq_hirotaD1_right, hirotaD1_two,
    (hasDerivAt_cexp_affine c₁ a₁ (b₁ * (τ : ℂ)) ξ).deriv,
    (hasDerivAt_cexp_affine c₂ a₂ (b₂ * (τ : ℂ)) ξ).deriv,
    iteratedDeriv_two_cexp_affine, iteratedDeriv_two_cexp_affine, cexp_linear_mul]
  ring

private lemma iteratedDeriv_two_div_eq_hirota {f g : ℝ → ℂ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (hg0 : g x ≠ 0) :
    iteratedDeriv 2 (fun y ↦ f y / g y) x =
      (iteratedDeriv 2 f x * g x - 2 * deriv f x * deriv g x + f x * iteratedDeriv 2 g x) /
          g x ^ 2 -
        (f x / g x) *
          ((iteratedDeriv 2 g x * g x - 2 * deriv g x * deriv g x +
              g x * iteratedDeriv 2 g x) / g x ^ 2) := by
  have hf_ev : ∀ᶠ y in nhds x, DifferentiableAt ℝ f y :=
    (hf.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp)
  have hg_ev : ∀ᶠ y in nhds x, DifferentiableAt ℝ g y :=
    (hg.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp)
  have hderiv_ev : deriv (fun y ↦ f y / g y) =ᶠ[nhds x]
      fun y ↦ (deriv f y * g y - f y * deriv g y) / g y ^ 2 := by
    filter_upwards [hf_ev, hg_ev, hg.continuousAt.eventually_ne hg0] with y hfy hgy hgy0
    exact deriv_div hfy hgy hgy0
  have hf1 := hf.differentiableAt (by norm_num)
  have hg1 := hg.differentiableAt (by norm_num)
  have hdf := (hf.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hdg := (hg.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hnum : DifferentiableAt ℝ (fun y ↦ deriv f y * g y - f y * deriv g y) x :=
    (hdf.mul hg1).sub (hf1.mul hdg)
  have hden : DifferentiableAt ℝ (fun y ↦ g y ^ 2) x := hg1.pow 2
  have hq : deriv (fun y ↦ (deriv f y * g y - f y * deriv g y) / g y ^ 2) x =
      (deriv (fun y ↦ deriv f y * g y - f y * deriv g y) x * g x ^ 2 -
        (deriv f x * g x - f x * deriv g x) * deriv (fun y ↦ g y ^ 2) x) / (g x ^ 2) ^ 2 :=
    deriv_div hnum hden (pow_ne_zero 2 hg0)
  rw [iteratedDeriv_two_eq_deriv_deriv, hderiv_ev.deriv_eq, hq]
  have hd_num : deriv (fun y ↦ deriv f y * g y - f y * deriv g y) x =
      iteratedDeriv 2 f x * g x - f x * iteratedDeriv 2 g x := by
    have h := ((hdf.hasDerivAt.mul hg1.hasDerivAt).sub (hf1.hasDerivAt.mul hdg.hasDerivAt)).deriv
    rw [← iteratedDeriv_two_eq_deriv_deriv, ← iteratedDeriv_two_eq_deriv_deriv] at h
    convert h using 1
    ring
  have hd_den : deriv (fun y ↦ g y ^ 2) x = 2 * g x * deriv g x := by
    convert (hg1.hasDerivAt.pow 2).deriv using 1
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  rw [hd_num, hd_den]
  field_simp [hg0]
  ring

/-- **Focusing-NLS Hirota Bilinear Reduction Theorem**: if $(P, Q)$ satisfies
`Hirota.IsBrightNLSSystem J P Q` on an open set $J \subseteq \mathbb{R}$, then $\Phi = P / Q$ is a
classical $C^2$ solution of `Hirota.IsNLS1DSolOn J (-1) Φ`. -/
theorem isNLS1DSolOn_div_of_isBrightNLSSystem {J : Set ℝ} {P : ℝ → ℝ → ℂ} {Q : ℝ → ℝ → ℝ}
    (hJ : IsOpen J) (hPQ : IsBrightNLSSystem J P Q) :
    IsNLS1DSolOn J (-1) (fun τ ξ ↦ P τ ξ / (Q τ ξ : ℂ)) := by
  rw [isNLS1DSolOn_iff]
  rcases hPQ with ⟨hP_cd, hQ_cd, hQ_ne, hB1, hB2⟩
  have hQc_cd : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ Complex.ofRealCLM (Function.uncurry Q p))
      (J ×ˢ Set.univ) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hQ_cd
  have hQc_ne : ∀ p ∈ J ×ˢ (Set.univ : Set ℝ), Complex.ofRealCLM (Function.uncurry Q p) ≠ 0 := by
    rintro ⟨τ, ξ⟩ ⟨hτ, _⟩
    exact Complex.ofReal_ne_zero.mpr (hQ_ne τ hτ ξ)
  refine ⟨hP_cd.mul (hQc_cd.inv hQc_ne), ?_⟩
  intro τ hτ ξ
  have hmem : J ×ˢ (Set.univ : Set ℝ) ∈ nhds (τ, ξ) := (hJ.prod isOpen_univ).mem_nhds ⟨hτ, trivial⟩
  have hP_at := hP_cd.contDiffAt hmem
  have hQc_at := hQc_cd.contDiffAt hmem
  have hinj_t : ContDiffAt ℝ 2 (fun s : ℝ ↦ (s, ξ)) τ := contDiffAt_id.prodMk contDiffAt_const
  have hinj_x : ContDiffAt ℝ 2 (fun y : ℝ ↦ (τ, y)) ξ := contDiffAt_const.prodMk contDiffAt_id
  have hPt : DifferentiableAt ℝ (fun s ↦ P s ξ) τ :=
    (hP_at.comp (g := Function.uncurry P) τ hinj_t).differentiableAt (by norm_num)
  have hQt : DifferentiableAt ℝ (fun s ↦ (Q s ξ : ℂ)) τ :=
    (hQc_at.comp (g := fun p : ℝ × ℝ ↦ Complex.ofRealCLM (Function.uncurry Q p)) τ
      hinj_t).differentiableAt (by norm_num)
  have hPx : ContDiffAt ℝ 2 (P τ) ξ := hP_at.comp (g := Function.uncurry P) ξ hinj_x
  have hQx : ContDiffAt ℝ 2 (fun y ↦ (Q τ y : ℂ)) ξ :=
    hQc_at.comp (g := fun p : ℝ × ℝ ↦ Complex.ofRealCLM (Function.uncurry Q p)) ξ hinj_x
  have hQ0 : (Q τ ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hQ_ne τ hτ ξ)
  have hd_tau : deriv (fun s ↦ P s ξ / (Q s ξ : ℂ)) τ =
      hirotaD2 1 0 P (fun s y ↦ (Q s y : ℂ)) τ ξ / (Q τ ξ : ℂ) ^ 2 :=
    (deriv_div hPt hQt hQ0).trans
      (congrArg (· / (Q τ ξ : ℂ) ^ 2) (hirotaD2_one_zero P (fun s y ↦ (Q s y : ℂ)) τ ξ).symm)
  have hd_xi2 : iteratedDeriv 2 (fun y ↦ P τ y / (Q τ y : ℂ)) ξ =
      hirotaD2 0 2 P (fun s y ↦ (Q s y : ℂ)) τ ξ / (Q τ ξ : ℂ) ^ 2 -
        (P τ ξ / (Q τ ξ : ℂ)) *
          (hirotaD2 0 2 (fun s y ↦ (Q s y : ℂ)) (fun s y ↦ (Q s y : ℂ)) τ ξ /
            (Q τ ξ : ℂ) ^ 2) := by
    rw [iteratedDeriv_two_div_eq_hirota hPx hQx hQ0,
      ← hirotaD1_two (P τ) (fun y ↦ (Q τ y : ℂ)) ξ,
      ← hirotaD2_eq_hirotaD1_right 2 P (fun s y ↦ (Q s y : ℂ)) τ ξ,
      ← hirotaD1_two (fun y ↦ (Q τ y : ℂ)) (fun y ↦ (Q τ y : ℂ)) ξ,
      ← hirotaD2_eq_hirotaD1_right 2 (fun s y ↦ (Q s y : ℂ)) (fun s y ↦ (Q s y : ℂ)) τ ξ]
  have hnorm_div : ((‖P τ ξ / (Q τ ξ : ℂ)‖ ^ 2 : ℝ) : ℂ) =
      ((‖P τ ξ‖ ^ 2 : ℝ) : ℂ) / (Q τ ξ : ℂ) ^ 2 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs]
    push_cast
    rfl
  rw [hd_tau, hd_xi2, hB2 τ hτ ξ, hnorm_div]
  have hb1 := hB1 τ hτ ξ
  have hden2 : (Q τ ξ : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hQ0
  field_simp [hQ0, hden2]
  simp only [Complex.ofReal_neg, Complex.ofReal_one]
  linear_combination 2 * (Q τ ξ : ℂ) * hb1

/-! ### 3. Focusing Bright One-Soliton (`G = -1`) -/

/-- Canonical bright one-soliton profile of the focusing (1+1)-dimensional cubic NLS equation:
$\Phi_{\mathrm{bright}}(\tau, \xi) = r_1\,\mathrm{sech}(r_1(\xi - s_1 \tau) - \ln|2 r_1|)\,
\exp(i(s_1 \xi + \frac{r_1^2 - s_1^2}{2}\tau))$. -/
noncomputable def nlsBrightOneSoliton (r₁ s₁ : ℝ) (τ ξ : ℝ) : ℂ :=
  (r₁ : ℂ) * ((Real.cosh (r₁ * (ξ - s₁ * τ) - Real.log |2 * r₁|))⁻¹ : ℂ) *
    Complex.exp (Complex.I * ((s₁ * ξ + (r₁ ^ 2 - s₁ ^ 2) / 2 * τ : ℝ) : ℂ))

/-- Unapplied definitional unfolding of `Hirota.nlsBrightOneSoliton`. -/
theorem nlsBrightOneSoliton_def (r₁ s₁ : ℝ) :
    nlsBrightOneSoliton r₁ s₁ = fun τ ξ ↦
      (r₁ : ℂ) * ((Real.cosh (r₁ * (ξ - s₁ * τ) - Real.log |2 * r₁|))⁻¹ : ℂ) *
        Complex.exp (Complex.I * ((s₁ * ξ + (r₁ ^ 2 - s₁ ^ 2) / 2 * τ : ℝ) : ℂ)) := by rfl

/-- Pointwise evaluation of `Hirota.nlsBrightOneSoliton`. -/
@[simp]
theorem nlsBrightOneSoliton_apply (r₁ s₁ : ℝ) (τ ξ : ℝ) :
    nlsBrightOneSoliton r₁ s₁ τ ξ =
      (r₁ : ℂ) * ((Real.cosh (r₁ * (ξ - s₁ * τ) - Real.log |2 * r₁|))⁻¹ : ℂ) *
        Complex.exp (Complex.I * ((s₁ * ξ + (r₁ ^ 2 - s₁ ^ 2) / 2 * τ : ℝ) : ℂ)) := by rfl

/-- Hirota numerator $P(\tau, \xi)$ for the focusing bright one-soliton with sign $r_1 / |r_1|$. -/
noncomputable def nlsBrightOneSolitonP (r₁ s₁ : ℝ) (τ ξ : ℝ) : ℂ :=
  ((r₁ / |r₁| : ℝ) : ℂ) *
    Complex.exp (((r₁ * (ξ - s₁ * τ) : ℝ) : ℂ) +
      Complex.I * ((s₁ * ξ + (r₁ ^ 2 - s₁ ^ 2) / 2 * τ : ℝ) : ℂ))

/-- Unapplied definitional unfolding of `Hirota.nlsBrightOneSolitonP`. -/
theorem nlsBrightOneSolitonP_def (r₁ s₁ : ℝ) :
    nlsBrightOneSolitonP r₁ s₁ = fun τ ξ ↦
      ((r₁ / |r₁| : ℝ) : ℂ) *
        Complex.exp (((r₁ * (ξ - s₁ * τ) : ℝ) : ℂ) +
          Complex.I * ((s₁ * ξ + (r₁ ^ 2 - s₁ ^ 2) / 2 * τ : ℝ) : ℂ)) := by rfl

/-- Pointwise evaluation of `Hirota.nlsBrightOneSolitonP`. -/
@[simp]
theorem nlsBrightOneSolitonP_apply (r₁ s₁ : ℝ) (τ ξ : ℝ) :
    nlsBrightOneSolitonP r₁ s₁ τ ξ =
      ((r₁ / |r₁| : ℝ) : ℂ) *
        Complex.exp (((r₁ * (ξ - s₁ * τ) : ℝ) : ℂ) +
          Complex.I * ((s₁ * ξ + (r₁ ^ 2 - s₁ ^ 2) / 2 * τ : ℝ) : ℂ)) := by rfl

/-- Hirota denominator $Q(\tau, \xi) = 1 + (2 r_1)^{-2} \mathrm{e}^{2 r_1 (\xi - s_1 \tau)}$ for
the focusing bright one-soliton. -/
noncomputable def nlsBrightOneSolitonQ (r₁ s₁ : ℝ) (τ ξ : ℝ) : ℝ :=
  1 + (2 * r₁)⁻¹ ^ 2 * Real.exp (2 * r₁ * (ξ - s₁ * τ))

/-- Unapplied definitional unfolding of `Hirota.nlsBrightOneSolitonQ`. -/
theorem nlsBrightOneSolitonQ_def (r₁ s₁ : ℝ) :
    nlsBrightOneSolitonQ r₁ s₁ = fun τ ξ ↦
      1 + (2 * r₁)⁻¹ ^ 2 * Real.exp (2 * r₁ * (ξ - s₁ * τ)) := by rfl

/-- Pointwise evaluation of `Hirota.nlsBrightOneSolitonQ`. -/
@[simp]
theorem nlsBrightOneSolitonQ_apply (r₁ s₁ : ℝ) (τ ξ : ℝ) :
    nlsBrightOneSolitonQ r₁ s₁ τ ξ =
      1 + (2 * r₁)⁻¹ ^ 2 * Real.exp (2 * r₁ * (ξ - s₁ * τ)) := by rfl

/-- Uniform lower bound $1 \le Q(\tau, \xi)$ for `Hirota.nlsBrightOneSolitonQ`. -/
theorem one_le_nlsBrightOneSolitonQ (r₁ s₁ τ ξ : ℝ) :
    1 ≤ nlsBrightOneSolitonQ r₁ s₁ τ ξ := by
  rw [nlsBrightOneSolitonQ_apply]
  linarith [mul_nonneg (sq_nonneg (2 * r₁)⁻¹) (Real.exp_pos (2 * r₁ * (ξ - s₁ * τ))).le]

/-- Strict positivity $0 < Q(\tau, \xi)$ for `Hirota.nlsBrightOneSolitonQ`. -/
theorem nlsBrightOneSolitonQ_pos (r₁ s₁ τ ξ : ℝ) :
    0 < nlsBrightOneSolitonQ r₁ s₁ τ ξ :=
  lt_of_lt_of_le zero_lt_one (one_le_nlsBrightOneSolitonQ r₁ s₁ τ ξ)

private lemma nlsBrightOneSolitonP_eq_cexp_linear (r₁ s₁ τ ξ : ℝ) :
    nlsBrightOneSolitonP r₁ s₁ τ ξ =
      ((r₁ / |r₁| : ℝ) : ℂ) *
        Complex.exp (((r₁ : ℂ) + Complex.I * (s₁ : ℂ)) * (ξ : ℂ) +
          (Complex.I / 2 * ((r₁ : ℂ) + Complex.I * (s₁ : ℂ)) ^ 2) * (τ : ℂ)) := by
  rw [nlsBrightOneSolitonP_apply]
  congr 2
  simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_div,
    Complex.ofReal_pow, Complex.ofReal_ofNat]
  linear_combination
    (-(r₁ : ℂ) * (s₁ : ℂ) * (τ : ℂ) - Complex.I * (s₁ : ℂ) ^ 2 / 2 * (τ : ℂ)) * Complex.I_sq

private lemma nlsBrightOneSolitonQ_ofReal_eq_sum_cexp (r₁ s₁ τ ξ : ℝ) :
    (nlsBrightOneSolitonQ r₁ s₁ τ ξ : ℂ) =
      (1 : ℂ) * Complex.exp ((0 : ℂ) * (ξ : ℂ) + (0 : ℂ) * (τ : ℂ)) +
        (((2 * r₁)⁻¹ ^ 2 : ℝ) : ℂ) *
          Complex.exp ((2 * (r₁ : ℂ)) * (ξ : ℂ) + (-2 * (r₁ : ℂ) * (s₁ : ℂ)) * (τ : ℂ)) := by
  rw [nlsBrightOneSolitonQ_apply]
  simp only [zero_mul, add_zero, Complex.exp_zero, mul_one, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_one, Complex.ofReal_exp]
  congr 3
  push_cast
  ring

/-- For every $r_1 \neq 0$ and $s_1 \in \mathbb{R}$,
`(Hirota.nlsBrightOneSolitonP r₁ s₁, Hirota.nlsBrightOneSolitonQ r₁ s₁)` satisfies
`Hirota.IsBrightNLSSystem` globally on $\mathbb{R}$. -/
theorem isBrightNLSSystem_nlsBrightOneSoliton {r₁ : ℝ} (s₁ : ℝ) (hr₁ : r₁ ≠ 0) :
    IsBrightNLSSystem Set.univ (nlsBrightOneSolitonP r₁ s₁) (nlsBrightOneSolitonQ r₁ s₁) := by
  set c : ℂ := ((r₁ / |r₁| : ℝ) : ℂ)
  set a : ℂ := (r₁ : ℂ) + Complex.I * (s₁ : ℂ)
  set b : ℂ := Complex.I / 2 * a ^ 2
  set d : ℂ := (((2 * r₁)⁻¹ ^ 2 : ℝ) : ℂ)
  set a₂ : ℂ := 2 * (r₁ : ℂ)
  set b₂ : ℂ := -2 * (r₁ : ℂ) * (s₁ : ℂ)
  let P_lin : ℝ → ℝ → ℂ := fun τ ξ ↦ c * Complex.exp (a * (ξ : ℂ) + b * (τ : ℂ))
  let Q0 : ℝ → ℝ → ℂ := fun τ ξ ↦ (1 : ℂ) * Complex.exp ((0 : ℂ) * (ξ : ℂ) + (0 : ℂ) * (τ : ℂ))
  let Q2 : ℝ → ℝ → ℂ := fun τ ξ ↦ d * Complex.exp (a₂ * (ξ : ℂ) + b₂ * (τ : ℂ))
  have hP_eq : nlsBrightOneSolitonP r₁ s₁ = P_lin :=
    funext fun τ ↦ funext fun ξ ↦ nlsBrightOneSolitonP_eq_cexp_linear r₁ s₁ τ ξ
  have hQ_eq : (fun τ ξ ↦ (nlsBrightOneSolitonQ r₁ s₁ τ ξ : ℂ)) =
      fun τ ξ ↦ Q0 τ ξ + Q2 τ ξ :=
    funext fun τ ↦ funext fun ξ ↦ nlsBrightOneSolitonQ_ofReal_eq_sum_cexp r₁ s₁ τ ξ
  have hP_cd : ContDiff ℝ 2 (Function.uncurry (nlsBrightOneSolitonP r₁ s₁)) := by
    rw [hP_eq]; exact contDiff_cexp_linear_uncurry c a b
  have hQ_cd : ContDiff ℝ 2 (Function.uncurry (nlsBrightOneSolitonQ r₁ s₁)) := by
    have hlin : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ 2 * r₁ * (p.2 - s₁ * p.1)) :=
      contDiff_const.mul (contDiff_snd.sub (contDiff_const.mul contDiff_fst))
    exact contDiff_const.add (contDiff_const.mul hlin.exp)
  have hQ0_cd : ContDiff ℝ 2 (Function.uncurry Q0) := contDiff_cexp_linear_uncurry 1 0 0
  have hQ2_cd : ContDiff ℝ 2 (Function.uncurry Q2) := contDiff_cexp_linear_uncurry d a₂ b₂
  refine ⟨hP_cd.contDiffOn, hQ_cd.contDiffOn, fun τ _ ξ ↦ (nlsBrightOneSolitonQ_pos r₁ s₁ τ ξ).ne',
    ?_, ?_⟩
  · intro τ _ ξ
    rw [hP_eq, hQ_eq,
      hirotaD2_add_right (hQ0_cd.contDiffAt.of_le (by norm_num))
        (hQ2_cd.contDiffAt.of_le (by norm_num)),
      hirotaD2_add_right hQ0_cd.contDiffAt hQ2_cd.contDiffAt]
    simp only [P_lin, Q0, Q2]
    rw [hirotaD2_one_zero_cexp_linear, hirotaD2_one_zero_cexp_linear,
      hirotaD2_zero_two_cexp_linear, hirotaD2_zero_two_cexp_linear]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, hI2]; ring
    have hI4 : Complex.I ^ 4 = 1 := by
      rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, hI2]; ring
    have hmode1 : Complex.I * (b - 0) + (1 / 2 : ℂ) * (a - 0) ^ 2 = 0 := by
      simp only [b, sub_zero]; linear_combination (1 / 2 : ℂ) * a ^ 2 * hI2
    have hmode2 : Complex.I * (b - b₂) + (1 / 2 : ℂ) * (a - a₂) ^ 2 = 0 := by
      simp only [a, b, a₂, b₂]; ring_nf; simp only [hI2, hI3, hI4]; ring
    linear_combination
      c * Complex.exp ((a + 0) * (ξ : ℂ) + (b + 0) * (τ : ℂ)) * hmode1 +
        c * d * Complex.exp ((a + a₂) * (ξ : ℂ) + (b + b₂) * (τ : ℂ)) * hmode2
  · intro τ _ ξ
    rw [hQ_eq, hirotaD2_add_left hQ0_cd.contDiffAt hQ2_cd.contDiffAt,
      hirotaD2_add_right hQ0_cd.contDiffAt hQ2_cd.contDiffAt,
      hirotaD2_add_right hQ0_cd.contDiffAt hQ2_cd.contDiffAt]
    simp only [Q0, Q2]
    rw [hirotaD2_zero_two_cexp_linear, hirotaD2_zero_two_cexp_linear,
      hirotaD2_zero_two_cexp_linear, hirotaD2_zero_two_cexp_linear]
    have hnormP : ‖nlsBrightOneSolitonP r₁ s₁ τ ξ‖ ^ 2 = Real.exp (2 * r₁ * (ξ - s₁ * τ)) := by
      rw [nlsBrightOneSolitonP_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_exp]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
        Complex.I_im, one_mul, Complex.ofReal_im, sub_zero, add_zero]
      rw [mul_pow, sq_abs, div_pow, sq_abs, div_self (pow_ne_zero 2 hr₁), one_mul,
        ← Real.exp_nat_mul]
      congr 1; ring
    have hexp_real : ((Real.exp (2 * r₁ * (ξ - s₁ * τ)) : ℝ) : ℂ) =
        Complex.exp ((0 + a₂) * (ξ : ℂ) + (0 + b₂) * (τ : ℂ)) := by
      rw [Complex.ofReal_exp]; congr 1; simp only [a₂, b₂]; push_cast; ring
    have hexp_sym : Complex.exp ((a₂ + 0) * (ξ : ℂ) + (b₂ + 0) * (τ : ℂ)) =
        Complex.exp ((0 + a₂) * (ξ : ℂ) + (0 + b₂) * (τ : ℂ)) := by congr 1; ring
    have hd_mul : d * a₂ ^ 2 = 1 := by
      simp only [d, a₂]
      have hr₁_c : (r₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₁
      push_cast; field_simp [hr₁_c]
    rw [hnormP, hexp_real, hexp_sym]
    simp only [sub_self, sq, zero_mul, mul_zero, sub_zero, zero_sub, neg_mul, mul_neg, neg_neg]
    linear_combination 2 * Complex.exp ((0 + a₂) * (ξ : ℂ) + (0 + b₂) * (τ : ℂ)) * hd_mul

/-- Exact algebraic quotient representation
`nlsBrightOneSoliton r₁ s₁ τ ξ = P(τ, ξ) / Q(τ, ξ)` for every $r_1 \neq 0$, where
`P = nlsBrightOneSolitonP r₁ s₁` and `Q = nlsBrightOneSolitonQ r₁ s₁`. -/
theorem nlsBrightOneSoliton_eq_div {r₁ : ℝ} (s₁ : ℝ) (hr₁ : r₁ ≠ 0) (τ ξ : ℝ) :
    nlsBrightOneSoliton r₁ s₁ τ ξ =
      nlsBrightOneSolitonP r₁ s₁ τ ξ / (nlsBrightOneSolitonQ r₁ s₁ τ ξ : ℂ) := by
  set X : ℝ := r₁ * (ξ - s₁ * τ)
  set L : ℝ := Real.log |2 * r₁|
  set θ : ℝ := s₁ * ξ + (r₁ ^ 2 - s₁ ^ 2) / 2 * τ
  have hexpL : Real.exp L = 2 * |r₁| := by
    rw [Real.exp_log (abs_pos.mpr (mul_ne_zero two_ne_zero hr₁)), abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hexp2L : Real.exp (2 * L) = 4 * r₁ ^ 2 := by
    calc Real.exp (2 * L) = Real.exp L ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      _ = (2 * |r₁|) ^ 2 := by rw [hexpL]
      _ = 4 * r₁ ^ 2 := by rw [mul_pow, sq_abs]; ring
  have hQ_eq : nlsBrightOneSolitonQ r₁ s₁ τ ξ = 1 + Real.exp (2 * (X - L)) := by
    rw [nlsBrightOneSolitonQ_apply]
    have hsub : 2 * (X - L) = 2 * r₁ * (ξ - s₁ * τ) - 2 * L := by simp only [X]; ring
    rw [hsub, Real.exp_sub, hexp2L]
    field_simp [hr₁, pow_ne_zero 2 hr₁]; ring
  have hcosh_inv : (Real.cosh (X - L))⁻¹ =
      2 * Real.exp (X - L) / (1 + Real.exp (2 * (X - L))) := by
    rw [Real.cosh_eq]
    have hexp_pos : 0 < Real.exp (X - L) := Real.exp_pos _
    have hexp_two : Real.exp (2 * (X - L)) = Real.exp (X - L) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [Real.exp_neg (X - L), hexp_two]
    have hsum_pos : 0 < Real.exp (X - L) + (Real.exp (X - L))⁻¹ :=
      add_pos hexp_pos (inv_pos.mpr hexp_pos)
    have hsq_pos : 0 < 1 + Real.exp (X - L) ^ 2 := by positivity
    field_simp [hexp_pos.ne', hsum_pos.ne', hsq_pos.ne']; ring
  have hreal_part : r₁ * (Real.cosh (X - L))⁻¹ =
      (r₁ / |r₁|) * Real.exp X / nlsBrightOneSolitonQ r₁ s₁ τ ξ := by
    rw [hQ_eq, hcosh_inv, Real.exp_sub, hexpL]
    have hden_ne : 1 + Real.exp (2 * (X - L)) ≠ 0 := by positivity
    field_simp [(abs_pos.mpr hr₁).ne', hden_ne]
  rw [nlsBrightOneSoliton_apply, nlsBrightOneSolitonP_apply, Complex.exp_add,
    ← Complex.ofReal_exp]
  change (r₁ : ℂ) * ((Real.cosh (X - L))⁻¹ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) =
    ((r₁ / |r₁| : ℝ) : ℂ) * (((Real.exp X : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) /
      (nlsBrightOneSolitonQ r₁ s₁ τ ξ : ℂ)
  have hreal_c : (r₁ : ℂ) * ((Real.cosh (X - L))⁻¹ : ℂ) =
      ((r₁ / |r₁| : ℝ) : ℂ) * ((Real.exp X : ℝ) : ℂ) / (nlsBrightOneSolitonQ r₁ s₁ τ ξ : ℂ) := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_inv] using
      congrArg (fun u : ℝ ↦ (u : ℂ)) hreal_part
  rw [hreal_c]
  ring

/-- Global classical solution theorem for the focusing bright one-soliton: for all $r_1 \neq 0$
and $s_1 \in \mathbb{R}$, `Hirota.nlsBrightOneSoliton r₁ s₁` satisfies
`Hirota.IsNLS1DSolOn Set.univ (-1) (nlsBrightOneSoliton r₁ s₁)`. -/
theorem isNLS1DSolOn_nlsBrightOneSoliton {r₁ : ℝ} (s₁ : ℝ) (hr₁ : r₁ ≠ 0) :
    IsNLS1DSolOn Set.univ (-1) (nlsBrightOneSoliton r₁ s₁) := by
  have hfun : nlsBrightOneSoliton r₁ s₁ =
      fun τ ξ ↦ nlsBrightOneSolitonP r₁ s₁ τ ξ / (nlsBrightOneSolitonQ r₁ s₁ τ ξ : ℂ) :=
    funext fun τ ↦ funext fun ξ ↦ nlsBrightOneSoliton_eq_div s₁ hr₁ τ ξ
  rw [hfun]
  exact isNLS1DSolOn_div_of_isBrightNLSSystem isOpen_univ
    (isBrightNLSSystem_nlsBrightOneSoliton s₁ hr₁)

/-! ### 4. Defocusing Dark One-Soliton (`G = 1`) -/

/-- Canonical dark one-soliton profile of the defocusing (1+1)-dimensional cubic NLS equation:
$\Phi_{\mathrm{dark}}(\tau, \xi)
= (i\sqrt{\mu - k^2} + k\,\tanh(k(\xi - \sqrt{\mu - k^2}\,\tau)))\,\mathrm{e}^{-i \mu \tau}$. -/
noncomputable def nlsDarkOneSoliton (μ k : ℝ) (τ ξ : ℝ) : ℂ :=
  (Complex.I * (Real.sqrt (μ - k ^ 2) : ℂ) +
    (k : ℂ) * (Real.tanh (k * (ξ - Real.sqrt (μ - k ^ 2) * τ)) : ℂ)) *
      Complex.exp (-Complex.I * ((μ * τ : ℝ) : ℂ))

/-- Unapplied definitional unfolding of `Hirota.nlsDarkOneSoliton`. -/
theorem nlsDarkOneSoliton_def (μ k : ℝ) :
    nlsDarkOneSoliton μ k = fun τ ξ ↦
      (Complex.I * (Real.sqrt (μ - k ^ 2) : ℂ) +
        (k : ℂ) * (Real.tanh (k * (ξ - Real.sqrt (μ - k ^ 2) * τ)) : ℂ)) *
          Complex.exp (-Complex.I * ((μ * τ : ℝ) : ℂ)) := by rfl

/-- Pointwise evaluation of `Hirota.nlsDarkOneSoliton`. -/
@[simp]
theorem nlsDarkOneSoliton_apply (μ k : ℝ) (τ ξ : ℝ) :
    nlsDarkOneSoliton μ k τ ξ =
      (Complex.I * (Real.sqrt (μ - k ^ 2) : ℂ) +
        (k : ℂ) * (Real.tanh (k * (ξ - Real.sqrt (μ - k ^ 2) * τ)) : ℂ)) *
          Complex.exp (-Complex.I * ((μ * τ : ℝ) : ℂ)) := by rfl

/-- Exact squared-modulus density identity
$\|\Phi_{\mathrm{dark}}(\tau, \xi)\|^2 =
\mu - k^2\,\mathrm{sech}^2(k(\xi - \sqrt{\mu - k^2}\,\tau))$
for all $k^2 \le \mu$. -/
theorem norm_sq_nlsDarkOneSoliton {μ k : ℝ} (hk : k ^ 2 ≤ μ) (τ ξ : ℝ) :
    ‖nlsDarkOneSoliton μ k τ ξ‖ ^ 2 =
      μ - k ^ 2 * (Real.cosh (k * (ξ - Real.sqrt (μ - k ^ 2) * τ)))⁻¹ ^ 2 := by
  set v : ℝ := Real.sqrt (μ - k ^ 2)
  set u : ℝ := k * (ξ - v * τ)
  have hv_sq : v ^ 2 = μ - k ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hk)
  have hexp_norm : ‖Complex.exp (-Complex.I * ((μ * τ : ℝ) : ℂ))‖ = 1 := by
    have hrew : -Complex.I * ((μ * τ : ℝ) : ℂ) = ((-μ * τ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hrew, Complex.norm_exp_ofReal_mul_I]
  rw [nlsDarkOneSoliton_apply, norm_mul, hexp_norm, mul_one, ← Complex.normSq_eq_norm_sq]
  have hre_im : Complex.I * (v : ℂ) + (k : ℂ) * (Real.tanh u : ℂ) =
      ((k * Real.tanh u : ℝ) : ℂ) + ((v : ℝ) : ℂ) * Complex.I := by push_cast; ring
  change Complex.normSq (Complex.I * (v : ℂ) + (k : ℂ) * (Real.tanh u : ℂ)) =
    μ - k ^ 2 * (Real.cosh u)⁻¹ ^ 2
  rw [hre_im, Complex.normSq_add_mul_I]
  have htanh : 1 - Real.tanh u ^ 2 = (Real.cosh u)⁻¹ ^ 2 := by
    rw [Real.one_sub_tanh_sq, one_div, inv_pow]
  calc (k * Real.tanh u) ^ 2 + v ^ 2
      = v ^ 2 + k ^ 2 - k ^ 2 * (1 - Real.tanh u ^ 2) := by ring
    _ = μ - k ^ 2 * (Real.cosh u)⁻¹ ^ 2 := by rw [hv_sq, htanh]; ring

private lemma hasDerivAt_darkAnsatz (v k a b : ℝ) (c d : ℂ) (x : ℝ) :
    HasDerivAt
      (fun y : ℝ ↦ (Complex.I * (v : ℂ) + (k : ℂ) * (Real.tanh (a * y + b) : ℂ)) *
        Complex.exp (c * (y : ℂ) + d))
      ((((k * a * (Real.cosh (a * x + b))⁻¹ ^ 2 : ℝ) : ℂ) +
        c * (Complex.I * (v : ℂ) + (k : ℂ) * (Real.tanh (a * x + b) : ℂ))) *
        Complex.exp (c * (x : ℂ) + d)) x := by
  have hu : HasDerivAt (fun y : ℝ ↦ a * y + b) a x := by
    simpa only [id_eq, mul_one, add_zero] using
      ((hasDerivAt_id x).const_mul a).fun_add (hasDerivAt_const x b)
  have htanh : HasDerivAt (fun y : ℝ ↦ Real.tanh (a * y + b))
      ((1 / Real.cosh (a * x + b) ^ 2) * a) x := by
    simpa only [Function.comp_def] using (Real.hasDerivAt_tanh (a * x + b)).comp x hu
  have ht_real : HasDerivAt (fun y : ℝ ↦ k * Real.tanh (a * y + b))
      (k * a * (Real.cosh (a * x + b))⁻¹ ^ 2) x := by
    convert htanh.const_mul k using 1
    rw [one_div, inv_pow]; ring
  have hamp : HasDerivAt
      (fun y : ℝ ↦ Complex.I * (v : ℂ) + (k : ℂ) * (Real.tanh (a * y + b) : ℂ))
      ((k * a * (Real.cosh (a * x + b))⁻¹ ^ 2 : ℝ) : ℂ) x := by
    have hc : HasDerivAt (fun y : ℝ ↦ ((k * Real.tanh (a * y + b) : ℝ) : ℂ))
        ((k * a * (Real.cosh (a * x + b))⁻¹ ^ 2 : ℝ) : ℂ) x :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x ht_real
    have hfun : (fun y : ℝ ↦ Complex.I * (v : ℂ) + (k : ℂ) * (Real.tanh (a * y + b) : ℂ)) =
        fun y : ℝ ↦ Complex.I * (v : ℂ) + ((k * Real.tanh (a * y + b) : ℝ) : ℂ) := by
      ext y; push_cast; rfl
    rw [hfun]
    simpa only [zero_add] using (hasDerivAt_const x (Complex.I * (v : ℂ))).fun_add hc
  have hx : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id x)
  have hy : HasDerivAt (fun y : ℝ ↦ c * (y : ℂ) + d) c x := by
    simpa only [mul_one, add_zero] using (hx.const_mul c).fun_add (hasDerivAt_const x d)
  have hexp : HasDerivAt (fun y : ℝ ↦ Complex.exp (c * (y : ℂ) + d))
      (c * Complex.exp (c * (x : ℂ) + d)) x := by
    convert hy.cexp using 1; ring
  convert hamp.mul hexp using 1
  ring

private lemma hasDerivAt_nlsDarkOneSoliton_space (μ k τ ξ : ℝ) :
    HasDerivAt (nlsDarkOneSoliton μ k τ)
      (((k ^ 2 * (Real.cosh (k * (ξ - Real.sqrt (μ - k ^ 2) * τ)))⁻¹ ^ 2 : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((μ * τ : ℝ) : ℂ))) ξ := by
  set v : ℝ := Real.sqrt (μ - k ^ 2)
  have h := hasDerivAt_darkAnsatz v k k (-k * v * τ) 0 (-Complex.I * ((μ * τ : ℝ) : ℂ)) ξ
  have hfun : nlsDarkOneSoliton μ k τ = fun y : ℝ ↦
      (Complex.I * (v : ℂ) + (k : ℂ) * (Real.tanh (k * y + -k * v * τ) : ℂ)) *
        Complex.exp (0 * (y : ℂ) + -Complex.I * ((μ * τ : ℝ) : ℂ)) := by
    ext y; simp only [nlsDarkOneSoliton_apply, v, zero_mul, zero_add]; congr 3; ring_nf
  rw [hfun]
  have harg : k * ξ + -k * v * τ = k * (ξ - v * τ) := by ring
  simpa only [zero_mul, add_zero, zero_add, sq, harg] using h

/-- Global classical solution theorem for the defocusing dark one-soliton: for all $k^2 \le \mu$,
`Hirota.nlsDarkOneSoliton μ k` satisfies `Hirota.IsNLS1DSolOn Set.univ 1 (nlsDarkOneSoliton μ k)`.
-/
theorem isNLS1DSolOn_nlsDarkOneSoliton {μ k : ℝ} (hk : k ^ 2 ≤ μ) :
    IsNLS1DSolOn Set.univ 1 (nlsDarkOneSoliton μ k) := by
  rw [isNLS1DSolOn_iff]
  set v : ℝ := Real.sqrt (μ - k ^ 2)
  refine ⟨?_, ?_⟩
  · have hu : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ k * (p.2 - v * p.1)) :=
      contDiff_const.mul (contDiff_snd.sub (contDiff_const.mul contDiff_fst))
    have htanh_c : ContDiff ℝ 2
        (fun p : ℝ × ℝ ↦ (Real.tanh (k * (p.2 - v * p.1)) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (Real.contDiff_tanh.comp hu)
    have hamp : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦
        Complex.I * (v : ℂ) + (k : ℂ) * (Real.tanh (k * (p.2 - v * p.1)) : ℂ)) :=
      contDiff_const.add (contDiff_const.mul htanh_c)
    have hphase : ContDiff ℝ 2
        (fun p : ℝ × ℝ ↦ Complex.exp (-Complex.I * ((μ * p.1 : ℝ) : ℂ))) :=
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
        (contDiff_const.mul contDiff_fst))).cexp
    exact (hamp.mul hphase).contDiffOn
  · intro τ _ ξ
    have htime : HasDerivAt (fun s ↦ nlsDarkOneSoliton μ k s ξ)
        (((-(k ^ 2 * v * (Real.cosh (k * (ξ - v * τ)))⁻¹ ^ 2) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((μ * τ : ℝ) : ℂ)) +
          (-Complex.I * (μ : ℂ)) * nlsDarkOneSoliton μ k τ ξ) τ := by
      have h := hasDerivAt_darkAnsatz v k (-k * v) (k * ξ) (-Complex.I * (μ : ℂ)) 0 τ
      have hfun : (fun s ↦ nlsDarkOneSoliton μ k s ξ) = fun s : ℝ ↦
          (Complex.I * (v : ℂ) + (k : ℂ) * (Real.tanh (-k * v * s + k * ξ) : ℂ)) *
            Complex.exp (-Complex.I * (μ : ℂ) * (s : ℂ) + 0) := by
        ext s; simp only [nlsDarkOneSoliton_apply, v, add_zero]
        congr 2; · ring_nf
        · push_cast; ring
      rw [hfun]
      convert h using 1
      simp only [nlsDarkOneSoliton_apply, v, add_zero]
      have harg : -k * v * τ + k * ξ = k * (ξ - v * τ) := by ring
      have hexp : (-Complex.I * (μ : ℂ)) * (τ : ℂ) = -Complex.I * ((μ * τ : ℝ) : ℂ) := by
        push_cast; ring
      rw [harg, hexp]; push_cast; ring
    have hd1 : deriv (nlsDarkOneSoliton μ k τ) = fun y : ℝ ↦
        (((k ^ 2 * (Real.cosh (k * (y - v * τ)))⁻¹ ^ 2 : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((μ * τ : ℝ) : ℂ))) :=
      funext fun y ↦ (hasDerivAt_nlsDarkOneSoliton_space μ k τ y).deriv
    have hxi2 : iteratedDeriv 2 (nlsDarkOneSoliton μ k τ) ξ =
        ((-(2 * k ^ 3 * Real.tanh (k * (ξ - v * τ)) *
            (Real.cosh (k * (ξ - v * τ)))⁻¹ ^ 2) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((μ * τ : ℝ) : ℂ)) := by
      rw [iteratedDeriv_two_eq_deriv_deriv, hd1]
      have hu : HasDerivAt (fun y : ℝ ↦ k * (y - v * τ)) k ξ := by
        simpa only [id_eq, sub_zero, mul_one] using
          ((hasDerivAt_id ξ).fun_sub (hasDerivAt_const ξ (v * τ))).const_mul k
      have hsech : HasDerivAt (fun y : ℝ ↦ (Real.cosh (k * (y - v * τ)))⁻¹)
          ((-Real.tanh (k * (ξ - v * τ)) * (Real.cosh (k * (ξ - v * τ)))⁻¹) * k) ξ := by
        simpa only [Function.comp_def] using
          (Real.hasDerivAt_inv_cosh (k * (ξ - v * τ))).comp ξ hu
      have hsech_sq : HasDerivAt (fun y : ℝ ↦ k ^ 2 * (Real.cosh (k * (y - v * τ)))⁻¹ ^ 2)
          (-(2 * k ^ 3 * Real.tanh (k * (ξ - v * τ)) * (Real.cosh (k * (ξ - v * τ)))⁻¹ ^ 2)) ξ := by
        convert (hsech.pow 2).const_mul (k ^ 2) using 1
        simp only [Nat.cast_ofNat]; ring
      have hc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt ξ hsech_sq
      exact (hc.mul_const (Complex.exp (-Complex.I * ((μ * τ : ℝ) : ℂ)))).deriv
    rw [htime.deriv, hxi2, norm_sq_nlsDarkOneSoliton hk τ ξ, nlsDarkOneSoliton_apply]
    simp only [v, Complex.ofReal_one, one_mul, Complex.ofReal_neg, Complex.ofReal_sub,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_ofNat]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, hI2]; ring
    ring_nf
    simp only [hI2, hI3]
    ring

end Hirota
