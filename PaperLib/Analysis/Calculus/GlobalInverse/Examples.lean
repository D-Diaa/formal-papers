/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Calculus.GlobalInverse.Basic
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import PaperLib.Analysis.Calculus.GlobalInverse.HadamardLevy
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Separating Counterexamples and Global Diffeomorphism Hierarchy

This module collects explicit local-diffeomorphism counterexamples (`Complex.exp`, `Real.exp`,
`Real.arctan`), explicit maps establishing the strict three-level hierarchy of global
diffeomorphism criteria on $\mathbb{R}$ (`PaperLib.GlobalInverse.lipSinDiffeo`,
`PaperLib.GlobalInverse.cubicDiffeo`, `Real.arsinh`), and the zero-map obstruction
(`PaperLib.GlobalInverse.not_isContDiffDiffeomorph_zero`). All results are proved unconditionally
under standard Lean axioms.

## Main definitions

- `PaperLib.GlobalInverse.lipSinDiffeo`: the smooth Lipschitz perturbation
  $x \mapsto x + \frac{1}{2}\sin x$ on $\mathbb{R}$.
- `PaperLib.GlobalInverse.cubicDiffeo`: the smooth polynomial map $x \mapsto x + x^3$ on
  $\mathbb{R}$.

## Main results

- `PaperLib.GlobalInverse.isInvertible_fderiv_cexp`,
  `PaperLib.GlobalInverse.not_injective_cexp`,
  `PaperLib.GlobalInverse.not_surjective_cexp`,
  `PaperLib.GlobalInverse.not_isProperMap_cexp`,
  `PaperLib.GlobalInverse.not_isContDiffDiffeomorph_cexp`: $\exp : \mathbb{C} \to \mathbb{C}$ is
  a local diffeomorphism that is neither injective, surjective, proper, nor a global diffeomorphism.
- `PaperLib.GlobalInverse.isInvertible_fderiv_rexp`,
  `PaperLib.GlobalInverse.not_surjective_rexp`,
  `PaperLib.GlobalInverse.not_isProperMap_rexp`,
  `PaperLib.GlobalInverse.not_isContDiffDiffeomorph_rexp`,
  `PaperLib.GlobalInverse.isInvertible_fderiv_arctan`,
  `PaperLib.GlobalInverse.not_surjective_arctan`,
  `PaperLib.GlobalInverse.not_isProperMap_arctan`,
  `PaperLib.GlobalInverse.not_isContDiffDiffeomorph_arctan`: injective local diffeomorphisms on
  $\mathbb{R}$ that fail properness and surjectivity.
- `PaperLib.GlobalInverse.lipSinDiffeo_apply`, `PaperLib.GlobalInverse.lipSinDiffeo_zero`,
  `PaperLib.GlobalInverse.contDiff_lipSinDiffeo`,
  `PaperLib.GlobalInverse.hasDerivAt_lipSinDiffeo`,
  `PaperLib.GlobalInverse.lipschitzWith_lipSinDiffeo_sub_id`,
  `PaperLib.GlobalInverse.isContDiffDiffeomorph_lipSinDiffeo`,
  `PaperLib.GlobalInverse.cubicDiffeo_apply`, `PaperLib.GlobalInverse.cubicDiffeo_zero`,
  `PaperLib.GlobalInverse.contDiff_cubicDiffeo`, `PaperLib.GlobalInverse.hasDerivAt_cubicDiffeo`,
  `PaperLib.GlobalInverse.isContDiffDiffeomorph_cubicDiffeo`,
  `PaperLib.GlobalInverse.not_lipschitzWith_cubicDiffeo_sub`,
  `PaperLib.GlobalInverse.isContDiffDiffeomorph_arsinh`,
  `PaperLib.GlobalInverse.isProperMap_arsinh`,
  `PaperLib.GlobalInverse.exists_lt_inv_norm_fderiv_arsinh`: the strict three-level separation
  hierarchy on $\mathbb{R}$ (Lipschitz perturbation $\subsetneq$ Hadamard–Lévy $\subsetneq$
  finite-dimensional properness).
- `PaperLib.GlobalInverse.not_isContDiffDiffeomorph_zero`: on any nontrivial normed space, the
  zero map $0 : E \to F$ is not a global $C^n$ diffeomorphism.

## References

- [W. Rudin, *Real and Complex Analysis*][rudin1987], 3rd ed., McGraw-Hill, New York (1987),
  Ch. 1 and Ch. 10, ISBN 0-07-100276-6.
- [W. Rudin, *Functional Analysis*][rudin1991], 2nd ed., McGraw-Hill, New York (1991),
  Ch. 1 and Ch. 5, ISBN 0-07-054236-8, Zbl 0867.46001.

## Tags

global inverse function theorem, diffeomorphism, Hadamard-Levy, proper map, counterexample
-/

public section

noncomputable section

open Function
open scoped ContDiff NNReal

namespace PaperLib.GlobalInverse

private lemma isInvertible_fderiv_of_hasDerivAt_ne_zero {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {f : 𝕜 → 𝕜} {x c : 𝕜} (hd : HasDerivAt f c x) (hc : c ≠ 0) :
    (fderiv 𝕜 f x).IsInvertible :=
  ⟨ContinuousLinearEquiv.smulLeft (Units.mk0 c hc), by
    rw [hd.hasFDerivAt.fderiv]
    ext
    simp⟩

/-! ### Local Diffeomorphism Counterexamples -/

section Counterexamples

/-- At every $z \in \mathbb{C}$, $D\exp(z)$ is invertible in
$\mathcal{L}(\mathbb{C}, \mathbb{C})$. -/
theorem isInvertible_fderiv_cexp (z : ℂ) : (fderiv ℂ Complex.exp z).IsInvertible :=
  isInvertible_fderiv_of_hasDerivAt_ne_zero (Complex.hasDerivAt_exp z) (Complex.exp_ne_zero z)

/-- The complex exponential $\exp : \mathbb{C} \to \mathbb{C}$ is not injective. -/
theorem not_injective_cexp : ¬ Injective Complex.exp := fun hinj ↦ by
  have h1 : Complex.exp (2 * Real.pi * Complex.I) = Complex.exp 0 := by
    rw [Complex.exp_two_pi_mul_I, Complex.exp_zero]
  exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero))
    Complex.I_ne_zero (hinj h1)

/-- The complex exponential $\exp : \mathbb{C} \to \mathbb{C}$ is not surjective. -/
theorem not_surjective_cexp : ¬ Surjective Complex.exp := fun hsurj ↦ by
  obtain ⟨z, hz⟩ := hsurj 0
  exact Complex.exp_ne_zero z hz

/-- The complex exponential $\exp : \mathbb{C} \to \mathbb{C}$ is not proper. -/
theorem not_isProperMap_cexp : ¬ IsProperMap Complex.exp := fun hprop ↦
  not_injective_cexp ((isContDiffDiffeomorph_iff_isProperMap_of_finiteDimensional (n := ∞)
    (by simp) Complex.contDiff_exp isInvertible_fderiv_cexp).2 hprop).injective

/-- Despite everywhere-invertible derivatives, $\exp : \mathbb{C} \to \mathbb{C}$ is not a global
$C^\infty$ diffeomorphism. -/
theorem not_isContDiffDiffeomorph_cexp : ¬ IsContDiffDiffeomorph ℂ ∞ Complex.exp :=
  fun h ↦ not_injective_cexp h.injective

/-- At every $x \in \mathbb{R}$, $D\exp(x)$ is invertible in
$\mathcal{L}(\mathbb{R}, \mathbb{R})$. -/
theorem isInvertible_fderiv_rexp (x : ℝ) : (fderiv ℝ Real.exp x).IsInvertible :=
  isInvertible_fderiv_of_hasDerivAt_ne_zero (Real.hasDerivAt_exp x) (Real.exp_pos x).ne'

/-- The real exponential $\exp : \mathbb{R} \to \mathbb{R}$ is not surjective. -/
theorem not_surjective_rexp : ¬ Surjective Real.exp := fun hsurj ↦ by
  obtain ⟨x, hx⟩ := hsurj 0
  exact (Real.exp_pos x).ne' hx

/-- The real exponential $\exp : \mathbb{R} \to \mathbb{R}$ is not proper. -/
theorem not_isProperMap_rexp : ¬ IsProperMap Real.exp := fun hprop ↦
  not_surjective_rexp ((isContDiffDiffeomorph_iff_isProperMap_of_finiteDimensional (n := ∞)
    (by simp) Real.contDiff_exp isInvertible_fderiv_rexp).2 hprop).surjective

/-- Despite being injective with everywhere-invertible derivative, $\exp : \mathbb{R} \to
\mathbb{R}$ is not a global $C^\infty$ diffeomorphism. -/
theorem not_isContDiffDiffeomorph_rexp : ¬ IsContDiffDiffeomorph ℝ ∞ Real.exp :=
  fun h ↦ not_surjective_rexp h.surjective

/-- At every $x \in \mathbb{R}$, $D\arctan(x)$ is invertible in
$\mathcal{L}(\mathbb{R}, \mathbb{R})$. -/
theorem isInvertible_fderiv_arctan (x : ℝ) : (fderiv ℝ Real.arctan x).IsInvertible :=
  isInvertible_fderiv_of_hasDerivAt_ne_zero (Real.hasDerivAt_arctan x)
    (one_div_ne_zero (by positivity))

/-- The map $\arctan : \mathbb{R} \to \mathbb{R}$ is not surjective. -/
theorem not_surjective_arctan : ¬ Surjective Real.arctan := fun hsurj ↦ by
  obtain ⟨x, hx⟩ := hsurj Real.pi
  linarith [Real.arctan_lt_pi_div_two x, Real.pi_pos]

/-- The map $\arctan : \mathbb{R} \to \mathbb{R}$ is not proper. -/
theorem not_isProperMap_arctan : ¬ IsProperMap Real.arctan := fun hprop ↦
  not_surjective_arctan ((isContDiffDiffeomorph_iff_isProperMap_of_finiteDimensional (n := ∞)
    (by simp) Real.contDiff_arctan isInvertible_fderiv_arctan).2 hprop).surjective

/-- Despite being strictly increasing with everywhere-invertible derivative, $\arctan : \mathbb{R}
\to \mathbb{R}$ is not a global $C^\infty$ diffeomorphism. -/
theorem not_isContDiffDiffeomorph_arctan : ¬ IsContDiffDiffeomorph ℝ ∞ Real.arctan :=
  fun h ↦ not_surjective_arctan h.surjective

end Counterexamples

/-! ### Strict Three-Level Hierarchy on $\mathbb{R}$ -/

section Hierarchy

/-- The smooth Lipschitz perturbation $f_{\mathrm{lip}}(x) = x + \frac{1}{2}\sin x$ on
$\mathbb{R}$. -/
@[expose] def lipSinDiffeo (x : ℝ) : ℝ := x + (1 / 2 : ℝ) * Real.sin x

/-- Pointwise evaluation formula for `lipSinDiffeo`. -/
theorem lipSinDiffeo_apply (x : ℝ) : lipSinDiffeo x = x + (1 / 2 : ℝ) * Real.sin x := rfl

/-- Value of `lipSinDiffeo` at `0`. -/
@[simp] theorem lipSinDiffeo_zero : lipSinDiffeo 0 = 0 := by
  rw [lipSinDiffeo_apply, Real.sin_zero, mul_zero, add_zero]

/-- Smoothness of `lipSinDiffeo` of arbitrary order $n \in \mathbb{N} \cup \{\infty, \omega\}$. -/
@[fun_prop] theorem contDiff_lipSinDiffeo {n : ℕ∞ω} : ContDiff ℝ n lipSinDiffeo := by
  change ContDiff ℝ n (fun x : ℝ ↦ x + (1 / 2 : ℝ) * Real.sin x)
  fun_prop

/-- Derivative of `lipSinDiffeo` at every $x \in \mathbb{R}$. -/
theorem hasDerivAt_lipSinDiffeo (x : ℝ) :
    HasDerivAt lipSinDiffeo (1 + (1 / 2 : ℝ) * Real.cos x) x := by
  change HasDerivAt (fun t : ℝ ↦ t + (1 / 2 : ℝ) * Real.sin t) (1 + (1 / 2 : ℝ) * Real.cos x) x
  exact (hasDerivAt_id x).add ((Real.hasDerivAt_sin x).const_mul (1 / 2 : ℝ))

/-- The perturbation $x \mapsto f_{\mathrm{lip}}(x) - x = \frac{1}{2}\sin x$ is
$\frac{1}{2}$-Lipschitz on $\mathbb{R}$. -/
theorem lipschitzWith_lipSinDiffeo_sub_id :
    LipschitzWith (1 / 2 : ℝ≥0) (fun x : ℝ ↦ lipSinDiffeo x - x) := by
  have hsub : (fun x : ℝ ↦ lipSinDiffeo x - x) = fun x : ℝ ↦ (1 / 2 : ℝ) * Real.sin x := by
    ext x
    rw [lipSinDiffeo_apply, add_sub_cancel_left]
  rw [hsub]
  refine lipschitzWith_of_nnNorm_deriv_le (by fun_prop) fun x ↦ ?_
  have hd : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.sin t) ((1 / 2 : ℝ) * Real.cos x) x := by
    simpa using (Real.hasDerivAt_sin x).const_mul (1 / 2 : ℝ)
  rw [hd.deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
  push_cast
  nlinarith [Real.abs_cos_le_one x]

/-- $f_{\mathrm{lip}}(x) = x + \frac{1}{2}\sin x$ is a global $C^\infty$ diffeomorphism of
$\mathbb{R}$ via the Lipschitz perturbation theorem. -/
theorem isContDiffDiffeomorph_lipSinDiffeo : IsContDiffDiffeomorph ℝ ∞ lipSinDiffeo := by
  have hlip : LipschitzWith (1 / 2 : ℝ≥0) (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.sin x) := by
    simpa only [lipSinDiffeo_apply, add_sub_cancel_left] using lipschitzWith_lipSinDiffeo_sub_id
  have hnorm : ((1 / 2 : ℝ≥0) : ℝ) *
      ‖((ContinuousLinearEquiv.refl ℝ ℝ).symm : ℝ →L[ℝ] ℝ)‖ < 1 := by
    have hle : ‖((ContinuousLinearEquiv.refl ℝ ℝ).symm : ℝ →L[ℝ] ℝ)‖ ≤ 1 :=
      ContinuousLinearMap.norm_id_le
    push_cast
    linarith
  have hadd : (fun x : ℝ ↦ (ContinuousLinearEquiv.refl ℝ ℝ) x + (1 / 2 : ℝ) * Real.sin x) =
      lipSinDiffeo := by
    ext x
    rfl
  exact hadd ▸ (ContinuousLinearEquiv.refl ℝ ℝ).isContDiffDiffeomorph_add_lipschitz (n := ∞)
    (by simp) hlip (by fun_prop) hnorm

/-- The cubic map $f_{\mathrm{cub}}(x) = x + x^3$ on $\mathbb{R}$. -/
@[expose] def cubicDiffeo (x : ℝ) : ℝ := x + x ^ 3

/-- Pointwise evaluation formula for `cubicDiffeo`. -/
theorem cubicDiffeo_apply (x : ℝ) : cubicDiffeo x = x + x ^ 3 := rfl

/-- Value of `cubicDiffeo` at `0`. -/
@[simp] theorem cubicDiffeo_zero : cubicDiffeo 0 = 0 := by
  rw [cubicDiffeo_apply, zero_pow (by decide), add_zero]

/-- Smoothness of `cubicDiffeo` of arbitrary order $n \in \mathbb{N} \cup \{\infty, \omega\}$. -/
@[fun_prop] theorem contDiff_cubicDiffeo {n : ℕ∞ω} : ContDiff ℝ n cubicDiffeo := by
  change ContDiff ℝ n (fun x : ℝ ↦ x + x ^ 3)
  fun_prop

/-- Derivative of `cubicDiffeo` at every $x \in \mathbb{R}$. -/
theorem hasDerivAt_cubicDiffeo (x : ℝ) : HasDerivAt cubicDiffeo (1 + 3 * x ^ 2) x := by
  change HasDerivAt (fun t : ℝ ↦ t + t ^ 3) (1 + 3 * x ^ 2) x
  simpa using (hasDerivAt_id x).fun_add (hasDerivAt_pow 3 x)

/-- $f_{\mathrm{cub}}(x) = x + x^3$ is a global $C^\infty$ diffeomorphism of $\mathbb{R}$ via the
Hadamard–Lévy theorem with $M = 1$. -/
theorem isContDiffDiffeomorph_cubicDiffeo : IsContDiffDiffeomorph ℝ ∞ cubicDiffeo := by
  let c : ℝ → ℝ := fun x ↦ 1 + 3 * x ^ 2
  have hc_ge : ∀ x : ℝ, 1 ≤ c x := fun x ↦ by dsimp [c]; nlinarith [sq_nonneg x]
  have hc_ne : ∀ x : ℝ, c x ≠ 0 := fun x ↦ by linarith [hc_ge x]
  let e : ℝ → ℝ ≃L[ℝ] ℝ := fun x ↦ ContinuousLinearEquiv.smulLeft (Units.mk0 (c x) (hc_ne x))
  have he : ∀ x : ℝ, (e x : ℝ →L[ℝ] ℝ) = fderiv ℝ cubicDiffeo x := fun x ↦ by
    rw [(hasDerivAt_cubicDiffeo x).hasFDerivAt.fderiv]
    ext
    simp [e, c]
  have hM : ∀ x : ℝ, ‖((e x).symm : ℝ →L[ℝ] ℝ)‖ ≤ 1 := fun x ↦ by
    have hsymm : ((e x).symm : ℝ →L[ℝ] ℝ) = (ContinuousLinearMap.id ℝ ℝ).smulRight (c x)⁻¹ := by
      ext
      apply (e x).injective
      simp [e, mul_inv_cancel₀ (hc_ne x)]
    rw [hsymm, ContinuousLinearMap.norm_smulRight_apply, ContinuousLinearMap.norm_id, one_mul,
      Real.norm_of_nonneg (inv_nonneg.2 (zero_le_one.trans (hc_ge x)))]
    exact inv_le_one_of_one_le₀ (hc_ge x)
  exact isContDiffDiffeomorph_of_norm_fderiv_symm_le (by simp) contDiff_cubicDiffeo he hM

/-- For every $L : \mathbb{R} \to_L \mathbb{R}$ and $K \ge 0$, $x \mapsto f_{\mathrm{cub}}(x) -
L(x)$ is not globally $K$-Lipschitz on $\mathbb{R}$. -/
theorem not_lipschitzWith_cubicDiffeo_sub (L : ℝ →L[ℝ] ℝ) (K : ℝ≥0) :
    ¬ LipschitzWith K (fun x : ℝ ↦ cubicDiffeo x - L x) := fun hlip ↦ by
  -- Step 1: Choose `a = |1 - L 1| + K + 1 ≥ 1` and evaluate `h a - h 0`.
  let a : ℝ := |1 - L 1| + K + 1
  have ha_pos : 0 < a := by positivity
  have ha_ge_one : 1 ≤ a := by
    have : 0 ≤ |1 - L 1| + (K : ℝ) := by positivity
    dsimp [a]
    linarith
  have hdist := hlip.norm_sub_le a 0
  have hL : L a = a * L 1 := by simpa only [smul_eq_mul, mul_one] using L.map_smul a (1 : ℝ)
  have hval : cubicDiffeo a - L a - (cubicDiffeo 0 - L 0) = a * (a ^ 2 + (1 - L 1)) := by
    rw [cubicDiffeo_apply, cubicDiffeo_zero, map_zero, hL]
    ring
  -- Step 2: Lower-bound `|h a - h 0|` strictly above `K * a` to contradict `K`-Lipschitzness.
  rw [hval, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos ha_pos] at hdist
  have hsq : a ≤ a ^ 2 := by nlinarith
  have hlow : (K : ℝ) + 1 ≤ a ^ 2 + (1 - L 1) := by
    have habs : -(1 - L 1) ≤ |1 - L 1| := neg_le_abs _
    dsimp [a] at hsq
    linarith
  nlinarith [hlow.trans (le_abs_self _)]

/-- $\mathrm{arsinh} : \mathbb{R} \to \mathbb{R}$ is a global $C^\infty$ diffeomorphism (with
smooth inverse $\sinh$). -/
theorem isContDiffDiffeomorph_arsinh : IsContDiffDiffeomorph ℝ ∞ Real.arsinh :=
  isContDiffDiffeomorph_iff.2
    ⟨Real.contDiff_arsinh, Real.sinh, fun x ↦ Real.sinh_arsinh x, fun x ↦ Real.arsinh_sinh x,
      Real.contDiff_sinh⟩

/-- $\mathrm{arsinh} : \mathbb{R} \to \mathbb{R}$ is a proper map. -/
theorem isProperMap_arsinh : IsProperMap Real.arsinh :=
  Real.sinhHomeomorph.symm.isProperMap

/-- The inverse-derivative norm $\|(D\mathrm{arsinh}(x))^{-1}\| = \sqrt{1 + x^2}$ is unbounded on
$\mathbb{R}$, separating proper finite-dimensional diffeomorphisms from Hadamard–Lévy. -/
theorem exists_lt_inv_norm_fderiv_arsinh (M : ℝ) :
    ∃ x : ℝ, M < ‖fderiv ℝ Real.arsinh x‖⁻¹ := by
  let x : ℝ := max M 0 + 1
  refine ⟨x, ?_⟩
  have hx_pos : 0 < x := by positivity
  have hinv_nn : 0 ≤ (√(1 + x ^ 2))⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
  have hf : fderiv ℝ Real.arsinh x =
      (ContinuousLinearMap.id ℝ ℝ).smulRight (√(1 + x ^ 2))⁻¹ :=
    (Real.hasDerivAt_arsinh x).hasFDerivAt.fderiv
  have hnorm : ‖fderiv ℝ Real.arsinh x‖ = (√(1 + x ^ 2))⁻¹ := by
    rw [hf, ContinuousLinearMap.norm_smulRight_apply, ContinuousLinearMap.norm_id, one_mul,
      Real.norm_of_nonneg hinv_nn]
  rw [hnorm, inv_inv]
  have hx_le : x ≤ √(1 + x ^ 2) :=
    (Real.sqrt_sq hx_pos.le).symm.trans_le (Real.sqrt_le_sqrt (by linarith))
  exact (by dsimp [x]; linarith [le_max_left M 0] : M < x).trans_le hx_le

end Hierarchy

/-! ### Zero Map Obstruction and Sanity Examples -/

section ZeroObstruction

/-- On any nontrivial normed space $E$, the zero map $0 : E \to F$ is not a global $C^n$
diffeomorphism. -/
theorem not_isContDiffDiffeomorph_zero {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Nontrivial E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (n : ℕ∞ω) :
    ¬ IsContDiffDiffeomorph 𝕜 n (0 : E → F) := by
  intro h
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  exact hx (h.injective rfl)

-- Non-vacuity sanity check: `ℝ` carries a nonlinear global `C^∞` diffeomorphism (`cubicDiffeo`).
example : ∃ f : ℝ → ℝ, IsContDiffDiffeomorph ℝ ∞ f :=
  ⟨cubicDiffeo, isContDiffDiffeomorph_cubicDiffeo⟩

-- Non-tautology sanity check: on every nontrivial normed space `E`, `0` is `C^n` yet fails to be
-- a global `C^n` diffeomorphism.
example {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [Nontrivial E] (n : ℕ∞ω) :
    ∃ f : E → E, ContDiff 𝕜 n f ∧ ¬ IsContDiffDiffeomorph 𝕜 n f :=
  ⟨0, contDiff_const, not_isContDiffDiffeomorph_zero n⟩

end ZeroObstruction

end PaperLib.GlobalInverse

end

end
