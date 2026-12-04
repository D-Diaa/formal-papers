/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.IdelicZeta.Sec3_4_2P2.AsymptoticResidue
public import PaperLib.NumberTheory.IdelicZeta.Sec3_4_2P2.DedekindStripGrowth
public import PaperLib.NumberTheory.IdelicZeta.Sec3_4_2P2.EulerFactors
public import PaperLib.NumberTheory.IdelicZeta.Sec3_4_2P2.MontelBounds

import Mathlib.Analysis.MellinInversion

/-!
# Vertical-Strip Schwartz Products and Mellin Asymptotic Expansions

This module develops vertical-strip Schwartz factorization results for global Dedekind zeta
products together with Fourier–Mellin asymptotic expansions and Montel-uniform remainder bounds:

1. **Product-structure vertical-strip Schwartz factorization**:
   Given a finite set `S` of finite places of a number field `K`, a vertical-strip Schwartz
   function `F : ℂ → ℂ` on an open interval `I : Set ℝ`, a finite family `g` of entire
   vertically periodic functions, and a polynomial `p : Polynomial ℂ`, the cleared products
   `F s * eulerPoly S s * dedekindZetaCleared K s`,
   `F s * (∏ i, g i s) * eulerPoly S s * dedekindZetaCleared K s`, and
   `F s * p.eval s * eulerPoly S s * dedekindZetaCleared K s` remain in `IsVerticalStripSchwartz`
   on `I`.
2. **Fourier–Mellin asymptotic expansion**:
   For any function `g : ℝ → ℂ` continuous on `(0, ∞)` whose Mellin transform converges on a
   vertical line `Re s = σ > 1` and agrees there with a meromorphic continuation `Z : ℂ → ℂ`
   admitting a vertical-strip Schwartz quotient factorization `Z s = Φ s / (p.eval s * s * (s - 1))`
   on `Re s > -N - ε` with at most simple poles at `s = 0` (residue `r₀`) and `s = 1`
   (residue `r₁`), Fourier–Mellin inversion and contour shifting give
   `g t - (t : ℂ)⁻¹ * r₁ - r₀ = mellinInv (-N) Z t` and the `O(t ^ N)` remainder estimate
   `‖g t - (t : ℂ)⁻¹ * r₁ - r₀‖ ≤ t ^ N / (2 * π) * ∫ x, ‖Z (-N + i x)‖` for all `t > 0`.
3. **Montel-uniform asymptotic bounds**:
   When a family `g : E → ℝ → ℂ` indexed by a regular `T1Space` Montel space `E` satisfies the
   polynomial-factored Mellin continuation hypotheses for every `f : E` and the `L¹` norm
   functional `f ↦ ∫ x, ‖Z f (-N + i x)‖` is continuous on `E`, Montel compactness yields a
   uniform constant `C_B ≥ 0` over any von Neumann bounded subset `B ⊆ E` with
   `‖g f t - (t : ℂ)⁻¹ * r₁ f - r₀ f‖ ≤ C_B * t ^ N` for all `f ∈ B` and `t > 0`.

## Main declarations

- `PaperLib.IdelicZeta.isVerticalStripSchwartz_clearedGlobalProduct`,
  `PaperLib.IdelicZeta.isVerticalStripSchwartz_mul_periodic_euler_dedekind`,
  `PaperLib.IdelicZeta.isVerticalStripSchwartz_mul_polynomial_clearedGlobalProduct`:
  vertical-strip Schwartz stability under finite-place Euler polynomials, vertically periodic entire
  factors, complex polynomials, and `dedekindZetaCleared K`.
- `PaperLib.IdelicZeta.mellin_asymptotic_expansion_of_poly_factorization`:
  Fourier–Mellin contour-shift identity and `O(t ^ N)` remainder bound for a function `g : ℝ → ℂ`
  continuous on `(0, ∞)` with simple poles at `s = 0` and `s = 1`.
- `PaperLib.IdelicZeta.uniform_mellin_asymptotic_bound_of_isMontelSpace`:
  uniform `O(t ^ N)` asymptotic bound over any von Neumann bounded subset of a Montel space.
-/

public section

noncomputable section

open Complex Filter IsDedekindDomain MeasureTheory Metric NumberField Set Topology
open NumberField.IdelicZeta
open scoped NNReal Real

namespace PaperLib.IdelicZeta

/-! ### Part 1: Vertical-Strip Schwartz Factorization with Euler, Periodic, and Dedekind Factors -/

section SchwartzFactorization

variable (K : Type*) [Field K] [NumberField K]

/-- **Vertical-strip Schwartz stability under Euler-polynomial and Dedekind-zeta factors**:
if `F` belongs to `IsVerticalStripSchwartz` on an open interval `I : Set ℝ`, then for any finite
set of finite places `S : Finset (HeightOneSpectrum (𝓞 K))`, the product
`s ↦ F s * eulerPoly S s * dedekindZetaCleared K s` also belongs to `IsVerticalStripSchwartz` on
`I`. -/
theorem isVerticalStripSchwartz_clearedGlobalProduct {I : Set ℝ} (hI : IsOpen I)
    (S : Finset (HeightOneSpectrum (𝓞 K))) {F : ℂ → ℂ} (hF : IsVerticalStripSchwartz F I) :
    IsVerticalStripSchwartz
      (fun s : ℂ ↦ F s * eulerPoly S s * dedekindZetaCleared K s) I := by
  have hFE : IsVerticalStripSchwartz (fun s : ℂ ↦ F s * eulerPoly S s) I :=
    IsVerticalStripSchwartz.mul_of_deriv_bounded hI hF
      (differentiable_eulerPoly S).differentiableOn
      (fun a b _ n ↦ exists_norm_iteratedDeriv_eulerPoly_le S a b n)
  exact hFE.mul_of_hasVerticalStripGrowth hI
    (differentiable_dedekindZetaCleared K).differentiableOn
    (hasVerticalStripGrowth_dedekindZetaCleared K)

/-- **Vertical-strip Schwartz preservation with finite-place Euler polynomials, vertically periodic
entire factors, and the cleared Dedekind zeta function**:
if `F` is vertical-strip Schwartz on an open set `I`, `g : ι → ℂ → ℂ` is a finite family of
entire vertically periodic functions with positive imaginary periods `T i > 0`, and `S` is a
finite set of finite places of `K`, then
`s ↦ F s * (∏ i, g i s) * eulerPoly S s * dedekindZetaCleared K s`
belongs to `IsVerticalStripSchwartz` on `I`. -/
theorem isVerticalStripSchwartz_mul_periodic_euler_dedekind {ι : Type*} [Fintype ι]
    {I : Set ℝ} (hI : IsOpen I) (S : Finset (HeightOneSpectrum (𝓞 K)))
    {F : ℂ → ℂ} (hF : IsVerticalStripSchwartz F I)
    {g : ι → ℂ → ℂ} {T : ι → ℝ}
    (hg_diff : ∀ i, Differentiable ℂ (g i))
    (hT_pos : ∀ i, 0 < T i)
    (hg_per : ∀ i s, g i (s + (T i : ℂ) * Complex.I) = g i s) :
    IsVerticalStripSchwartz
      (fun s : ℂ ↦ F s * (∏ i : ι, g i s) * eulerPoly S s * dedekindZetaCleared K s) I := by
  classical
  have hprod : ∀ (sFin : Finset ι),
      IsVerticalStripSchwartz (fun s : ℂ ↦ F s * ∏ i ∈ sFin, g i s) I := by
    intro sFin
    induction sFin using Finset.induction_on with
    | empty =>
      simpa using hF
    | insert a sFin ha ih =>
      have heq : (fun s : ℂ ↦ F s * ∏ i ∈ insert a sFin, g i s) =
          fun s : ℂ ↦ (F s * ∏ i ∈ sFin, g i s) * g a s := by
        funext s
        rw [Finset.prod_insert ha]
        ring
      rw [heq]
      refine IsVerticalStripSchwartz.mul_of_deriv_bounded hI ih (hg_diff a).differentiableOn
        fun c d _ n ↦ ?_
      rcases le_or_gt c d with hcd | hdc
      · exact exists_norm_iteratedDeriv_le_of_periodic_im (hg_diff a) (hT_pos a) (hg_per a) hcd n
      · exact ⟨1, zero_lt_one, fun s hs ↦ absurd (hs.1.trans hs.2) (not_le.mpr hdc)⟩
  exact isVerticalStripSchwartz_clearedGlobalProduct K hI S (hprod Finset.univ)

/-- **Vertical-strip Schwartz regularity with an explicit clearing polynomial `p`**:
if `F` is vertical-strip Schwartz on an open set `I`, `p : Polynomial ℂ` is any polynomial, and
`S` is a finite set of finite places of `K`, then
`s ↦ F s * p.eval s * eulerPoly S s * dedekindZetaCleared K s`
belongs to `IsVerticalStripSchwartz` on `I`. -/
theorem isVerticalStripSchwartz_mul_polynomial_clearedGlobalProduct {I : Set ℝ} (hI : IsOpen I)
    (S : Finset (HeightOneSpectrum (𝓞 K))) (p : Polynomial ℂ)
    {F : ℂ → ℂ} (hF : IsVerticalStripSchwartz F I) :
    IsVerticalStripSchwartz
      (fun s : ℂ ↦ F s * p.eval s * eulerPoly S s * dedekindZetaCleared K s) I := by
  have hp_growth : TauCeti.HasVerticalStripGrowth (fun s : ℂ ↦ p.eval s) := by
    rw [TauCeti.hasVerticalStripGrowth_iff]
    intro a b hab
    set M : ℝ := max |a| |b| + 1
    have hM_pos : 0 < M := by positivity
    set C : ℝ := ∑ i ∈ Finset.range (p.natDegree + 1), ‖p.coeff i‖ * M ^ i + 1
    refine ⟨C, by positivity, (p.natDegree : ℝ), Nat.cast_nonneg _, 0, le_rfl, fun s hs _ ↦ ?_⟩
    have hre : |s.re| ≤ max |a| |b| := abs_le_max_abs_abs hs.1 hs.2
    have hnorm_s : ‖s‖ ≤ M * (1 + |s.im|) := by
      have h1 := Complex.norm_le_abs_re_add_abs_im s
      have hM1 : 1 ≤ M := by dsimp [M]; linarith [abs_nonneg a, le_max_left |a| |b|]
      dsimp [M]
      nlinarith [abs_nonneg s.im]
    rw [Polynomial.eval_eq_sum_range]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ i ∈ Finset.range (p.natDegree + 1),
        ‖p.coeff i * s ^ i‖ ≤ (‖p.coeff i‖ * M ^ i) * (1 + |s.im|) ^ p.natDegree := by
      intro i hi
      have hi_le : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [norm_mul, norm_pow]
      have h1 : ‖s‖ ^ i ≤ (M * (1 + |s.im|)) ^ i :=
        pow_le_pow_left₀ (norm_nonneg s) hnorm_s i
      have h2 : (1 + |s.im|) ^ i ≤ (1 + |s.im|) ^ p.natDegree :=
        pow_le_pow_right₀ (by linarith [abs_nonneg s.im]) hi_le
      calc ‖p.coeff i‖ * ‖s‖ ^ i
          ≤ ‖p.coeff i‖ * (M * (1 + |s.im|)) ^ i :=
            mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
        _ = (‖p.coeff i‖ * M ^ i) * (1 + |s.im|) ^ i := by rw [mul_pow]; ring
        _ ≤ (‖p.coeff i‖ * M ^ i) * (1 + |s.im|) ^ p.natDegree :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
    calc ∑ i ∈ Finset.range (p.natDegree + 1), ‖p.coeff i * s ^ i‖
        ≤ ∑ i ∈ Finset.range (p.natDegree + 1),
            (‖p.coeff i‖ * M ^ i) * (1 + |s.im|) ^ p.natDegree :=
          Finset.sum_le_sum hterm
      _ = (∑ i ∈ Finset.range (p.natDegree + 1), ‖p.coeff i‖ * M ^ i) *
            (1 + |s.im|) ^ p.natDegree := (Finset.sum_mul _ _ _).symm
      _ ≤ C * (1 + |s.im|) ^ p.natDegree := by
          gcongr
          simp [C]
      _ = C * (1 + |s.im|) ^ (p.natDegree : ℝ) := by rw [Real.rpow_natCast]
  have hFp : IsVerticalStripSchwartz (fun s : ℂ ↦ F s * p.eval s) I :=
    hF.mul_of_hasVerticalStripGrowth hI p.differentiable.differentiableOn hp_growth
  exact isVerticalStripSchwartz_clearedGlobalProduct K hI S hFp

end SchwartzFactorization

/-! ### Part 2: Fourier–Mellin Asymptotic Expansion with Simple Poles at `0` and `1` -/

section MellinAsymptoticExpansion

/-- **Fourier–Mellin asymptotic expansion for polynomial-factored Schwartz quotients**:
let `g : ℝ → ℂ` be continuous on `(0, ∞)`. Suppose its Mellin transform `mellin g` converges on
the vertical line `Re s = σ > 1` and agrees there with a meromorphic continuation `Z : ℂ → ℂ`
satisfying the vertical-strip Schwartz quotient factorization
`Z s = Φ s / (p.eval s * s * (s - 1))` on `{s | -N - ε < s.re} \ S` (`N > 0`, `ε > 0`, `p ≠ 0`,
`S` finite), holomorphic on `{s | -N - ε < s.re} \ {0, 1}` with at most simple poles at `s = 0`
(residue `r₀`) and `s = 1` (residue `r₁`). Then for every `t > 0`:
1. `g t - (t : ℂ)⁻¹ * r₁ - r₀ = mellinInv (-N) Z t`, and
2. `‖g t - (t : ℂ)⁻¹ * r₁ - r₀‖ ≤ t ^ N / (2 * π) * ∫ x, ‖Z (-N + i x)‖`. -/
theorem mellin_asymptotic_expansion_of_poly_factorization
    {g : ℝ → ℂ} (hg : ContinuousOn g (Set.Ioi (0 : ℝ)))
    {N : ℕ} (hN : 0 < N) {ε : ℝ} (hε : 0 < ε)
    {Φ Z : ℂ → ℂ} {p : Polynomial ℂ} (hp : p ≠ 0) {S : Finset ℂ}
    (hΦ : IsVerticalStripSchwartz Φ (Set.Ioi (-(N : ℝ) - ε)))
    (hZ_eq : ∀ s : ℂ, -(N : ℝ) - ε < s.re → s ∉ S →
      Z s = Φ s / (p.eval s * s * (s - 1)))
    (hZ_diff : DifferentiableOn ℂ Z ({s : ℂ | -(N : ℝ) - ε < s.re} \ ({0, 1} : Set ℂ)))
    {r₀ r₁ : ℂ}
    (hmero₀ : MeromorphicAt Z 0) (hord₀ : ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt Z 0)
    (hres₀ : TauCeti.Contour.residue Z 0 = r₀)
    (hmero₁ : MeromorphicAt Z 1) (hord₁ : ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt Z 1)
    (hres₁ : TauCeti.Contour.residue Z 1 = r₁)
    {σ : ℝ} (hσ : 1 < σ)
    (hconv : MellinConvergent g (σ : ℂ))
    (hmellin_eq : ∀ y : ℝ,
      mellin g ((σ : ℂ) + (y : ℂ) * Complex.I) = Z ((σ : ℂ) + (y : ℂ) * Complex.I))
    {t : ℝ} (ht : 0 < t) :
    g t - (t : ℂ)⁻¹ * r₁ - r₀ = mellinInv (-(N : ℝ)) Z t ∧
    ‖g t - (t : ℂ)⁻¹ * r₁ - r₀‖ ≤
      t ^ N / (2 * Real.pi) * ∫ x : ℝ, ‖Z ((-(N : ℝ) : ℂ) + (x : ℂ) * Complex.I)‖ := by
  have hq_ne : p * Polynomial.X * (Polynomial.X - Polynomial.C 1) ≠ 0 := by
    have hX1 : (Polynomial.X - Polynomial.C (1 : ℂ) : Polynomial ℂ) ≠ 0 := by
      intro h0
      have hval := congrArg (Polynomial.eval (0 : ℂ)) h0
      simp at hval
    exact mul_ne_zero (mul_ne_zero hp Polynomial.X_ne_zero) hX1
  have hsub_σ : Set.Icc σ σ ⊆ Set.Ioi (-(N : ℝ) - ε) := fun x hx ↦ by
    have hxσ : x = σ := le_antisymm hx.2 hx.1
    rw [hxσ]
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    change -(N : ℝ) - ε < σ
    linarith
  have hdiv_decay := (hΦ.isVerticalStripRapidDecay hsub_σ).div_polynomial hq_ne
  classical
  set TS : ℝ := ((S.sup fun z ↦ ‖z‖₊ : NNReal) : ℝ) + 1
  have hZ_decay_σ : IsVerticalStripRapidDecay Z σ σ := by
    rw [isVerticalStripRapidDecay_def]
    intro k
    obtain ⟨C, hC, T₀, hT₀, hb⟩ := isVerticalStripRapidDecay_def.mp hdiv_decay k
    refine ⟨C, hC, max T₀ TS, le_max_of_le_left hT₀, fun s hs htS ↦ ?_⟩
    have hs_notS : s ∉ S := by
      intro hsS
      have h1 : |s.im| ≤ ‖s‖ := Complex.abs_im_le_norm s
      have h2 : ‖s‖ ≤ ((S.sup fun z ↦ ‖z‖₊ : NNReal) : ℝ) :=
        NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun z ↦ ‖z‖₊) hsS)
      have h3 : TS ≤ |s.im| := (le_max_right T₀ TS).trans htS
      linarith
    have hs_re : -(N : ℝ) - ε < s.re := hsub_σ hs
    rw [hZ_eq s hs_re hs_notS]
    simpa [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] using
      hb s hs ((le_max_left T₀ TS).trans htS)
  have hZ_cont_σ : ContinuousOn Z {s : ℂ | s.re = σ} := by
    refine hZ_diff.continuousOn.mono fun s hs ↦ ?_
    have hsre : s.re = σ := hs
    refine ⟨?_, ?_⟩
    · change -(N : ℝ) - ε < s.re
      have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      linarith
    · intro h01
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h01
      rcases h01 with rfl | rfl <;> simp at hsre <;> linarith
  have hZ_vint : Complex.VerticalIntegrable Z σ :=
    hZ_decay_σ.verticalIntegrable_of_continuousOn hZ_cont_σ
  have hmellin_vint : Complex.VerticalIntegrable (mellin g) σ :=
    hZ_vint.congr (Eventually.of_forall fun y ↦ (hmellin_eq y).symm)
  have hcont_t : ContinuousAt g t := hg.continuousAt (isOpen_Ioi.mem_nhds ht)
  have hinv_mellin : mellinInv σ (mellin g) t = g t :=
    mellinInv_mellin_eq σ g ht hconv hmellin_vint hcont_t
  have hinv_eq : mellinInv σ Z t = g t := by
    rw [← hinv_mellin]
    simp only [mellinInv]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [hmellin_eq y]
  have hshift := mellinInv_shift_of_poly_factorization hN hε hp hΦ hZ_eq hZ_diff
    hmero₀ hord₀ hres₀ hmero₁ hord₁ hres₁ hσ ht
  rw [hinv_eq] at hshift
  exact ⟨by linear_combination hshift.1, hshift.2⟩

end MellinAsymptoticExpansion

/-! ### Part 3: Montel-Uniform Asymptotic Bounds on Bounded Families -/

section MontelUniformAsymptotics

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [T1Space E] [RegularSpace E] [ContinuousConstSMul 𝕜 E] [IsMontelSpace 𝕜 E]

/-- **Montel-uniform `O(t ^ N)` Mellin asymptotic remainder bound**:
if each `f` in a regular `T1Space` Montel space `E` gives a function `g f : ℝ → ℂ` continuous on
`(0, ∞)` satisfying the polynomial-factored Schwartz quotient Mellin continuation hypotheses of
`mellin_asymptotic_expansion_of_poly_factorization` (with residues `r₀ f` at `0` and `r₁ f` at
`1`), and the `L¹` norm functional `f ↦ ∫ x : ℝ, ‖Z f (-N + i x)‖` is continuous on `E`, then for
every von Neumann bounded subset `B ⊆ E`, there exists `C_B ≥ 0` such that
`‖g f t - (t : ℂ)⁻¹ * r₁ f - r₀ f‖ ≤ C_B * t ^ N` for all `f ∈ B` and all `t > 0`. -/
theorem uniform_mellin_asymptotic_bound_of_isMontelSpace
    {N : ℕ} (hN : 0 < N) {ε : ℝ} (hε : 0 < ε)
    {g : E → ℝ → ℂ} (hg : ∀ f : E, ContinuousOn (g f) (Set.Ioi (0 : ℝ)))
    {Φ Z : E → ℂ → ℂ} {p : E → Polynomial ℂ} (hp : ∀ f : E, p f ≠ 0) {S : E → Finset ℂ}
    (hΦ : ∀ f : E, IsVerticalStripSchwartz (Φ f) (Set.Ioi (-(N : ℝ) - ε)))
    (hZ_eq : ∀ f : E, ∀ s : ℂ, -(N : ℝ) - ε < s.re → s ∉ S f →
      Z f s = Φ f s / ((p f).eval s * s * (s - 1)))
    (hZ_diff : ∀ f : E, DifferentiableOn ℂ (Z f)
      ({s : ℂ | -(N : ℝ) - ε < s.re} \ ({0, 1} : Set ℂ)))
    {r₀ r₁ : E → ℂ}
    (hmero₀ : ∀ f : E, MeromorphicAt (Z f) 0)
    (hord₀ : ∀ f : E, ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (Z f) 0)
    (hres₀ : ∀ f : E, TauCeti.Contour.residue (Z f) 0 = r₀ f)
    (hmero₁ : ∀ f : E, MeromorphicAt (Z f) 1)
    (hord₁ : ∀ f : E, ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (Z f) 1)
    (hres₁ : ∀ f : E, TauCeti.Contour.residue (Z f) 1 = r₁ f)
    {σ : ℝ} (hσ : 1 < σ)
    (hconv : ∀ f : E, MellinConvergent (g f) (σ : ℂ))
    (hmellin_eq : ∀ f : E, ∀ y : ℝ,
      mellin (g f) ((σ : ℂ) + (y : ℂ) * Complex.I) = Z f ((σ : ℂ) + (y : ℂ) * Complex.I))
    (hcont : Continuous
      fun f : E ↦ ∫ x : ℝ, ‖Z f ((-(N : ℝ) : ℂ) + (x : ℂ) * Complex.I)‖)
    {B : Set E} (hB : Bornology.IsVonNBounded 𝕜 B) :
    ∃ C_B : ℝ, 0 ≤ C_B ∧ ∀ f ∈ B, ∀ t : ℝ, 0 < t →
      ‖g f t - (t : ℂ)⁻¹ * r₁ f - r₀ f‖ ≤ C_B * t ^ N := by
  refine IsMontelSpace.exists_uniform_mellin_remainder_bound (𝕜 := 𝕜) N
    (rem := fun f t ↦ g f t - (t : ℂ)⁻¹ * r₁ f - r₀ f) hcont (fun f t ht ↦ ?_) hB
  exact (mellin_asymptotic_expansion_of_poly_factorization (hg f) hN hε (hp f) (hΦ f)
    (hZ_eq f) (hZ_diff f) (hmero₀ f) (hord₀ f) (hres₀ f) (hmero₁ f) (hord₁ f) (hres₁ f)
    hσ (hconv f) (hmellin_eq f) ht).2

end MontelUniformAsymptotics

end PaperLib.IdelicZeta
