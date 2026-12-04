module

public import PaperLib.NumberTheory.PadicFourier.Vladimirov
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# $p$-adic Kozyrev Wavelets and Complex Vladimirov Eigenfunctions on $\mathbb{Q}_p$

This module develops Kozyrev's orthonormal $p$-adic Haar wavelet basis on $\mathbb{Q}_p$
(dimension $n = 1$) and extends the Vladimirov--Taibleson operator on the Lizorkin space
$\Phi(\mathbb{Q}_p^n)$ to complex fractional orders $\alpha \in \mathbb{C}$ over
`PaperLib.NumberTheory.PadicFourier.Vladimirov`:

1. **Complex Vladimirov symbol and Lizorkin operator**: complex-order Fourier multiplier
   `vladimirovComplexSymbol p n α ξ = (‖ξ‖ : ℂ) ^ α`, agreement with `vladimirovSymbol` and
   `vladimirovTestFun` for real orders, invariance of the Lizorkin space $\Phi(\mathbb{Q}_p^n)$
   under `vladimirovComplexTestFun p n α`, linearity `vladimirovComplexLizorkinLinearMap`, and
   semigroup composition `vladimirovComplexTestFun_comp`.
2. **Kozyrev wavelets, support, Lizorkin membership, and Fourier transform**: $p$-adic Haar
   wavelets `kozyrevWaveletFun p k m l x`, their bundled `BruhatTestFunction p 1` and
   $L^2(\mathbb{Q}_p, \mu_p^1)$ representatives `kozyrevWavelet` and `kozyrevWaveletLp`,
   localization inside $B_p^1(1)$ for $k \le 1$ and $\|m\|_p \le 1$, exact closed-form Fourier
   transform `padicFourier_kozyrevWavelet`, and zero mean / Lizorkin membership for $p \nmid l$.
3. **Orthonormality and Vladimirov spectral theory**: pairwise $L^2$-orthogonality across distinct
   scales, disjoint shifts, and distinct characters, the full orthonormal system
   `orthonormal_kozyrevWavelet`, radial specialization `orthonormal_kozyrevWavelet_radial`,
   Kozyrev's complex eigenfunction theorem `vladimirovComplexTestFun_kozyrevWavelet` with
   eigenvalue $p^{\alpha (1 - k)}$, analytic derivative at $\alpha = 0$, and a $2$-adic witness.

## Main declarations

* `PadicAnalysis.vladimirovComplexSymbol`, `PadicAnalysis.vladimirovComplexTestFun`,
  `PadicAnalysis.vladimirovComplexLizorkinLinearMap`, `PadicAnalysis.vladimirovComplexTestFun_comp`:
  complex-order Vladimirov multiplier, Lizorkin invariance, and additive semigroup law.
* `PadicAnalysis.kozyrevWaveletFun`, `PadicAnalysis.kozyrevWavelet`,
  `PadicAnalysis.kozyrevWaveletLp`, `PadicAnalysis.kozyrevWavelet_support_subset_padicBall`,
  `PadicAnalysis.integral_kozyrevWavelet`, `PadicAnalysis.kozyrevWavelet_mem_lizorkinSubmodule`,
  `PadicAnalysis.padicFourier_kozyrevWavelet`: Kozyrev wavelets in $\mathcal{D}(\mathbb{Q}_p)$,
  $\Phi(\mathbb{Q}_p)$, and $L^2(\mathbb{Q}_p, \mu_p^1)$, and their Fourier transforms.
* `PadicAnalysis.inner_kozyrevWavelet_eq_zero_of_ne_scale`,
  `PadicAnalysis.inner_kozyrevWavelet_eq_zero_of_disjoint_shift`,
  `PadicAnalysis.inner_kozyrevWavelet_same_scale_shift`,
  `PadicAnalysis.orthonormal_kozyrevWavelet`,
  `PadicAnalysis.orthonormal_kozyrevWavelet_radial`: $L^2$-orthonormality of Kozyrev wavelets.
* `PadicAnalysis.vladimirovComplexTestFun_kozyrevWavelet`,
  `PadicAnalysis.hasDerivAt_vladimirovComplexTestFun_kozyrevWavelet`,
  `PadicAnalysis.kozyrevWavelet_two_eigenvalue`: complex Vladimirov eigenfunctions, analytic
  derivative in $\alpha$ at $0$, and concrete $2$-adic witness.
-/

public section

open Filter MeasureTheory Measure Set TauCeti Topology
open scoped ENNReal InnerProductSpace NNReal Pointwise

namespace PadicAnalysis

/-! ### Complex Vladimirov Symbol and Lizorkin Operator -/

section ComplexVladimirov

variable (p : ℕ) [Fact p.Prime] (n : ℕ)

/-- Complex-order Fourier multiplier symbol $\|\xi\|^\alpha$ ($\alpha \in \mathbb{C}$) of the
Vladimirov--Taibleson operator $D^{\alpha, n}$ on $\mathbb{Q}_p^n$. -/
@[expose] noncomputable def vladimirovComplexSymbol (α : ℂ) (ξ : Fin n → ℚ_[p]) : ℂ :=
  (‖ξ‖ : ℂ) ^ α

/-- Definitional formula for `PadicAnalysis.vladimirovComplexSymbol`. -/
theorem vladimirovComplexSymbol_def (α : ℂ) (ξ : Fin n → ℚ_[p]) :
    vladimirovComplexSymbol p n α ξ = (‖ξ‖ : ℂ) ^ α := rfl

/-- Value of `vladimirovComplexSymbol p n α` at $\xi = 0$ for $\alpha \ne 0$. -/
@[simp, grind =]
theorem vladimirovComplexSymbol_zero {α : ℂ} (hα : α ≠ 0) :
    vladimirovComplexSymbol p n α (0 : Fin n → ℚ_[p]) = 0 := by
  rw [vladimirovComplexSymbol_def, norm_zero, Complex.ofReal_zero, Complex.zero_cpow hα]

/-- Compatibility of `vladimirovComplexSymbol` with real exponents `vladimirovSymbol`. -/
theorem vladimirovComplexSymbol_ofReal (α : ℝ) (ξ : Fin n → ℚ_[p]) :
    vladimirovComplexSymbol p n (α : ℂ) ξ = (vladimirovSymbol p n α ξ : ℂ) := by
  rw [vladimirovComplexSymbol_def, vladimirovSymbol_def,
    Complex.ofReal_cpow (norm_nonneg ξ)]

private lemma norm_add_eq_of_notMem_padicBall_kw {γ : ℤ} {ξ η : Fin n → ℚ_[p]}
    (hξ : ξ ∉ padicBall p n γ) (hη : η ∈ padicBall p n γ) :
    ‖ξ + η‖ = ‖ξ‖ := by
  rw [mem_padicBall_iff, not_le] at hξ
  rw [mem_padicBall_iff] at hη
  exact (norm_add_eq_max_of_ne_norm p n (ne_of_gt (hη.trans_lt hξ))).trans
    (max_eq_left (hη.trans hξ.le))

/-- On the complement of `padicBall p n γ`, `vladimirovComplexSymbol p n α` is invariant under
translations by `padicBall p n γ`. -/
theorem vladimirovComplexSymbol_add_of_notMem_padicBall (α : ℂ) {γ : ℤ}
    {ξ η : Fin n → ℚ_[p]} (hξ : ξ ∉ padicBall p n γ) (hη : η ∈ padicBall p n γ) :
    vladimirovComplexSymbol p n α (ξ + η) = vladimirovComplexSymbol p n α ξ := by
  rw [vladimirovComplexSymbol_def, vladimirovComplexSymbol_def,
    norm_add_eq_of_notMem_padicBall_kw p n hξ hη]

end ComplexVladimirov

section ComplexVladimirovTest

variable (p : ℕ) [Fact p.Prime] [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] (n : ℕ)

/-- Complex-order Vladimirov--Taibleson operator
$(D^{\alpha, n} u)(x) = \mathcal{F}_p^{-1}(\|\cdot\|^\alpha\,\mathcal{F}_p u)(x)$
($\alpha \in \mathbb{C}$) on Schwartz--Bruhat test functions $u \in \mathcal{D}(\mathbb{Q}_p^n)$. -/
@[expose] noncomputable def vladimirovComplexTestFun (α : ℂ) (u : BruhatTestFunction p n)
    (x : Fin n → ℚ_[p]) : ℂ :=
  padicInvFourier p n (fun ξ ↦ vladimirovComplexSymbol p n α ξ * padicFourier p n u ξ) x

/-- Definitional formula for `PadicAnalysis.vladimirovComplexTestFun`. -/
theorem vladimirovComplexTestFun_def (α : ℂ) (u : BruhatTestFunction p n)
    (x : Fin n → ℚ_[p]) :
    vladimirovComplexTestFun p n α u x =
      padicInvFourier p n
        (fun ξ ↦ vladimirovComplexSymbol p n α ξ * padicFourier p n u ξ) x := rfl

/-- For real $\alpha \in \mathbb{R}$, `vladimirovComplexTestFun p n (α : ℂ)` coincides with
`vladimirovTestFun p n α`. -/
theorem vladimirovComplexTestFun_ofReal (α : ℝ) (u : BruhatTestFunction p n)
    (x : Fin n → ℚ_[p]) :
    vladimirovComplexTestFun p n (α : ℂ) u x = vladimirovTestFun p n α u x := by
  simp_rw [vladimirovComplexTestFun_def, vladimirovTestFun_def,
    vladimirovComplexSymbol_ofReal]

omit [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] in
private lemma exists_ball_zero_of_mem_puncturedLocalSchwartz_kw
    {ψ : (Fin n → ℚ_[p]) → ℂ} (hψ : ψ ∈ puncturedLocalSchwartz (Fin n → ℚ_[p])) :
    ∃ γ : ℤ, ∀ ξ ∈ padicBall p n γ, ψ ξ = 0 := by
  have hev : {ξ : Fin n → ℚ_[p] | ψ ξ = ψ 0} ∈ 𝓝 (0 : Fin n → ℚ_[p]) :=
    hψ.1.1.eventually_eq 0
  obtain ⟨m, hm⟩ := exists_localLatticeBox_subset_of_mem_nhds_zero hev
  refine ⟨-m, fun ξ hξ ↦ ?_⟩
  rw [padicBall_eq_localLatticeBox, neg_neg] at hξ
  rw [hm hξ, (mem_puncturedLocalSchwartz_iff_apply_zero hψ.1).mp hψ]

private lemma mul_vladimirovComplexSymbol_mem_puncturedLocalSchwartz (α : ℂ)
    (φ : LizorkinTestFunction p n) :
    (fun ξ ↦ vladimirovComplexSymbol p n α ξ * padicFourier p n φ.1 ξ) ∈
      puncturedLocalSchwartz (Fin n → ℚ_[p]) := by
  have hψ : padicFourier p n φ.1 ∈ puncturedLocalSchwartz (Fin n → ℚ_[p]) := by
    rw [mem_puncturedLocalSchwartz_iff_apply_zero
      (padicFourier_mem_localSchwartz p n φ.1.mem_localSchwartz), padicFourier_zero]
    exact (mem_lizorkinSubmodule_iff p n).mp φ.2
  obtain ⟨γ, hγ⟩ := exists_ball_zero_of_mem_puncturedLocalSchwartz_kw p n hψ
  have hloc : (fun ξ ↦ vladimirovComplexSymbol p n α ξ * padicFourier p n φ.1 ξ) ∈
      localSchwartz (Fin n → ℚ_[p]) := by
    rw [mem_localSchwartz_iff]
    refine ⟨?_, ?_⟩
    · rw [IsLocallyConstant.iff_eventually_eq]
      intro ξ
      by_cases hξ : ξ ∈ padicBall p n γ
      · filter_upwards [(isOpen_padicBall p n γ).mem_nhds hξ] with ξ' hξ'
        simp [hγ ξ' hξ', hγ ξ hξ]
      · have hopen_compl : IsOpen (padicBall p n γ)ᶜ := by
          simpa only [Set.compl_def, mem_padicBall_iff, not_le] using
            isOpen_lt continuous_const continuous_norm
        have hnhds1 : (padicBall p n γ)ᶜ ∈ 𝓝 ξ := hopen_compl.mem_nhds hξ
        have hnhds2 : ξ +ᵥ padicBall p n γ ∈ 𝓝 ξ :=
          ((isOpen_padicBall p n γ).vadd ξ).mem_nhds
            (mem_vadd_set.mpr ⟨0, zero_mem_padicBall p n γ, add_zero ξ⟩)
        filter_upwards [hnhds1, hnhds2, hψ.1.1.eventually_eq ξ] with ξ' _ hξ'2 hψ_eq
        rcases mem_vadd_set.mp hξ'2 with ⟨η, hη, rfl⟩
        rw [vadd_eq_add] at hψ_eq ⊢
        rw [vladimirovComplexSymbol_add_of_notMem_padicBall p n α hξ hη, hψ_eq]
    · refine HasCompactSupport.of_support_subset_isCompact hψ.1.2.isCompact fun ξ hξ ↦ ?_
      rw [Function.mem_support] at hξ
      exact subset_tsupport (padicFourier p n φ.1) fun h0 ↦ hξ (by simp [h0])
  exact (mem_puncturedLocalSchwartz_iff_apply_zero hloc).mpr
    (by simp [hγ 0 (zero_mem_padicBall p n γ)])

/-- On the Lizorkin space $\Phi(\mathbb{Q}_p^n)$, `vladimirovComplexTestFun p n α` maps into
$C_c^\infty(\mathbb{Q}_p^n)$. -/
theorem vladimirovComplexTestFun_mem_localSchwartz_of_lizorkin (α : ℂ)
    (φ : LizorkinTestFunction p n) :
    vladimirovComplexTestFun p n α φ.1 ∈ localSchwartz (Fin n → ℚ_[p]) :=
  padicInvFourier_mem_localSchwartz p n
    (mul_vladimirovComplexSymbol_mem_puncturedLocalSchwartz p n α φ).1

/-- `vladimirovComplexTestFun p n α` preserves `lizorkinSubmodule p n`. -/
theorem vladimirovComplexTestFun_mem_lizorkinSubmodule (α : ℂ)
    (φ : LizorkinTestFunction p n) :
    BruhatTestFunction.ofLocalSchwartz (vladimirovComplexTestFun p n α φ.1)
      (vladimirovComplexTestFun_mem_localSchwartz_of_lizorkin p n α φ) ∈
      lizorkinSubmodule p n := by
  have hg := mul_vladimirovComplexSymbol_mem_puncturedLocalSchwartz p n α φ
  rw [mem_lizorkinSubmodule_iff]
  change ∫ x, vladimirovComplexTestFun p n α φ.1 x ∂(padicAddHaar p n) = 0
  simp_rw [vladimirovComplexTestFun_def, padicInvFourier_def]
  rw [integral_neg_eq_self, ← padicFourier_zero p n (padicFourier p n _),
    padicFourier_padicFourier p n hg.1, neg_zero]
  exact (mem_puncturedLocalSchwartz_iff_apply_zero hg.1).mp hg

/-- Complex-order Vladimirov--Taibleson operator $D^{\alpha, n}$ ($\alpha \in \mathbb{C}$)
as a $\mathbb{C}$-linear endomorphism of the Lizorkin space $\Phi(\mathbb{Q}_p^n)$. -/
@[expose] noncomputable def vladimirovComplexLizorkinLinearMap (α : ℂ) :
    LizorkinTestFunction p n →ₗ[ℂ] LizorkinTestFunction p n where
  toFun φ :=
    ⟨BruhatTestFunction.ofLocalSchwartz (vladimirovComplexTestFun p n α φ.1)
      (vladimirovComplexTestFun_mem_localSchwartz_of_lizorkin p n α φ),
      vladimirovComplexTestFun_mem_lizorkinSubmodule p n α φ⟩
  map_add' φ₁ φ₂ := LizorkinTestFunction.ext p n fun x ↦ by
    have hm₁ := (mul_vladimirovComplexSymbol_mem_puncturedLocalSchwartz p n α φ₁).1
    have hm₂ := (mul_vladimirovComplexSymbol_mem_puncturedLocalSchwartz p n α φ₂).1
    change vladimirovComplexTestFun p n α (φ₁.1 + φ₂.1) x =
      vladimirovComplexTestFun p n α φ₁.1 x + vladimirovComplexTestFun p n α φ₂.1 x
    rw [vladimirovComplexTestFun_def, vladimirovComplexTestFun_def,
      vladimirovComplexTestFun_def]
    have hfun : (fun ξ ↦ vladimirovComplexSymbol p n α ξ *
          padicFourier p n (φ₁.1 + φ₂.1) ξ) =
        (fun ξ ↦ vladimirovComplexSymbol p n α ξ * padicFourier p n φ₁.1 ξ) +
          (fun ξ ↦ vladimirovComplexSymbol p n α ξ * padicFourier p n φ₂.1 ξ) := by
      ext ξ
      rw [padicFourier_add p n φ₁.1.mem_localSchwartz φ₂.1.mem_localSchwartz,
        Pi.add_apply, Pi.add_apply, mul_add]
    change padicInvFourier p n
        (fun ξ ↦ vladimirovComplexSymbol p n α ξ * padicFourier p n (φ₁.1 + φ₂.1) ξ) x =
      padicInvFourier p n
          (fun ξ ↦ vladimirovComplexSymbol p n α ξ * padicFourier p n φ₁.1 ξ) x +
        padicInvFourier p n
          (fun ξ ↦ vladimirovComplexSymbol p n α ξ * padicFourier p n φ₂.1 ξ) x
    rw [hfun, padicInvFourier_add p n hm₁ hm₂, Pi.add_apply]
  map_smul' c φ := LizorkinTestFunction.ext p n fun x ↦ by
    change vladimirovComplexTestFun p n α (c • φ.1) x =
      c • vladimirovComplexTestFun p n α φ.1 x
    rw [vladimirovComplexTestFun_def, vladimirovComplexTestFun_def]
    have hfun : (fun ξ ↦ vladimirovComplexSymbol p n α ξ *
          padicFourier p n (c • φ.1) ξ) =
        c • (fun ξ ↦ vladimirovComplexSymbol p n α ξ * padicFourier p n φ.1 ξ) := by
      ext ξ
      rw [padicFourier_smul p n c φ.1, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
        smul_eq_mul]
      ring
    change padicInvFourier p n
        (fun ξ ↦ vladimirovComplexSymbol p n α ξ * padicFourier p n (c • φ.1) ξ) x =
      c • padicInvFourier p n
        (fun ξ ↦ vladimirovComplexSymbol p n α ξ * padicFourier p n φ.1 ξ) x
    rw [hfun, padicInvFourier_smul p n c _, Pi.smul_apply]

/-- Pointwise evaluation of `vladimirovComplexLizorkinLinearMap`. -/
@[simp, grind =]
theorem vladimirovComplexLizorkinLinearMap_apply (α : ℂ)
    (φ : LizorkinTestFunction p n) (x : Fin n → ℚ_[p]) :
    (vladimirovComplexLizorkinLinearMap p n α φ).1 x =
      vladimirovComplexTestFun p n α φ.1 x := rfl

/-- Fourier multiplier identity on the Lizorkin space:
$\mathcal{F}_p(D^{\alpha, n} \varphi)(\xi) = \|\xi\|^\alpha\,(\mathcal{F}_p \varphi)(\xi)$
for $\alpha \in \mathbb{C}$ and $\varphi \in \Phi(\mathbb{Q}_p^n)$. -/
theorem padicFourier_vladimirovComplexTestFun_of_lizorkin (α : ℂ)
    (φ : LizorkinTestFunction p n) (ξ : Fin n → ℚ_[p]) :
    padicFourier p n (vladimirovComplexTestFun p n α φ.1) ξ =
      vladimirovComplexSymbol p n α ξ * padicFourier p n φ.1 ξ := by
  have hm := (mul_vladimirovComplexSymbol_mem_puncturedLocalSchwartz p n α φ).1
  exact congr_fun (padicFourier_padicInvFourier p n hm) ξ

/-- Semigroup composition law $D^{\alpha_1, n}(D^{\alpha_2, n} \varphi) =
D^{\alpha_1 + \alpha_2, n} \varphi$ for complex orders $\alpha_1, \alpha_2 \in \mathbb{C}$
on $\Phi(\mathbb{Q}_p^n)$. -/
theorem vladimirovComplexTestFun_comp (α₁ α₂ : ℂ) (φ : LizorkinTestFunction p n)
    (x : Fin n → ℚ_[p]) :
    vladimirovComplexTestFun p n α₁
        (vladimirovComplexLizorkinLinearMap p n α₂ φ).1 x =
      vladimirovComplexTestFun p n (α₁ + α₂) φ.1 x := by
  rw [vladimirovComplexTestFun_def, vladimirovComplexTestFun_def]
  have hfun : (fun ξ ↦ vladimirovComplexSymbol p n α₁ ξ *
        padicFourier p n (vladimirovComplexLizorkinLinearMap p n α₂ φ).1 ξ) =
      fun ξ ↦ vladimirovComplexSymbol p n (α₁ + α₂) ξ * padicFourier p n φ.1 ξ := by
    ext ξ
    have hF : padicFourier p n (vladimirovComplexLizorkinLinearMap p n α₂ φ).1 ξ =
        vladimirovComplexSymbol p n α₂ ξ * padicFourier p n φ.1 ξ :=
      padicFourier_vladimirovComplexTestFun_of_lizorkin p n α₂ φ ξ
    rw [hF]
    by_cases hξ : ξ = 0
    · subst hξ
      have h0 : padicFourier p n φ.1 0 = 0 := by
        rw [padicFourier_zero]
        exact (mem_lizorkinSubmodule_iff p n).mp φ.2
      simp [h0]
    · have hnorm_ne : (‖ξ‖ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hξ)
      rw [← mul_assoc, vladimirovComplexSymbol_def, vladimirovComplexSymbol_def,
        vladimirovComplexSymbol_def, ← Complex.cpow_add _ _ hnorm_ne]
  rw [hfun]

/-- Semigroup composition law for `vladimirovComplexLizorkinLinearMap`. -/
theorem vladimirovComplexLizorkinLinearMap_comp (α₁ α₂ : ℂ)
    (φ : LizorkinTestFunction p n) :
    vladimirovComplexLizorkinLinearMap p n α₁
        (vladimirovComplexLizorkinLinearMap p n α₂ φ) =
      vladimirovComplexLizorkinLinearMap p n (α₁ + α₂) φ :=
  LizorkinTestFunction.ext p n fun x ↦
    vladimirovComplexTestFun_comp p n α₁ α₂ φ x

end ComplexVladimirovTest

/-! ### Kozyrev Wavelets, Support, Lizorkin Membership, and Fourier Transform -/

section KozyrevWaveletDef

variable (p : ℕ) [Fact p.Prime]

private lemma prime_pos_real : (0 : ℝ) < p :=
  Nat.cast_pos.mpr (Fact.out : p.Prime).pos

private lemma prime_gt_one_real : (1 : ℝ) < p :=
  Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt

private lemma prime_ne_zero_padic : (p : ℚ_[p]) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero

private lemma norm_natCast_eq_one_of_not_dvd {a : ℕ} (ha : ¬ (p ∣ a)) :
    ‖(a : ℚ_[p])‖ = 1 := by
  have ha_int : ¬ ((p : ℤ) ∣ (a : ℤ)) := fun h ↦ ha (Int.natCast_dvd_natCast.mp h)
  have hle : ‖(a : ℚ_[p])‖ ≤ 1 := by
    simpa using Padic.norm_int_le_one (p := p) (a : ℤ)
  have hge : 1 ≤ ‖(a : ℚ_[p])‖ := by
    by_contra! hlt
    exact ha_int (Padic.norm_intCast_lt_one_iff.mp (by simpa using hlt))
  exact le_antisymm hle hge

private lemma norm_sub_natCast_eq_one_of_ne {l₁ l₂ : ℕ}
    (hl₁ : l₁ < p) (hl₂ : l₂ < p) (hne : l₁ ≠ l₂) :
    ‖(l₂ : ℚ_[p]) - (l₁ : ℚ_[p])‖ = 1 := by
  have hdvd : ¬ ((p : ℤ) ∣ (l₂ : ℤ) - (l₁ : ℤ)) := by
    intro h
    have hnat : p ∣ Int.natAbs ((l₂ : ℤ) - (l₁ : ℤ)) := Int.natCast_dvd.mp h
    have hpos : 0 < Int.natAbs ((l₂ : ℤ) - (l₁ : ℤ)) := Int.natAbs_pos.mpr (by omega)
    have hle : p ≤ Int.natAbs ((l₂ : ℤ) - (l₁ : ℤ)) := Nat.le_of_dvd hpos hnat
    omega
  have hcast : (((l₂ : ℤ) - (l₁ : ℤ) : ℤ) : ℚ_[p]) = (l₂ : ℚ_[p]) - (l₁ : ℚ_[p]) := by
    push_cast; rfl
  rw [← hcast]
  refine le_antisymm (Padic.norm_int_le_one _) ?_
  by_contra! hlt
  exact hdvd (Padic.norm_intCast_lt_one_iff.mp hlt)

private lemma isLocallyConstant_padicCanonicalAddChar :
    IsLocallyConstant (padicCanonicalAddChar p) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  filter_upwards [Metric.closedBall_mem_nhds x zero_lt_one] with y hy
  rw [Metric.mem_closedBall, dist_eq_norm] at hy
  rw [← sub_add_cancel y x, AddChar.map_add_eq_mul,
    padicCanonicalAddChar_apply_of_norm_le_one p hy, one_mul]

/-- Pointwise Kozyrev $p$-adic wavelet function
$\psi_{k, m, l}(x) = p^{-k/2}\,\chi_p(p^{k - 1} l x)\,\mathbf{1}_{\mathbb{Z}_p}(p^k x - m)$
on $\mathbb{Q}_p$. -/
@[expose] noncomputable def kozyrevWaveletFun (k : ℤ) (m : ℚ_[p]) (l : ℕ)
    (x : ℚ_[p]) : ℂ :=
  ((p : ℂ) ^ (-(k : ℂ) / 2)) *
    TauCeti.padicCanonicalAddChar p ((p : ℚ_[p]) ^ (k - 1) * (l : ℚ_[p]) * x) *
    (padicBall p 1 0).indicator (fun _ ↦ (1 : ℂ))
      (fun _ : Fin 1 ↦ (p : ℚ_[p]) ^ k * x - m)

/-- Definitional formula for `PadicAnalysis.kozyrevWaveletFun`. -/
theorem kozyrevWaveletFun_def (k : ℤ) (m : ℚ_[p]) (l : ℕ) (x : ℚ_[p]) :
    kozyrevWaveletFun p k m l x =
      ((p : ℂ) ^ (-(k : ℂ) / 2)) *
        TauCeti.padicCanonicalAddChar p ((p : ℚ_[p]) ^ (k - 1) * (l : ℚ_[p]) * x) *
        (padicBall p 1 0).indicator (fun _ ↦ (1 : ℂ))
          (fun _ : Fin 1 ↦ (p : ℚ_[p]) ^ k * x - m) := rfl

/-- Every Kozyrev wavelet $x \mapsto \psi_{k, m, l}(x_0)$ belongs to
$C_c^\infty(\mathbb{Q}_p^1)$. -/
theorem kozyrevWaveletFun_mem_localSchwartz (k : ℤ) (m : ℚ_[p]) (l : ℕ) :
    (fun x : Fin 1 → ℚ_[p] ↦ kozyrevWaveletFun p k m l (x 0)) ∈
      localSchwartz (Fin 1 → ℚ_[p]) := by
  have hp_zpow_ne : (p : ℚ_[p]) ^ k ≠ 0 :=
    zpow_ne_zero k (prime_ne_zero_padic p)
  let e : (Fin 1 → ℚ_[p]) ≃ₜ (Fin 1 → ℚ_[p]) :=
    (Homeomorph.smulOfNeZero ((p : ℚ_[p]) ^ k) hp_zpow_ne).trans
      (Homeomorph.subRight (fun _ : Fin 1 ↦ m))
  have he_eq (x : Fin 1 → ℚ_[p]) :
      e x = fun _ : Fin 1 ↦ (p : ℚ_[p]) ^ k * x 0 - m := by
    ext i
    rw [Fin.fin_one_eq_zero i]
    rfl
  have h_ball : ((padicBall p 1 0).indicator (fun _ ↦ (1 : ℂ))) ∈
      localSchwartz (Fin 1 → ℚ_[p]) :=
    localSchwartz_indicator_isCompact_isOpen (isCompact_padicBall p 1 0)
      (isOpen_padicBall p 1 0) 1
  have h_ind : (fun x : Fin 1 → ℚ_[p] ↦
        (padicBall p 1 0).indicator (fun _ ↦ (1 : ℂ))
          (fun _ : Fin 1 ↦ (p : ℚ_[p]) ^ k * x 0 - m)) ∈
      localSchwartz (Fin 1 → ℚ_[p]) := by
    have hcomp := localSchwartz_comp_homeomorph h_ball e
    have hfn : (fun x : Fin 1 → ℚ_[p] ↦
          (padicBall p 1 0).indicator (fun _ ↦ (1 : ℂ))
            (fun _ : Fin 1 ↦ (p : ℚ_[p]) ^ k * x 0 - m)) =
        (fun x : Fin 1 → ℚ_[p] ↦
          (padicBall p 1 0).indicator (fun _ ↦ (1 : ℂ)) (e x)) := by
      ext x
      rw [he_eq]
    rw [hfn]
    exact hcomp
  have hchar_loc : IsLocallyConstant (fun x : Fin 1 → ℚ_[p] ↦
      padicCanonicalAddChar p ((p : ℚ_[p]) ^ (k - 1) * (l : ℚ_[p]) * x 0)) :=
    (isLocallyConstant_padicCanonicalAddChar p).comp_continuous (by fun_prop)
  have hprod : (fun x : Fin 1 → ℚ_[p] ↦
      padicCanonicalAddChar p ((p : ℚ_[p]) ^ (k - 1) * (l : ℚ_[p]) * x 0) *
        (padicBall p 1 0).indicator (fun _ ↦ (1 : ℂ))
          (fun _ : Fin 1 ↦ (p : ℚ_[p]) ^ k * x 0 - m)) ∈
      localSchwartz (Fin 1 → ℚ_[p]) := by
    rw [mem_localSchwartz_iff]
    exact ⟨hchar_loc.mul h_ind.1, h_ind.2.mul_left⟩
  have hsmul := (localSchwartz (Fin 1 → ℚ_[p])).smul_mem
    ((p : ℂ) ^ (-(k : ℂ) / 2)) hprod
  convert hsmul using 1
  ext x
  simp [kozyrevWaveletFun_def, mul_assoc]

/-- Kozyrev $p$-adic wavelet $\psi_{k, m, l}$ bundled as a Schwartz--Bruhat test function
in $\mathcal{D}(\mathbb{Q}_p^1)$. -/
@[expose] noncomputable def kozyrevWavelet (k : ℤ) (m : ℚ_[p]) (l : ℕ) :
    BruhatTestFunction p 1 :=
  BruhatTestFunction.ofLocalSchwartz (fun x ↦ kozyrevWaveletFun p k m l (x 0))
    (kozyrevWaveletFun_mem_localSchwartz p k m l)

/-- Definitional formula for `PadicAnalysis.kozyrevWavelet`. -/
theorem kozyrevWavelet_def (k : ℤ) (m : ℚ_[p]) (l : ℕ) :
    kozyrevWavelet p k m l =
      BruhatTestFunction.ofLocalSchwartz (fun x ↦ kozyrevWaveletFun p k m l (x 0))
        (kozyrevWaveletFun_mem_localSchwartz p k m l) := rfl

/-- Pointwise evaluation of `PadicAnalysis.kozyrevWavelet`. -/
@[simp, grind =]
theorem kozyrevWavelet_apply (k : ℤ) (m : ℚ_[p]) (l : ℕ) (x : Fin 1 → ℚ_[p]) :
    kozyrevWavelet p k m l x = kozyrevWaveletFun p k m l (x 0) := rfl

/-- Kozyrev $p$-adic wavelet $\psi_{k, m, l}$ viewed in $L^2(\mathbb{Q}_p^1, \mu_p^1)$. -/
@[expose] noncomputable def kozyrevWaveletLp [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
    (k : ℤ) (m : ℚ_[p]) (l : ℕ) : MeasureTheory.Lp ℂ 2 (padicAddHaar p 1) :=
  (kozyrevWavelet p k m l).memLp.toLp (kozyrevWavelet p k m l)

/-- Definitional formula for `PadicAnalysis.kozyrevWaveletLp`. -/
theorem kozyrevWaveletLp_def [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
    (k : ℤ) (m : ℚ_[p]) (l : ℕ) :
    kozyrevWaveletLp p k m l =
      (kozyrevWavelet p k m l).memLp.toLp (kozyrevWavelet p k m l) := rfl

/-- Almost-everywhere equality between `kozyrevWaveletLp` and `kozyrevWavelet`. -/
theorem coeFn_kozyrevWaveletLp [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
    (k : ℤ) (m : ℚ_[p]) (l : ℕ) :
    (kozyrevWaveletLp p k m l : (Fin 1 → ℚ_[p]) → ℂ) =ᵐ[padicAddHaar p 1]
      kozyrevWavelet p k m l :=
  (kozyrevWavelet p k m l).memLp.coeFn_toLp

/-- Support localization: for $k \le 1$ and $\|m\|_p \le 1$, `kozyrevWavelet p k m l`
vanishes outside the closed ultrametric ball $B_p^1(1)$. -/
theorem kozyrevWavelet_support_subset_padicBall {k : ℤ} (hk : k ≤ 1)
    {m : ℚ_[p]} (hm : ‖m‖ ≤ 1) (l : ℕ) {x : Fin 1 → ℚ_[p]}
    (hx : x ∉ padicBall p 1 1) :
    kozyrevWavelet p k m l x = 0 := by
  rw [kozyrevWavelet_apply, kozyrevWaveletFun_def]
  have hx_gt : (p : ℝ) ^ (1 : ℤ) < ‖x 0‖ := by
    rw [mem_padicBall_iff, not_le] at hx
    have hnorm : ‖x‖ = ‖x 0‖ := by
      rw [show x = fun _ : Fin 1 ↦ x 0 by ext i; rw [Fin.fin_one_eq_zero i],
        pi_norm_const]
    rwa [hnorm] at hx
  have hpk_norm : ‖(p : ℚ_[p]) ^ k‖ = (p : ℝ) ^ (-k) := by
    simp
  have hscaled_gt : 1 < ‖(p : ℚ_[p]) ^ k * x 0‖ := by
    have hge1 : (1 : ℝ) ≤ (p : ℝ) ^ (1 - k) :=
      one_le_zpow₀ (prime_gt_one_real p).le (by omega)
    have hlt : (p : ℝ) ^ (1 - k) < (p : ℝ) ^ (-k) * ‖x 0‖ := by
      have hexp : (p : ℝ) ^ (1 - k) = (p : ℝ) ^ (-k) * (p : ℝ) ^ (1 : ℤ) := by
        rw [← zpow_add₀ (prime_pos_real p).ne']
        congr 1
        ring
      rw [hexp]
      exact mul_lt_mul_of_pos_left hx_gt (zpow_pos (prime_pos_real p) (-k))
    rw [norm_mul, hpk_norm]
    exact hge1.trans_lt hlt
  have hne : ‖(p : ℚ_[p]) ^ k * x 0‖ ≠ ‖m‖ := ne_of_gt (hm.trans_lt hscaled_gt)
  have hdiff : 1 < ‖(p : ℚ_[p]) ^ k * x 0 - m‖ := by
    have hiso : ‖(p : ℚ_[p]) ^ k * x 0 - m‖ =
        max ‖(p : ℚ_[p]) ^ k * x 0‖ ‖m‖ := by
      rw [sub_eq_add_neg, ← norm_neg m]
      exact IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by simpa using hne)
    rw [hiso]
    exact hscaled_gt.trans_le (le_max_left _ _)
  have hnot : (fun _ : Fin 1 ↦ (p : ℚ_[p]) ^ k * x 0 - m) ∉ padicBall p 1 0 := by
    rw [mem_padicBall_iff, zpow_zero, pi_norm_const, not_le]
    exact hdiff
  rw [Set.indicator_of_notMem hnot, mul_zero]

section KozyrevHaarFourier

variable [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]

private lemma integral_kozyrevWavelet_subst (f : (Fin 1 → ℚ_[p]) → ℂ) (k : ℤ)
    (m : ℚ_[p]) :
    ∫ x, f x ∂(padicAddHaar p 1) =
      ((p : ℝ) ^ k) •
        ∫ y, f (fun _ : Fin 1 ↦ (p : ℚ_[p]) ^ (-k) * (y 0 + m))
          ∂(padicAddHaar p 1) := by
  have hfn : (fun y : Fin 1 → ℚ_[p] ↦
        f (fun _ : Fin 1 ↦ (p : ℚ_[p]) ^ (-k) * (y 0 + m))) =
      fun y ↦ f ((p : ℚ_[p]) ^ (-k) • (y + fun _ : Fin 1 ↦ m)) := by
    ext y
    congr 1
    ext i
    rw [Fin.fin_one_eq_zero i]
    rfl
  rw [hfn, integral_add_right_eq_self
    (fun v : Fin 1 → ℚ_[p] ↦ f ((p : ℚ_[p]) ^ (-k) • v)) (fun _ : Fin 1 ↦ m),
    integral_padicAddHaar_smul p 1 f ((p : ℚ_[p]) ^ (-k))]
  have hnorm : ‖(p : ℚ_[p]) ^ (-k)‖ = (p : ℝ) ^ k := by
    simp
  rw [hnorm, pow_one, smul_smul,
    mul_inv_cancel₀ (zpow_ne_zero k (prime_pos_real p).ne'), one_smul]

omit [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] in
private lemma ofReal_zpow_mul_cpow_neg_half (k : ℤ) :
    (((p : ℝ) ^ k : ℝ) : ℂ) * ((p : ℂ) ^ (-(k : ℂ) / 2)) =
      (p : ℂ) ^ ((k : ℂ) / 2) := by
  have h1 : (((p : ℝ) ^ k : ℝ) : ℂ) = (p : ℂ) ^ (k : ℂ) := by
    rw [Complex.ofReal_zpow, Complex.ofReal_natCast, Complex.cpow_intCast]
  rw [h1, ← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)]
  congr 1
  ring

/-- Exact closed-form Fourier transform of the Kozyrev wavelet `kozyrevWavelet p k m l`:
$$\mathcal{F}_p(\psi_{k, m, l})(\xi) = p^{k/2}\,
\chi_p\bigl(p^{-k} m \xi + p^{-1} l m\bigr)\,
\mathbf{1}_{\mathbb{Z}_p}\bigl(p^{-k} \xi + p^{-1} l\bigr).$$ -/
theorem padicFourier_kozyrevWavelet (k : ℤ) (m : ℚ_[p]) (l : ℕ)
    (ξ : Fin 1 → ℚ_[p]) :
    padicFourier p 1 (kozyrevWavelet p k m l) ξ =
      ((p : ℂ) ^ ((k : ℂ) / 2)) *
        TauCeti.padicCanonicalAddChar p
          ((p : ℚ_[p]) ^ (-k) * m * (ξ 0) + (p : ℚ_[p]) ^ (-1 : ℤ) * (l : ℚ_[p]) * m) *
        (padicBall p 1 0).indicator (fun _ ↦ (1 : ℂ))
          (fun _ : Fin 1 ↦ (p : ℚ_[p]) ^ (-k) * (ξ 0) + (p : ℚ_[p]) ^ (-1 : ℤ) * (l : ℚ_[p])) := by
  rw [padicFourier_def, integral_kozyrevWavelet_subst p _ k m, Complex.real_smul]
  have hp0 : (p : ℚ_[p]) ≠ 0 := prime_ne_zero_padic p
  have hcancel : (p : ℚ_[p]) ^ k * (p : ℚ_[p]) ^ (-k) = 1 := by
    rw [← zpow_add₀ hp0, add_neg_cancel, zpow_zero]
  have hexp : (p : ℚ_[p]) ^ (k - 1) * (p : ℚ_[p]) ^ (-k) = (p : ℚ_[p]) ^ (-1 : ℤ) := by
    rw [← zpow_add₀ hp0]
    congr 1
    ring
  have hrew : (fun y : Fin 1 → ℚ_[p] ↦
      kozyrevWavelet p k m l (fun _ : Fin 1 ↦ (p : ℚ_[p]) ^ (-k) * (y 0 + m)) *
        padicCanonicalAddChar p
          (padicDot (fun _ : Fin 1 ↦ (p : ℚ_[p]) ^ (-k) * (y 0 + m)) ξ)) =
      fun y ↦
        (((p : ℂ) ^ (-(k : ℂ) / 2)) *
          padicCanonicalAddChar p
            ((p : ℚ_[p]) ^ (-k) * m * ξ 0 + (p : ℚ_[p]) ^ (-1 : ℤ) * (l : ℚ_[p]) * m)) *
        ((padicBall p 1 0).indicator (fun _ ↦ (1 : ℂ)) y *
          padicCanonicalAddChar p
            (padicDot y
              (fun _ : Fin 1 ↦
                (p : ℚ_[p]) ^ (-k) * ξ 0 + (p : ℚ_[p]) ^ (-1 : ℤ) * (l : ℚ_[p])))) := by
    ext y
    have hy_ball : (fun _ : Fin 1 ↦
          (p : ℚ_[p]) ^ k * ((p : ℚ_[p]) ^ (-k) * (y 0 + m)) - m) = y := by
      ext i
      rw [Fin.fin_one_eq_zero i, ← mul_assoc, hcancel, one_mul, add_sub_cancel_right]
    have hdot1 : padicDot (fun _ : Fin 1 ↦ (p : ℚ_[p]) ^ (-k) * (y 0 + m)) ξ =
        (p : ℚ_[p]) ^ (-k) * (y 0 + m) * ξ 0 := by
      simp [padicDot_def]
    have hdot2 : padicDot y
          (fun _ : Fin 1 ↦
            (p : ℚ_[p]) ^ (-k) * ξ 0 + (p : ℚ_[p]) ^ (-1 : ℤ) * (l : ℚ_[p])) =
        y 0 * ((p : ℚ_[p]) ^ (-k) * ξ 0 + (p : ℚ_[p]) ^ (-1 : ℤ) * (l : ℚ_[p])) := by
      simp [padicDot_def]
    have hadd : (p : ℚ_[p]) ^ (k - 1) * (l : ℚ_[p]) * ((p : ℚ_[p]) ^ (-k) * (y 0 + m)) +
          (p : ℚ_[p]) ^ (-k) * (y 0 + m) * ξ 0 =
        ((p : ℚ_[p]) ^ (-k) * m * ξ 0 + (p : ℚ_[p]) ^ (-1 : ℤ) * (l : ℚ_[p]) * m) +
          y 0 * ((p : ℚ_[p]) ^ (-k) * ξ 0 + (p : ℚ_[p]) ^ (-1 : ℤ) * (l : ℚ_[p])) := by
      calc (p : ℚ_[p]) ^ (k - 1) * (l : ℚ_[p]) * ((p : ℚ_[p]) ^ (-k) * (y 0 + m)) +
            (p : ℚ_[p]) ^ (-k) * (y 0 + m) * ξ 0
          = ((p : ℚ_[p]) ^ (k - 1) * (p : ℚ_[p]) ^ (-k)) * (l : ℚ_[p]) * (y 0 + m) +
              (p : ℚ_[p]) ^ (-k) * (y 0 + m) * ξ 0 := by ring
        _ = (p : ℚ_[p]) ^ (-1 : ℤ) * (l : ℚ_[p]) * (y 0 + m) +
              (p : ℚ_[p]) ^ (-k) * (y 0 + m) * ξ 0 := by rw [hexp]
        _ = ((p : ℚ_[p]) ^ (-k) * m * ξ 0 + (p : ℚ_[p]) ^ (-1 : ℤ) * (l : ℚ_[p]) * m) +
              y 0 * ((p : ℚ_[p]) ^ (-k) * ξ 0 + (p : ℚ_[p]) ^ (-1 : ℤ) * (l : ℚ_[p])) := by
            ring
    have hchar_split :
        padicCanonicalAddChar p ((p : ℚ_[p]) ^ (k - 1) * (l : ℚ_[p]) *
            ((p : ℚ_[p]) ^ (-k) * (y 0 + m))) *
          padicCanonicalAddChar p ((p : ℚ_[p]) ^ (-k) * (y 0 + m) * ξ 0) =
        padicCanonicalAddChar p
            ((p : ℚ_[p]) ^ (-k) * m * ξ 0 + (p : ℚ_[p]) ^ (-1 : ℤ) * (l : ℚ_[p]) * m) *
          padicCanonicalAddChar p
            (y 0 * ((p : ℚ_[p]) ^ (-k) * ξ 0 + (p : ℚ_[p]) ^ (-1 : ℤ) * (l : ℚ_[p]))) := by
      rw [← AddChar.map_add_eq_mul, hadd, AddChar.map_add_eq_mul]
    rw [kozyrevWavelet_apply, kozyrevWaveletFun_def, hy_ball, hdot1, hdot2]
    calc ((p : ℂ) ^ (-(k : ℂ) / 2)) *
          padicCanonicalAddChar p ((p : ℚ_[p]) ^ (k - 1) * (l : ℚ_[p]) *
            ((p : ℚ_[p]) ^ (-k) * (y 0 + m))) *
          (padicBall p 1 0).indicator (fun _ ↦ (1 : ℂ)) y *
          padicCanonicalAddChar p ((p : ℚ_[p]) ^ (-k) * (y 0 + m) * ξ 0)
        = ((p : ℂ) ^ (-(k : ℂ) / 2)) *
            (padicCanonicalAddChar p ((p : ℚ_[p]) ^ (k - 1) * (l : ℚ_[p]) *
              ((p : ℚ_[p]) ^ (-k) * (y 0 + m))) *
              padicCanonicalAddChar p ((p : ℚ_[p]) ^ (-k) * (y 0 + m) * ξ 0)) *
            (padicBall p 1 0).indicator (fun _ ↦ (1 : ℂ)) y := by ring
      _ = _ := by rw [hchar_split]; ring
  rw [hrew, integral_const_mul]
  have hind : (fun y : Fin 1 → ℚ_[p] ↦
        (padicBall p 1 0).indicator (fun _ ↦ (1 : ℂ)) y *
          padicCanonicalAddChar p (padicDot y
            (fun _ : Fin 1 ↦
              (p : ℚ_[p]) ^ (-k) * ξ 0 + (p : ℚ_[p]) ^ (-1 : ℤ) * (l : ℚ_[p])))) =
      (padicBall p 1 0).indicator fun y ↦
        padicCanonicalAddChar p (padicDot y
          (fun _ : Fin 1 ↦
            (p : ℚ_[p]) ^ (-k) * ξ 0 + (p : ℚ_[p]) ^ (-1 : ℤ) * (l : ℚ_[p]))) := by
    ext y
    by_cases hy : y ∈ padicBall p 1 0 <;> simp [hy]
  rw [hind, integral_indicator (measurableSet_padicBall p 1 0),
    integral_padicBall_padicCanonicalAddChar]
  simp only [mul_zero, zpow_zero, one_mul, neg_zero]
  rw [← mul_assoc, ← mul_assoc, ofReal_zpow_mul_cpow_neg_half p k]

/-- For $p \nmid l$, every Kozyrev wavelet has Haar integral $0$. -/
theorem integral_kozyrevWavelet (k : ℤ) (m : ℚ_[p]) {l : ℕ} (hl : ¬ (p ∣ l)) :
    ∫ x, kozyrevWavelet p k m l x ∂(padicAddHaar p 1) = 0 := by
  rw [← padicFourier_zero p 1, padicFourier_kozyrevWavelet]
  have hnorm : ‖(p : ℚ_[p]) ^ (-1 : ℤ) * (l : ℚ_[p])‖ = (p : ℝ) := by
    rw [norm_mul, show ‖(p : ℚ_[p]) ^ (-1 : ℤ)‖ = (p : ℝ) by
        simp,
      norm_natCast_eq_one_of_not_dvd p hl, mul_one]
  have hnot : (fun _ : Fin 1 ↦ (p : ℚ_[p]) ^ (-k) * (0 : Fin 1 → ℚ_[p]) 0 +
      (p : ℚ_[p]) ^ (-1 : ℤ) * (l : ℚ_[p])) ∉ padicBall p 1 0 := by
    rw [mem_padicBall_iff, zpow_zero, pi_norm_const]
    simp only [Pi.zero_apply, mul_zero, zero_add, hnorm, not_le]
    exact prime_gt_one_real p
  rw [Set.indicator_of_notMem hnot, mul_zero]

/-- For $p \nmid l$, every Kozyrev wavelet belongs to the Lizorkin subspace
$\Phi(\mathbb{Q}_p^1)$. -/
theorem kozyrevWavelet_mem_lizorkinSubmodule (k : ℤ) (m : ℚ_[p]) {l : ℕ}
    (hl : ¬ (p ∣ l)) :
    kozyrevWavelet p k m l ∈ lizorkinSubmodule p 1 :=
  (mem_lizorkinSubmodule_iff p 1).mpr (integral_kozyrevWavelet p k m hl)

end KozyrevHaarFourier

end KozyrevWaveletDef

/-! ### Orthonormality and Complex Vladimirov Eigenfunctions -/

section OrthonormalityAndEigenfunctions

variable (p : ℕ) [Fact p.Prime] [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]

private lemma norm_eq_of_padicFourier_kozyrevWavelet_ne_zero {k : ℤ} {m : ℚ_[p]}
    {l : ℕ} (hl : ¬ (p ∣ l)) {ξ : Fin 1 → ℚ_[p]}
    (hξ : padicFourier p 1 (kozyrevWavelet p k m l) ξ ≠ 0) :
    ‖ξ‖ = (p : ℝ) ^ (1 - k) := by
  rw [padicFourier_kozyrevWavelet] at hξ
  have hmem : (fun _ : Fin 1 ↦
      (p : ℚ_[p]) ^ (-k) * ξ 0 + (p : ℚ_[p]) ^ (-1 : ℤ) * (l : ℚ_[p])) ∈
      padicBall p 1 0 := by
    by_contra hnot
    exact hξ (by rw [Set.indicator_of_notMem hnot, mul_zero])
  rw [mem_padicBall_iff, zpow_zero, pi_norm_const] at hmem
  have hpl_norm : ‖(p : ℚ_[p]) ^ (-1 : ℤ) * (l : ℚ_[p])‖ = (p : ℝ) := by
    rw [norm_mul, show ‖(p : ℚ_[p]) ^ (-1 : ℤ)‖ = (p : ℝ) by
        simp,
      norm_natCast_eq_one_of_not_dvd p hl, mul_one]
  have hp_gt : (1 : ℝ) < p := prime_gt_one_real p
  have hscaled_norm : ‖(p : ℚ_[p]) ^ (-k) * ξ 0‖ = (p : ℝ) := by
    by_contra hne
    have hiso : ‖(p : ℚ_[p]) ^ (-k) * ξ 0 + (p : ℚ_[p]) ^ (-1 : ℤ) * (l : ℚ_[p])‖ =
        max ‖(p : ℚ_[p]) ^ (-k) * ξ 0‖ ‖(p : ℚ_[p]) ^ (-1 : ℤ) * (l : ℚ_[p])‖ :=
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rwa [hpl_norm])
    have hgt : 1 < ‖(p : ℚ_[p]) ^ (-k) * ξ 0 + (p : ℚ_[p]) ^ (-1 : ℤ) * (l : ℚ_[p])‖ := by
      rw [hiso, hpl_norm]
      exact hp_gt.trans_le (le_max_right _ _)
    exact not_le_of_gt hgt hmem
  have hpk_norm : ‖(p : ℚ_[p]) ^ (-k)‖ = (p : ℝ) ^ k := by
    simp
  rw [norm_mul, hpk_norm] at hscaled_norm
  have hx0_norm : ‖ξ 0‖ = (p : ℝ) ^ (1 - k) := by
    have hpk_ne : (p : ℝ) ^ k ≠ 0 := zpow_ne_zero k (prime_pos_real p).ne'
    have hdiv : ‖ξ 0‖ = (p : ℝ) / (p : ℝ) ^ k :=
      eq_div_of_mul_eq hpk_ne (by linarith [hscaled_norm])
    rw [hdiv, div_eq_mul_inv, ← zpow_neg, ← zpow_one_add₀ (prime_pos_real p).ne',
      show (1 : ℤ) + -k = 1 - k by ring]
  have hnorm_xi : ‖ξ‖ = ‖ξ 0‖ := by
    rw [show ξ = fun _ : Fin 1 ↦ ξ 0 by ext i; rw [Fin.fin_one_eq_zero i], pi_norm_const]
  exact hnorm_xi.trans hx0_norm

/-- Distinct-scale $L^2$-orthogonality: for $k_1 \ne k_2$ and $p \nmid l_1, l_2$,
the wavelets $\psi_{k_1, m_1, l_1}$ and $\psi_{k_2, m_2, l_2}$ are orthogonal in
$L^2(\mathbb{Q}_p, \mu_p^1)$. -/
theorem inner_kozyrevWavelet_eq_zero_of_ne_scale {k₁ k₂ : ℤ} (hk : k₁ ≠ k₂)
    (m₁ m₂ : ℚ_[p]) {l₁ l₂ : ℕ} (hl₁ : ¬ (p ∣ l₁)) (hl₂ : ¬ (p ∣ l₂)) :
    ∫ x, star (kozyrevWavelet p k₁ m₁ l₁ x) * kozyrevWavelet p k₂ m₂ l₂ x
      ∂(padicAddHaar p 1) = 0 := by
  have hmul : (fun x : Fin 1 → ℚ_[p] ↦
        star (kozyrevWavelet p k₁ m₁ l₁ x) * kozyrevWavelet p k₂ m₂ l₂ x) =
      fun x ↦ kozyrevWavelet p k₂ m₂ l₂ x * star (kozyrevWavelet p k₁ m₁ l₁ x) := by
    ext x; ring
  rw [hmul, ← integral_padicFourier_mul_conj p 1
    (kozyrevWavelet p k₂ m₂ l₂).mem_localSchwartz
    (kozyrevWavelet p k₁ m₁ l₁).mem_localSchwartz]
  have hzero : (fun ξ : Fin 1 → ℚ_[p] ↦
        padicFourier p 1 (kozyrevWavelet p k₂ m₂ l₂) ξ *
          star (padicFourier p 1 (kozyrevWavelet p k₁ m₁ l₁) ξ)) = 0 := by
    ext ξ
    by_cases h1 : padicFourier p 1 (kozyrevWavelet p k₁ m₁ l₁) ξ = 0
    · simp [h1]
    · by_cases h2 : padicFourier p 1 (kozyrevWavelet p k₂ m₂ l₂) ξ = 0
      · simp [h2]
      · exfalso
        have hn1 := norm_eq_of_padicFourier_kozyrevWavelet_ne_zero p hl₁ h1
        have hn2 := norm_eq_of_padicFourier_kozyrevWavelet_ne_zero p hl₂ h2
        have hinj := (zpow_right_inj₀ (prime_pos_real p)
          (prime_gt_one_real p).ne').mp (hn1.symm.trans hn2)
        exact hk (by omega)
  rw [hzero]
  simp

/-- Disjoint-shift $L^2$-orthogonality: for $\|m_1 - m_2\|_p > 1$, the wavelets
$\psi_{k, m_1, l_1}$ and $\psi_{k, m_2, l_2}$ have disjoint supports, hence zero
$L^2$-inner product. -/
theorem inner_kozyrevWavelet_eq_zero_of_disjoint_shift (k : ℤ) {m₁ m₂ : ℚ_[p]}
    (hm : 1 < ‖m₁ - m₂‖) (l₁ l₂ : ℕ) :
    ∫ x, star (kozyrevWavelet p k m₁ l₁ x) * kozyrevWavelet p k m₂ l₂ x
      ∂(padicAddHaar p 1) = 0 := by
  have hzero : (fun x : Fin 1 → ℚ_[p] ↦
        star (kozyrevWavelet p k m₁ l₁ x) * kozyrevWavelet p k m₂ l₂ x) = 0 := by
    ext x
    by_cases h1 : (fun _ : Fin 1 ↦ (p : ℚ_[p]) ^ k * x 0 - m₁) ∈ padicBall p 1 0
    · by_cases h2 : (fun _ : Fin 1 ↦ (p : ℚ_[p]) ^ k * x 0 - m₂) ∈ padicBall p 1 0
      · exfalso
        rw [mem_padicBall_iff, zpow_zero, pi_norm_const] at h1 h2
        have hdiff : m₁ - m₂ =
            ((p : ℚ_[p]) ^ k * x 0 - m₂) + -((p : ℚ_[p]) ^ k * x 0 - m₁) := by ring
        have hle : ‖m₁ - m₂‖ ≤ 1 := by
          rw [hdiff]
          exact (IsUltrametricDist.norm_add_le_max _ _).trans
            (by rw [norm_neg]; exact max_le h2 h1)
        exact not_lt_of_ge hle hm
      · simp [kozyrevWavelet_apply, kozyrevWaveletFun_def,
          Set.indicator_of_notMem h2]
    · simp [kozyrevWavelet_apply, kozyrevWaveletFun_def,
        Set.indicator_of_notMem h1]
  rw [hzero]
  simp

omit [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] in
private lemma star_cpow_neg_half_mul (k : ℤ) :
    (((p : ℝ) ^ k : ℝ) : ℂ) *
      (star ((p : ℂ) ^ (-(k : ℂ) / 2)) * ((p : ℂ) ^ (-(k : ℂ) / 2))) = 1 := by
  have hp_pos : (0 : ℝ) < p := prime_pos_real p
  have hreal : (p : ℂ) ^ (-(k : ℂ) / 2) = (((p : ℝ) ^ (-(k : ℝ) / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hp_pos.le]
    push_cast
    rfl
  rw [hreal, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, ← Real.rpow_add hp_pos, ← Real.rpow_intCast (p : ℝ) k,
    ← Real.rpow_add hp_pos, show (k : ℝ) + (-(k : ℝ) / 2 + -(k : ℝ) / 2) = 0 by ring,
    Real.rpow_zero, Complex.ofReal_one]

/-- Same-scale, same-shift inner product: for $1 \le l_1, l_2 < p$,
$\langle \psi_{k, m, l_1}, \psi_{k, m, l_2} \rangle_{L^2} = \delta_{l_1, l_2}$. -/
theorem inner_kozyrevWavelet_same_scale_shift (k : ℤ) (m : ℚ_[p]) {l₁ l₂ : ℕ}
    (hl₁ : 1 ≤ l₁ ∧ l₁ < p) (hl₂ : 1 ≤ l₂ ∧ l₂ < p) :
    ∫ x, star (kozyrevWavelet p k m l₁ x) * kozyrevWavelet p k m l₂ x
      ∂(padicAddHaar p 1) = if l₁ = l₂ then 1 else 0 := by
  rw [integral_kozyrevWavelet_subst p _ k m, Complex.real_smul]
  have hp0 : (p : ℚ_[p]) ≠ 0 := prime_ne_zero_padic p
  have hcancel : (p : ℚ_[p]) ^ k * (p : ℚ_[p]) ^ (-k) = 1 := by
    rw [← zpow_add₀ hp0, add_neg_cancel, zpow_zero]
  have hexp : (p : ℚ_[p]) ^ (k - 1) * (p : ℚ_[p]) ^ (-k) = (p : ℚ_[p]) ^ (-1 : ℤ) := by
    rw [← zpow_add₀ hp0]
    congr 1
    ring
  have hψ := isSmoothUnitaryAddChar_padicCanonicalAddChar p
  have hrew : (fun y : Fin 1 → ℚ_[p] ↦
      star (kozyrevWavelet p k m l₁
          (fun _ : Fin 1 ↦ (p : ℚ_[p]) ^ (-k) * (y 0 + m))) *
        kozyrevWavelet p k m l₂
          (fun _ : Fin 1 ↦ (p : ℚ_[p]) ^ (-k) * (y 0 + m))) =
      fun y ↦
        (star ((p : ℂ) ^ (-(k : ℂ) / 2)) * ((p : ℂ) ^ (-(k : ℂ) / 2)) *
          padicCanonicalAddChar p
            ((p : ℚ_[p]) ^ (-1 : ℤ) * ((l₂ : ℚ_[p]) - (l₁ : ℚ_[p])) * m)) *
        ((padicBall p 1 0).indicator (fun _ ↦ (1 : ℂ)) y *
          padicCanonicalAddChar p (padicDot y
            (fun _ : Fin 1 ↦
              (p : ℚ_[p]) ^ (-1 : ℤ) * ((l₂ : ℚ_[p]) - (l₁ : ℚ_[p]))))) := by
    ext y
    have hy_ball : (fun _ : Fin 1 ↦
          (p : ℚ_[p]) ^ k * ((p : ℚ_[p]) ^ (-k) * (y 0 + m)) - m) = y := by
      ext i
      rw [Fin.fin_one_eq_zero i, ← mul_assoc, hcancel, one_mul, add_sub_cancel_right]
    have hdot : padicDot y
          (fun _ : Fin 1 ↦
            (p : ℚ_[p]) ^ (-1 : ℤ) * ((l₂ : ℚ_[p]) - (l₁ : ℚ_[p]))) =
        y 0 * ((p : ℚ_[p]) ^ (-1 : ℤ) * ((l₂ : ℚ_[p]) - (l₁ : ℚ_[p]))) := by
      simp [padicDot_def]
    have hchar_prod :
        star (padicCanonicalAddChar p
            ((p : ℚ_[p]) ^ (k - 1) * (l₁ : ℚ_[p]) *
              ((p : ℚ_[p]) ^ (-k) * (y 0 + m)))) *
          padicCanonicalAddChar p
            ((p : ℚ_[p]) ^ (k - 1) * (l₂ : ℚ_[p]) *
              ((p : ℚ_[p]) ^ (-k) * (y 0 + m))) =
        padicCanonicalAddChar p
            ((p : ℚ_[p]) ^ (-1 : ℤ) * ((l₂ : ℚ_[p]) - (l₁ : ℚ_[p])) * m) *
          padicCanonicalAddChar p
            (y 0 * ((p : ℚ_[p]) ^ (-1 : ℤ) * ((l₂ : ℚ_[p]) - (l₁ : ℚ_[p])))) := by
      rw [← hψ.apply_neg, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 1
      calc -((p : ℚ_[p]) ^ (k - 1) * (l₁ : ℚ_[p]) * ((p : ℚ_[p]) ^ (-k) * (y 0 + m))) +
            (p : ℚ_[p]) ^ (k - 1) * (l₂ : ℚ_[p]) * ((p : ℚ_[p]) ^ (-k) * (y 0 + m))
          = ((p : ℚ_[p]) ^ (k - 1) * (p : ℚ_[p]) ^ (-k)) *
              ((l₂ : ℚ_[p]) - (l₁ : ℚ_[p])) * (y 0 + m) := by ring
        _ = (p : ℚ_[p]) ^ (-1 : ℤ) * ((l₂ : ℚ_[p]) - (l₁ : ℚ_[p])) * (y 0 + m) := by
            rw [hexp]
        _ = (p : ℚ_[p]) ^ (-1 : ℤ) * ((l₂ : ℚ_[p]) - (l₁ : ℚ_[p])) * m +
              y 0 * ((p : ℚ_[p]) ^ (-1 : ℤ) * ((l₂ : ℚ_[p]) - (l₁ : ℚ_[p]))) := by
            ring
    have hind_sq :
        star ((padicBall p 1 0).indicator (fun _ ↦ (1 : ℂ)) y) *
          (padicBall p 1 0).indicator (fun _ ↦ (1 : ℂ)) y =
        (padicBall p 1 0).indicator (fun _ ↦ (1 : ℂ)) y := by
      by_cases hy : y ∈ padicBall p 1 0 <;> simp [hy]
    have hsplit :
        star (((p : ℂ) ^ (-(k : ℂ) / 2)) *
            padicCanonicalAddChar p
              ((p : ℚ_[p]) ^ (k - 1) * (l₁ : ℚ_[p]) *
                ((p : ℚ_[p]) ^ (-k) * (y 0 + m))) *
            (padicBall p 1 0).indicator (fun _ ↦ (1 : ℂ)) y) *
          (((p : ℂ) ^ (-(k : ℂ) / 2)) *
            padicCanonicalAddChar p
              ((p : ℚ_[p]) ^ (k - 1) * (l₂ : ℚ_[p]) *
                ((p : ℚ_[p]) ^ (-k) * (y 0 + m))) *
            (padicBall p 1 0).indicator (fun _ ↦ (1 : ℂ)) y) =
        (star ((p : ℂ) ^ (-(k : ℂ) / 2)) * ((p : ℂ) ^ (-(k : ℂ) / 2))) *
          (star (padicCanonicalAddChar p
              ((p : ℚ_[p]) ^ (k - 1) * (l₁ : ℚ_[p]) *
                ((p : ℚ_[p]) ^ (-k) * (y 0 + m)))) *
            padicCanonicalAddChar p
              ((p : ℚ_[p]) ^ (k - 1) * (l₂ : ℚ_[p]) *
                ((p : ℚ_[p]) ^ (-k) * (y 0 + m)))) *
          (star ((padicBall p 1 0).indicator (fun _ ↦ (1 : ℂ)) y) *
            (padicBall p 1 0).indicator (fun _ ↦ (1 : ℂ)) y) := by
      simp only [star_mul']
      ring
    rw [kozyrevWavelet_apply, kozyrevWavelet_apply, kozyrevWaveletFun_def,
      kozyrevWaveletFun_def, hy_ball, hdot, hsplit, hchar_prod, hind_sq]
    ring
  rw [hrew, integral_const_mul]
  have hind : (fun y : Fin 1 → ℚ_[p] ↦
        (padicBall p 1 0).indicator (fun _ ↦ (1 : ℂ)) y *
          padicCanonicalAddChar p (padicDot y
            (fun _ : Fin 1 ↦
              (p : ℚ_[p]) ^ (-1 : ℤ) * ((l₂ : ℚ_[p]) - (l₁ : ℚ_[p]))))) =
      (padicBall p 1 0).indicator fun y ↦
        padicCanonicalAddChar p (padicDot y
          (fun _ : Fin 1 ↦
            (p : ℚ_[p]) ^ (-1 : ℤ) * ((l₂ : ℚ_[p]) - (l₁ : ℚ_[p])))) := by
    ext y
    by_cases hy : y ∈ padicBall p 1 0 <;> simp [hy]
  rw [hind, integral_indicator (measurableSet_padicBall p 1 0),
    integral_padicBall_padicCanonicalAddChar]
  simp only [mul_zero, zpow_zero, one_mul, neg_zero]
  have hpref : (((p : ℝ) ^ k : ℝ) : ℂ) *
        (star ((p : ℂ) ^ (-(k : ℂ) / 2)) * ((p : ℂ) ^ (-(k : ℂ) / 2)) *
          padicCanonicalAddChar p
            ((p : ℚ_[p]) ^ (-1 : ℤ) * ((l₂ : ℚ_[p]) - (l₁ : ℚ_[p])) * m)) =
      padicCanonicalAddChar p
        ((p : ℚ_[p]) ^ (-1 : ℤ) * ((l₂ : ℚ_[p]) - (l₁ : ℚ_[p])) * m) := by
    calc (((p : ℝ) ^ k : ℝ) : ℂ) *
          (star ((p : ℂ) ^ (-(k : ℂ) / 2)) * ((p : ℂ) ^ (-(k : ℂ) / 2)) *
            padicCanonicalAddChar p
              ((p : ℚ_[p]) ^ (-1 : ℤ) * ((l₂ : ℚ_[p]) - (l₁ : ℚ_[p])) * m))
        = ((((p : ℝ) ^ k : ℝ) : ℂ) *
            (star ((p : ℂ) ^ (-(k : ℂ) / 2)) * ((p : ℂ) ^ (-(k : ℂ) / 2)))) *
          padicCanonicalAddChar p
            ((p : ℚ_[p]) ^ (-1 : ℤ) * ((l₂ : ℚ_[p]) - (l₁ : ℚ_[p])) * m) := by ring
      _ = _ := by rw [star_cpow_neg_half_mul p k, one_mul]
  rw [← mul_assoc, hpref]
  split_ifs with heq
  · subst heq
    simp
  · have hnorm : ‖(p : ℚ_[p]) ^ (-1 : ℤ) * ((l₂ : ℚ_[p]) - (l₁ : ℚ_[p]))‖ =
        (p : ℝ) := by
      rw [norm_mul, show ‖(p : ℚ_[p]) ^ (-1 : ℤ)‖ = (p : ℝ) by simp,
        norm_sub_natCast_eq_one_of_ne p hl₁.2 hl₂.2 heq, mul_one]
    have hnot : (fun _ : Fin 1 ↦
        (p : ℚ_[p]) ^ (-1 : ℤ) * ((l₂ : ℚ_[p]) - (l₁ : ℚ_[p]))) ∉
        padicBall p 1 0 := by
      rw [mem_padicBall_iff, zpow_zero, pi_norm_const, hnorm, not_le]
      exact prime_gt_one_real p
    rw [Set.indicator_of_notMem hnot, mul_zero]

private lemma inner_kozyrevWaveletLp_eq_integral (k₁ k₂ : ℤ) (m₁ m₂ : ℚ_[p])
    (l₁ l₂ : ℕ) :
    ⟪kozyrevWaveletLp p k₁ m₁ l₁, kozyrevWaveletLp p k₂ m₂ l₂⟫_ℂ =
      ∫ x, star (kozyrevWavelet p k₁ m₁ l₁ x) * kozyrevWavelet p k₂ m₂ l₂ x
        ∂(padicAddHaar p 1) := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_kozyrevWaveletLp p k₁ m₁ l₁,
    coeFn_kozyrevWaveletLp p k₂ m₂ l₂] with x hx1 hx2
  rw [hx1, hx2, RCLike.inner_apply, RCLike.star_def, mul_comm]

/-- **Full Kozyrev wavelet orthonormality**: for any family of shifts `m : ι → ℚ_[p]`
satisfying `1 < ‖m i - m j‖` for `i ≠ j` (e.g., coset representatives of
$\mathbb{Q}_p / \mathbb{Z}_p$), the family
$\{\psi_{k, m_i, l} \mid k \in \mathbb{Z},\ i \in \iota,\ 1 \le l < p\}$ is
orthonormal in $L^2(\mathbb{Q}_p^1, \mu_p^1)$. -/
theorem orthonormal_kozyrevWavelet {ι : Type*} (m : ι → ℚ_[p])
    (hm : Pairwise fun i j ↦ 1 < ‖m i - m j‖) :
    Orthonormal ℂ
      (fun idx : ℤ × ι × {l : ℕ // 1 ≤ l ∧ l < p} ↦
        kozyrevWaveletLp p idx.1 (m idx.2.1) idx.2.2.1) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨k₁, i₁, ⟨l₁, hl₁⟩⟩ ⟨k₂, i₂, ⟨l₂, hl₂⟩⟩
  rw [inner_kozyrevWaveletLp_eq_integral]
  by_cases hk : k₁ = k₂
  · subst hk
    by_cases hi : i₁ = i₂
    · subst hi
      rw [inner_kozyrevWavelet_same_scale_shift p k₁ (m i₁) hl₁ hl₂]
      by_cases hl : l₁ = l₂
      · simp [hl]
      · have hne : (⟨k₁, i₁, ⟨l₁, hl₁⟩⟩ : ℤ × ι × {l : ℕ // 1 ≤ l ∧ l < p}) ≠
            ⟨k₁, i₁, ⟨l₂, hl₂⟩⟩ := fun h ↦ hl (by simpa using h)
        simp [hl, hne]
    · have hne : (⟨k₁, i₁, ⟨l₁, hl₁⟩⟩ : ℤ × ι × {l : ℕ // 1 ≤ l ∧ l < p}) ≠
          ⟨k₁, i₂, ⟨l₂, hl₂⟩⟩ := fun h ↦ hi (Prod.mk.inj (Prod.mk.inj h).2).1
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h))]
      exact inner_kozyrevWavelet_eq_zero_of_disjoint_shift p k₁ (hm hi) l₁ l₂
  · have hne : (⟨k₁, i₁, ⟨l₁, hl₁⟩⟩ : ℤ × ι × {l : ℕ // 1 ≤ l ∧ l < p}) ≠
        ⟨k₂, i₂, ⟨l₂, hl₂⟩⟩ := fun h ↦ hk (Prod.mk.inj h).1
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h))]
    exact inner_kozyrevWavelet_eq_zero_of_ne_scale p hk (m i₁) (m i₂)
      (Nat.not_dvd_of_pos_of_lt hl₁.1 hl₁.2)
      (Nat.not_dvd_of_pos_of_lt hl₂.1 hl₂.2)

/-- **Radial Kozyrev wavelet orthonormality**: the fixed-shift, fixed-character
family $\{\psi_{k, 0, 1} \mid k \in \mathbb{Z}\}$ is orthonormal in
$L^2(\mathbb{Q}_p^1, \mu_p^1)$. -/
theorem orthonormal_kozyrevWavelet_radial :
    Orthonormal ℂ (fun k : ℤ ↦ kozyrevWaveletLp p k 0 1) := by
  let m : Unit → ℚ_[p] := fun _ ↦ 0
  have hm : Pairwise fun i j : Unit ↦ 1 < ‖m i - m j‖ := fun i j hij ↦
    absurd (Subsingleton.elim i j) hij
  have h := orthonormal_kozyrevWavelet p m hm
  have hl : 1 ≤ 1 ∧ 1 < p := ⟨le_rfl, (Fact.out : p.Prime).one_lt⟩
  classical
  rw [orthonormal_iff_ite] at h ⊢
  intro k₁ k₂
  have h1 := h (k₁, (), ⟨1, hl⟩) (k₂, (), ⟨1, hl⟩)
  by_cases hk : k₁ = k₂
  · simpa [hk] using h1
  · have hne : (k₁, (), (⟨1, hl⟩ : {l : ℕ // 1 ≤ l ∧ l < p})) ≠ (k₂, (), ⟨1, hl⟩) :=
      fun heq ↦ hk (congrArg Prod.fst heq)
    simpa [hk, hne] using h1

/-- **Kozyrev's complex Vladimirov eigenfunction theorem**: for $p \nmid l$ and every
$\alpha \in \mathbb{C}$, the Kozyrev wavelet $\psi_{k, m, l}$ is an eigenfunction of
$D^{\alpha, 1}$ with eigenvalue $p^{\alpha (1 - k)}$:
$$(D^{\alpha, 1} \psi_{k, m, l})(x) = p^{\alpha (1 - k)}\,\psi_{k, m, l}(x).$$ -/
theorem vladimirovComplexTestFun_kozyrevWavelet (k : ℤ) (m : ℚ_[p]) {l : ℕ}
    (hl : ¬ (p ∣ l)) (α : ℂ) (x : Fin 1 → ℚ_[p]) :
    vladimirovComplexTestFun p 1 α (kozyrevWavelet p k m l) x =
      ((p : ℂ) ^ (α * ((1 - k : ℤ) : ℂ))) * kozyrevWavelet p k m l x := by
  rw [vladimirovComplexTestFun_def]
  have hp_pos : (0 : ℝ) < p := prime_pos_real p
  have hfun : (fun ξ : Fin 1 → ℚ_[p] ↦
        vladimirovComplexSymbol p 1 α ξ *
          padicFourier p 1 (kozyrevWavelet p k m l) ξ) =
      ((p : ℂ) ^ (α * ((1 - k : ℤ) : ℂ))) •
        padicFourier p 1 (kozyrevWavelet p k m l) := by
    ext ξ
    rw [Pi.smul_apply, smul_eq_mul]
    by_cases hξ : padicFourier p 1 (kozyrevWavelet p k m l) ξ = 0
    · simp [hξ]
    · have hnorm := norm_eq_of_padicFourier_kozyrevWavelet_ne_zero p hl hξ
      have hsym : vladimirovComplexSymbol p 1 α ξ =
          (p : ℂ) ^ (α * ((1 - k : ℤ) : ℂ)) := by
        rw [vladimirovComplexSymbol_def, hnorm, ← Real.rpow_intCast (p : ℝ) (1 - k),
          ← Complex.cpow_mul_ofReal_nonneg hp_pos.le ((1 - k : ℤ) : ℝ) α]
        congr 1
        push_cast
        ring
      rw [hsym]
  rw [hfun, padicInvFourier_smul, Pi.smul_apply, smul_eq_mul,
    padicInvFourier_padicFourier p 1 (kozyrevWavelet p k m l).mem_localSchwartz]

/-- **Analytic derivative of the complex Vladimirov operator on Kozyrev wavelets**:
$$\left.\frac{d}{d\alpha}(D^{\alpha, 1} \psi_{k, m, l})(x)\right|_{\alpha = 0}
  = (1 - k)\,\log p\,\psi_{k, m, l}(x).$$ -/
theorem hasDerivAt_vladimirovComplexTestFun_kozyrevWavelet (k : ℤ) (m : ℚ_[p])
    {l : ℕ} (hl : ¬ (p ∣ l)) (x : Fin 1 → ℚ_[p]) :
    HasDerivAt
      (fun α : ℂ ↦ vladimirovComplexTestFun p 1 α (kozyrevWavelet p k m l) x)
      (((1 - k : ℤ) : ℂ) * (Real.log p : ℂ) * kozyrevWavelet p k m l x) 0 := by
  have hcongr : (fun α : ℂ ↦
        vladimirovComplexTestFun p 1 α (kozyrevWavelet p k m l) x) =
      fun α : ℂ ↦
        ((p : ℂ) ^ (α * ((1 - k : ℤ) : ℂ))) * kozyrevWavelet p k m l x :=
    funext fun α ↦ vladimirovComplexTestFun_kozyrevWavelet p k m hl α x
  rw [hcongr]
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hlin : HasDerivAt (fun α : ℂ ↦ α * ((1 - k : ℤ) : ℂ))
      ((1 - k : ℤ) : ℂ) 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).mul_const ((1 - k : ℤ) : ℂ)
  have hpow := (hlin.const_cpow (Or.inl hp_ne)).mul_const (kozyrevWavelet p k m l x)
  have hderiv_eq : (p : ℂ) ^ ((0 : ℂ) * ((1 - k : ℤ) : ℂ)) * Complex.log (p : ℂ) *
        ((1 - k : ℤ) : ℂ) * kozyrevWavelet p k m l x =
      ((1 - k : ℤ) : ℂ) * (Real.log p : ℂ) * kozyrevWavelet p k m l x := by
    rw [zero_mul, Complex.cpow_zero, one_mul,
      ← Complex.ofReal_natCast p, ← Complex.ofReal_log (Nat.cast_nonneg p)]
    ring
  rwa [hderiv_eq] at hpow

/-- **Concrete $2$-adic non-vacuity witness**: for $p = 2$, $k = 0$, $m = 0$, $l = 1$,
and $\alpha = 1$, we have $\psi_{0, 0, 1}(0) = 1$, $(D^{1, 1} \psi_{0, 0, 1})(0) = 2$,
and $\|\psi_{0, 0, 1}\|_{L^2(\mathbb{Q}_2)} = 1$. -/
theorem kozyrevWavelet_two_eigenvalue :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let _ : MeasurableSpace ℚ_[2] := borel ℚ_[2]
    have _ : BorelSpace ℚ_[2] := ⟨rfl⟩
    kozyrevWavelet 2 0 0 1 0 = 1 ∧
      vladimirovComplexTestFun 2 1 1 (kozyrevWavelet 2 0 0 1) 0 = 2 ∧
      ‖kozyrevWaveletLp 2 0 0 1‖ = 1 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : MeasurableSpace ℚ_[2] := borel ℚ_[2]
  have _ : BorelSpace ℚ_[2] := ⟨rfl⟩
  have hl : ¬ (2 ∣ 1) := by decide
  have hval : kozyrevWavelet 2 0 0 1 0 = 1 := by
    rw [kozyrevWavelet_apply, kozyrevWaveletFun_def]
    simp
  refine ⟨hval, ?_, (orthonormal_kozyrevWavelet_radial 2).norm_eq_one 0⟩
  rw [vladimirovComplexTestFun_kozyrevWavelet 2 0 0 hl 1 0, hval]
  norm_num

end OrthonormalityAndEigenfunctions

end PadicAnalysis
