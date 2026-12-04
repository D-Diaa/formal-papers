/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_5_1P2.TwistedIntertwining

import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Group.Integral

/-!
# Multiplicative Mellin Transform on $\mathcal{S}_E(G)$ and Injectivity on Isotypic Fibers

Develops the multiplicative Mellin transform $\mathcal{M}_\chi : \mathcal{S}_E(G) \to
(\mathbb{C} \to \mathbb{C})$ on an $\mathbb{R}_{>0}$-modulated locally compact abelian group
$(G, |\cdot|_G, \tau)$ with unitary character $\chi \in \widehat{G}$, proved under standard Lean
axioms:

1. **Injectivity of the bilateral Laplace transform on $\mathcal{S}_E(\mathbb{R})$**:
   `PaperLib.PeriodicSchauder.Monogenic.ExpSchwartzReal.laplaceTransform_injective`, proved
   directly from Mathlib's Fourier inversion formula `Continuous.fourierInv_fourier_eq`.
2. **Group Mellin transform $\mathcal{M}_\chi$ on $\mathcal{S}_E(G)$**:
   $(\mathcal{M}_\chi \varphi)(s) = \int_G \varphi(g)\,\overline{\chi(g)}\,|g|_G^s\,d\mu_G(g)$
   (`groupMellin`, `groupMellinCLM`), proved to be continuous in $\varphi$ for every
   $s \in \mathbb{C}$, invariant under the compact isotypic projection $\Phi_{\chi|_{G_1}}$, and
   injective on the isotypic fiber $H^0(\chi|_{G_1}, \mathcal{S}_E(G))$
   (`groupMellin_injective_on_isotypic`).
3. **Difference-operator multiplier and character-evaluation poles**:
   for every $\gamma \in G$ and $s \in \mathbb{C}$,
   $\mathcal{M}_\chi(\varphi - T_\gamma \varphi)(s) = (1 - \chi(\gamma)|\gamma|_G^{-s})
   \mathcal{M}_\chi(\varphi)(s)$ (`groupMellin_diffOpCLM`). When $\log|\gamma|_G \neq 0$, the zero
   locus of $1 - \chi(\gamma)|\gamma|_G^{-s}$ consists precisely of the discrete points
   `mellinPole M γ χ m` ($m \in \mathbb{Z}$), at which $\mathcal{M}_\chi(\varphi)(s_{\chi,m})$
   coincides identically with the character integration functional
   `charFunctionalCLM M (M.fiberCharacter γ χ m) φ`.

## Main definitions

Inside `namespace PaperLib.PeriodicSchauder.Monogenic`:

- `ExpSchwartzModulated.groupMellin`: the multiplicative Mellin transform
  $(\mathcal{M}_\chi \varphi)(s)$ on $\mathcal{S}_E(G)$.
- `ExpSchwartzModulated.groupMellinCLM`: evaluation of the multiplicative Mellin transform as a
  continuous linear functional in `StrongDual`.
- `ExpSchwartzModulated.mellinPole`: the discrete pole lattice
  $s_{\chi,m} = i t_0(\chi) - 2\pi i m / \log|\gamma|_G$.

## Main results

- `ExpSchwartzReal.eq_zero_of_laplaceTransform_eq_zero` and
  `ExpSchwartzReal.laplaceTransform_injective`: injectivity of the bilateral Laplace transform on
  $\mathcal{S}_E(\mathbb{R})$.
- `ExpSchwartzModulated.integrable_groupMellin_integrand`: Haar-measure integrability of the group
  Mellin integrand for every $s \in \mathbb{C}$.
- `ExpSchwartzModulated.groupMellin_comp_isotypicProjCLM`: invariance of $\mathcal{M}_\chi$ under
  the compact isotypic projection $\Phi_{\chi|_{G_1}}$.
- `ExpSchwartzModulated.groupMellin_diffOpCLM`: the difference-operator multiplier identity.
- `ExpSchwartzModulated.multiplier_eq_zero_iff`: exact characterization of the multiplier zero
  locus by `mellinPole`.
- `ExpSchwartzModulated.groupMellin_mellinPole_eq_charFunctionalCLM`: pole evaluation identity with
  the character functional `charFunctionalCLM`.
- `ExpSchwartzModulated.groupMellin_eq_laplaceTransform` and
  `ExpSchwartzModulated.groupMellin_injective_on_isotypic`: reduction to the bilateral Laplace
  transform and injectivity on isotypic fibers.

## References

- Walter Rudin (1990), *Fourier Analysis on Groups*, Wiley Classics Library, John Wiley & Sons,
  doi:10.1002/9781118165621.
- Gerald B. Folland (2015), *A Course in Abstract Harmonic Analysis*, Textbooks in Mathematics,
  CRC Press, doi:10.1201/b19172.
- M. Scott Osborne (1975), *On the Schwartz-Bruhat space and the Paley-Wiener theorem for locally
  compact abelian groups*, Journal of Functional Analysis, doi:10.1016/0022-1236(75)90005-1.
- Alain Connes (1999), *Trace formula in noncommutative geometry and the zeros of the Riemann
  zeta function*, Selecta Mathematica, doi:10.1007/s000290050042.
- Ralf Meyer (2005), *On a representation of the idele class group related to primes and zeros
  of L-functions*, Duke Mathematical Journal, doi:10.1215/s0012-7094-04-12734-4.
-/

public section

open Filter MeasureTheory FourierTransform
open scoped RealInnerProductSpace
open PeriodicSchauder.Monogenic

namespace PaperLib.PeriodicSchauder.Monogenic

/-! ### 1. Injectivity of the bilateral Laplace transform on $\mathcal{S}_E(\mathbb{R})$ -/

namespace ExpSchwartzReal

open _root_.PeriodicSchauder.Monogenic.ExpSchwartzReal

/-- The bilateral Laplace transform on `ExpSchwartzReal` evaluates to the Fourier integral along
the imaginary axis: `𝓕 f w = laplaceTransform f (2π i w)`. -/
private lemma fourier_eq_laplaceTransform (f : ExpSchwartzReal) (w : ℝ) :
    𝓕 (⇑f : ℝ → ℂ) w = laplaceTransform f (2 * Real.pi * Complex.I * (w : ℂ)) := by
  rw [Real.fourier_eq', laplaceTransform_def]
  congr 1; ext u
  rw [smul_eq_mul, mul_comm, RCLike.inner_apply, conj_trivial]
  congr 2
  push_cast; ring

/-- The bilateral Laplace transform is injective on `ExpSchwartzReal`: if
`∀ s : ℂ, laplaceTransform f s = 0`, then `f = 0`. -/
theorem eq_zero_of_laplaceTransform_eq_zero {f : ExpSchwartzReal}
    (hf : ∀ s : ℂ, laplaceTransform f s = 0) : f = 0 := by
  have hf_int : Integrable (⇑f : ℝ → ℂ) volume := by
    have h0 := integrable_mul_exp_neg f 0
    simpa [zero_mul, neg_zero, Complex.exp_zero, mul_one] using h0
  have hF_zero : 𝓕 (⇑f : ℝ → ℂ) = 0 := by
    ext w
    rw [fourier_eq_laplaceTransform, hf]
    rfl
  have hF_int : Integrable (𝓕 (⇑f : ℝ → ℂ)) volume := by
    rw [hF_zero]; exact integrable_zero _ _ _
  have hinv : 𝓕⁻ (𝓕 (⇑f : ℝ → ℂ)) = (⇑f : ℝ → ℂ) :=
    f.continuous.fourierInv_fourier_eq hf_int hF_int
  have hzero_inv : 𝓕⁻ (0 : ℝ → ℂ) = 0 := by
    ext x
    change VectorFourier.fourierIntegral Real.fourierChar volume (-innerₗ ℝ) (0 : ℝ → ℂ) x = 0
    simp only [VectorFourier.fourierIntegral, Pi.zero_apply, smul_zero, integral_zero]
  rw [hF_zero, hzero_inv] at hinv
  exact DFunLike.ext _ _ fun u ↦ (congr_fun hinv u).symm

/-- Injectivity of `laplaceTransform` on `ExpSchwartzReal`. -/
theorem laplaceTransform_injective :
    Function.Injective (fun (f : ExpSchwartzReal) (s : ℂ) ↦ laplaceTransform f s) := by
  intro f₁ f₂ h
  have hsub : ∀ s : ℂ, laplaceTransform (f₁ - f₂) s = 0 := fun s ↦ by
    rw [laplaceTransform_def]
    have hfun : (fun u : ℝ ↦ (f₁ - f₂) u * Complex.exp (-s * (u : ℂ))) =
        fun u : ℝ ↦ f₁ u * Complex.exp (-s * (u : ℂ)) - f₂ u * Complex.exp (-s * (u : ℂ)) := by
      ext u; simp only [coe_sub, Pi.sub_apply, sub_mul]
    have hs : laplaceTransform f₁ s = laplaceTransform f₂ s := congr_fun h s
    rw [hfun, integral_sub (integrable_mul_exp_neg f₁ s) (integrable_mul_exp_neg f₂ s),
      ← laplaceTransform_def, ← laplaceTransform_def, hs, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_laplaceTransform_eq_zero hsub)

end ExpSchwartzReal

/-! ### 2. Multiplicative Mellin transform on $\mathcal{S}_E(G)$ -/

section GroupMellinSection

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

namespace ExpSchwartzModulated

open _root_.PeriodicSchauder.Monogenic.ExpSchwartzModulated

omit [SecondCountableTopology G] in
private lemma logNorm_mul_expSection (M : ModulatedLCA G) (k₀ : M.normOne) (u : ℝ) :
    M.logNorm ((k₀ : G) * M.expSection u) = u := by
  rw [M.logNorm_mul, M.logNorm_coe k₀, zero_add, M.logNorm_expSection]

private lemma circle_coe_mul_star (z : Circle) : (z : ℂ) * star (z : ℂ) = 1 := by
  rw [Complex.star_def, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel,
    Circle.coe_one]

private lemma conj_I_mul_ofReal (r : ℝ) :
    starRingEnd ℂ (Complex.I * (r : ℂ)) = -Complex.I * (r : ℂ) := by
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]

omit [SecondCountableTopology G] in
/-- Pointwise rapid-decay domination of the group Mellin integrand on `M.normOne × ℝ`. -/
private lemma norm_groupMellin_integrand_le (M : ModulatedLCA G) (χ : PontryaginDual G)
    (φ : ExpSchwartzModulated M) (s : ℂ) (k₀ : M.normOne) (u : ℝ) :
    ‖φ ((k₀ : G) * M.expSection u) * star (χ ((k₀ : G) * M.expSection u) : ℂ) *
        Complex.exp (s * (M.logNorm ((k₀ : G) * M.expSection u) : ℂ))‖ ≤
      expSeminorm M (Nat.ceil |s.re| + 1) 0 φ * Real.exp (-|u|) := by
  let k : ℕ := Nat.ceil |s.re| + 1
  simp only [norm_mul, norm_star, Circle.norm_coe, mul_one, Complex.norm_exp,
    logNorm_mul_expSection]
  have hre : (s * (u : ℂ)).re = s.re * u := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [hre]
  have hraw := norm_iteratedDeriv_le_exp_neg k 0 φ k₀ u
  simp only [iteratedDeriv_zero, slice_apply] at hraw
  have hk_ge : |s.re| + 1 ≤ (k : ℝ) := by
    have hc : |s.re| ≤ (Nat.ceil |s.re| : ℝ) := Nat.le_ceil _
    dsimp only [k]; push_cast; linarith
  have hexp_le : -((k : ℝ) * |u|) + s.re * u ≤ -|u| := by
    have h1 : s.re * u ≤ |s.re| * |u| := by
      calc s.re * u ≤ |s.re * u| := le_abs_self _
        _ = |s.re| * |u| := abs_mul _ _
    have h2 : (|s.re| + 1) * |u| ≤ (k : ℝ) * |u| :=
      mul_le_mul_of_nonneg_right hk_ge (abs_nonneg u)
    linarith
  calc ‖φ ((k₀ : G) * M.expSection u)‖ * Real.exp (s.re * u)
      ≤ (expSeminorm M k 0 φ * Real.exp (-((k : ℝ) * |u|))) * Real.exp (s.re * u) :=
        mul_le_mul_of_nonneg_right hraw (Real.exp_pos _).le
    _ = expSeminorm M k 0 φ * Real.exp (-((k : ℝ) * |u|) + s.re * u) := by
        rw [mul_assoc, ← Real.exp_add]
    _ ≤ expSeminorm M k 0 φ * Real.exp (-|u|) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (apply_nonneg _ _)

section WithBorel

variable [MeasurableSpace G] [BorelSpace G]

omit [SecondCountableTopology G] in
/-- Integrability of `g ↦ φ g * star (χ g) * exp (s * log |g|_G)` against `M.haarMeasure` for
every `φ : ExpSchwartzModulated M`, unitary character `χ`, and complex parameter `s : ℂ`. -/
theorem integrable_groupMellin_integrand (M : ModulatedLCA G) (χ : PontryaginDual G)
    (φ : ExpSchwartzModulated M) (s : ℂ) :
    Integrable (fun g : G ↦ φ g * star (χ g : ℂ) * Complex.exp (s * (M.logNorm g : ℂ)))
      M.haarMeasure := by
  rw [M.integrable_haarMeasure_iff]
  let μ₁ : Measure M.normOne := TauCeti.haarProb M.normOne
  let k : ℕ := Nat.ceil |s.re| + 1
  let b : M.normOne × ℝ → ℝ := fun p ↦ expSeminorm M k 0 φ * Real.exp (-|p.2|)
  have hb_int : Integrable b (μ₁.prod (volume : Measure ℝ)) := by
    refine Integrable.const_mul ?_ (expSeminorm M k 0 φ)
    exact (_root_.PeriodicSchauder.Monogenic.integrable_exp_neg_abs.comp_snd (μ := μ₁)).congr
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  refine hb_int.mono' ?_ (Filter.Eventually.of_forall fun ⟨k₀, u⟩ ↦ ?_)
  · have hcont : Continuous (fun g : G ↦
        φ g * star (χ g : ℂ) * Complex.exp (s * (M.logNorm g : ℂ))) :=
      (φ.continuous.mul (continuous_star.comp (continuous_subtype_val.comp χ.continuous))).mul
        (Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp M.continuous_logNorm)))
    exact (hcont.comp M.prodRealEquiv.symm.continuous).aestronglyMeasurable
  · exact norm_groupMellin_integrand_le M χ φ s k₀ u

/-- The **multiplicative Mellin transform** on $\mathcal{S}_E(G)$ associated with a unitary
character $\chi \in \widehat{G}$:
$(\mathcal{M}_\chi \varphi)(s) = \int_G \varphi(g)\,\overline{\chi(g)}\,|g|_G^s\,d\mu_G(g)$. -/
noncomputable def groupMellin (M : ModulatedLCA G) (χ : PontryaginDual G)
    (φ : ExpSchwartzModulated M) (s : ℂ) : ℂ :=
  ∫ g : G, φ g * star (χ g : ℂ) * Complex.exp (s * (M.logNorm g : ℂ)) ∂M.haarMeasure

omit [SecondCountableTopology G] in
/-- Definitional integral formula for `groupMellin`. -/
theorem groupMellin_def (M : ModulatedLCA G) (χ : PontryaginDual G)
    (φ : ExpSchwartzModulated M) (s : ℂ) :
    groupMellin M χ φ s =
      ∫ g : G, φ g * star (χ g : ℂ) * Complex.exp (s * (M.logNorm g : ℂ)) ∂M.haarMeasure := by
  rfl

/-- Evaluation of `groupMellin M χ · s` as a continuous linear functional on
`ExpSchwartzModulated M` for every `s : ℂ`. -/
noncomputable def groupMellinCLM (M : ModulatedLCA G) (χ : PontryaginDual G) (s : ℂ) :
    StrongDual ℂ (ExpSchwartzModulated M) :=
  let toLin : ExpSchwartzModulated M →ₗ[ℂ] ℂ :=
    { toFun := fun φ ↦ groupMellin M χ φ s
      map_add' := fun φ₁ φ₂ ↦ by
        simp only [groupMellin_def, coe_add, Pi.add_apply, add_mul]
        exact integral_add (integrable_groupMellin_integrand M χ φ₁ s)
          (integrable_groupMellin_integrand M χ φ₂ s)
      map_smul' := fun c φ ↦ by
        simp only [groupMellin_def, coe_smul, RingHom.id_apply, smul_eq_mul, mul_assoc]
        exact integral_const_mul c _ }
  { toLinearMap := toLin
    cont := withSeminorms.continuous_of_isBounded (norm_withSeminorms ℂ ℂ) toLin fun _ ↦ by
      let k : ℕ := Nat.ceil |s.re| + 1
      set C : ℝ := ∫ u : ℝ, Real.exp (-|u|)
      have hC_nn : 0 ≤ C := integral_nonneg fun _ ↦ (Real.exp_pos _).le
      refine ⟨{k}, ⟨C, hC_nn⟩, fun φ ↦ ?_⟩
      simp only [Seminorm.comp_apply, coe_normSeminorm, Finset.sup_singleton]
      change ‖groupMellin M χ φ s‖ ≤ C * seminorm M k φ
      rw [groupMellin_def]
      let μ₁ : Measure M.normOne := TauCeti.haarProb M.normOne
      have hprod_int := (M.integrable_haarMeasure_iff _).mp
        (integrable_groupMellin_integrand M χ φ s)
      rw [M.integral_haarMeasure_eq hprod_int]
      have hbound_k : ∀ k₀ : M.normOne,
          ‖∫ u : ℝ, φ ((k₀ : G) * M.expSection u) * star (χ ((k₀ : G) * M.expSection u) : ℂ) *
              Complex.exp (s * (M.logNorm ((k₀ : G) * M.expSection u) : ℂ))‖ ≤
            C * expSeminorm M k 0 φ := fun k₀ ↦ by
        calc ‖∫ u : ℝ, φ ((k₀ : G) * M.expSection u) * star (χ ((k₀ : G) * M.expSection u) : ℂ) *
                Complex.exp (s * (M.logNorm ((k₀ : G) * M.expSection u) : ℂ))‖
            ≤ ∫ u : ℝ, ‖φ ((k₀ : G) * M.expSection u) * star (χ ((k₀ : G) * M.expSection u) : ℂ) *
                Complex.exp (s * (M.logNorm ((k₀ : G) * M.expSection u) : ℂ))‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ u : ℝ, expSeminorm M k 0 φ * Real.exp (-|u|) :=
              integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
                (_root_.PeriodicSchauder.Monogenic.integrable_exp_neg_abs.const_mul
                  (expSeminorm M k 0 φ))
                (Filter.Eventually.of_forall fun u ↦ norm_groupMellin_integrand_le M χ φ s k₀ u)
          _ = C * expSeminorm M k 0 φ := by rw [integral_const_mul]; ring
      calc ‖∫ k₀ : M.normOne, (∫ u : ℝ, φ ((k₀ : G) * M.expSection u) *
              star (χ ((k₀ : G) * M.expSection u) : ℂ) *
              Complex.exp (s * (M.logNorm ((k₀ : G) * M.expSection u) : ℂ))) ∂μ₁‖
          ≤ ∫ k₀ : M.normOne, ‖∫ u : ℝ, φ ((k₀ : G) * M.expSection u) *
              star (χ ((k₀ : G) * M.expSection u) : ℂ) *
              Complex.exp (s * (M.logNorm ((k₀ : G) * M.expSection u) : ℂ))‖ ∂μ₁ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _ : M.normOne, C * expSeminorm M k 0 φ ∂μ₁ :=
            integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
              (integrable_const _) (Filter.Eventually.of_forall hbound_k)
        _ = C * expSeminorm M k 0 φ := by rw [integral_const, probReal_univ, one_smul]
        _ ≤ C * seminorm M k φ :=
            mul_le_mul_of_nonneg_left (expSeminorm_le_seminorm le_rfl (Nat.zero_le k) φ) hC_nn }

omit [SecondCountableTopology G] in
/-- Application of `groupMellinCLM` evaluates `groupMellin`. -/
@[simp, grind =]
theorem groupMellinCLM_apply (M : ModulatedLCA G) (χ : PontryaginDual G) (s : ℂ)
    (φ : ExpSchwartzModulated M) :
    groupMellinCLM M χ s φ = groupMellin M χ φ s := by
  rfl

/-- Invariance of the multiplicative Mellin transform under the compact isotypic projection:
`groupMellin M χ (isotypicProjCLM M χ φ) s = groupMellin M χ φ s`. -/
theorem groupMellin_comp_isotypicProjCLM (M : ModulatedLCA G) (χ : PontryaginDual G)
    (φ : ExpSchwartzModulated M) (s : ℂ) :
    groupMellin M χ (isotypicProjCLM M χ φ) s = groupMellin M χ φ s := by
  let μ₁ : Measure M.normOne := TauCeti.haarProb M.normOne
  rw [groupMellin_def, groupMellin_def]
  have hprod_left := (M.integrable_haarMeasure_iff _).mp
    (integrable_groupMellin_integrand M χ (isotypicProjCLM M χ φ) s)
  have hprod_right := (M.integrable_haarMeasure_iff _).mp
    (integrable_groupMellin_integrand M χ φ s)
  rw [M.integral_haarMeasure_eq hprod_left, M.integral_haarMeasure_eq hprod_right]
  -- Step 1: Simplify the left-hand side using χ|_{G₁}-homogeneity of the isotypic projection.
  have hleft : (∫ k : M.normOne, (∫ u : ℝ,
        (isotypicProjCLM M χ φ) ((k : G) * M.expSection u) *
          star (χ ((k : G) * M.expSection u) : ℂ) *
          Complex.exp (s * (M.logNorm ((k : G) * M.expSection u) : ℂ))) ∂μ₁) =
      ∫ u : ℝ, (∫ h : M.normOne, (star (χ (h : G) : ℂ)) * φ ((h : G) * M.expSection u) ∂μ₁) *
        (star (χ (M.expSection u) : ℂ) * Complex.exp (s * (u : ℂ))) := by
    have hpt : ∀ k : M.normOne, (∫ u : ℝ,
          (isotypicProjCLM M χ φ) ((k : G) * M.expSection u) *
            star (χ ((k : G) * M.expSection u) : ℂ) *
            Complex.exp (s * (M.logNorm ((k : G) * M.expSection u) : ℂ))) =
        ∫ u : ℝ, (∫ h : M.normOne, (star (χ (h : G) : ℂ)) * φ ((h : G) * M.expSection u) ∂μ₁) *
          (star (χ (M.expSection u) : ℂ) * Complex.exp (s * (u : ℂ))) := fun k ↦ by
      congr 1; ext u
      rw [logNorm_mul_expSection M k u, isotypicProjCLM_mem_isotypicSubspace χ φ k (M.expSection u),
        map_mul, Circle.coe_mul, star_mul']
      calc ((χ (k : G) : ℂ) * (isotypicProjCLM M χ φ) (M.expSection u)) *
              (star (χ (k : G) : ℂ) * star (χ (M.expSection u) : ℂ)) *
              Complex.exp (s * (u : ℂ))
          = ((χ (k : G) : ℂ) * star (χ (k : G) : ℂ)) *
              ((isotypicProjCLM M χ φ) (M.expSection u) *
                (star (χ (M.expSection u) : ℂ) * Complex.exp (s * (u : ℂ)))) := by ring
        _ = (isotypicProjCLM M χ φ) (M.expSection u) *
              (star (χ (M.expSection u) : ℂ) * Complex.exp (s * (u : ℂ))) := by
            rw [circle_coe_mul_star, one_mul]
    simp_rw [hpt]
    rw [integral_const, probReal_univ, one_smul]
  -- Step 2: Apply Fubini's theorem on G₁ × ℝ to match the right-hand side.
  have hright : (∫ k : M.normOne, (∫ u : ℝ,
        φ ((k : G) * M.expSection u) * star (χ ((k : G) * M.expSection u) : ℂ) *
          Complex.exp (s * (M.logNorm ((k : G) * M.expSection u) : ℂ))) ∂μ₁) =
      ∫ u : ℝ, (∫ h : M.normOne, (star (χ (h : G) : ℂ)) * φ ((h : G) * M.expSection u) ∂μ₁) *
        (star (χ (M.expSection u) : ℂ) * Complex.exp (s * (u : ℂ))) := by
    have hrew : (fun p : M.normOne × ℝ ↦
          φ ((p.1 : G) * M.expSection p.2) * star (χ ((p.1 : G) * M.expSection p.2) : ℂ) *
            Complex.exp (s * (M.logNorm ((p.1 : G) * M.expSection p.2) : ℂ))) =
        fun p : M.normOne × ℝ ↦
          ((star (χ (p.1 : G) : ℂ)) * φ ((p.1 : G) * M.expSection p.2)) *
            (star (χ (M.expSection p.2) : ℂ) * Complex.exp (s * (p.2 : ℂ))) := by
      ext ⟨k, u⟩
      dsimp only
      have hmul : (χ ((k : G) * M.expSection u) : ℂ) =
          (χ (k : G) : ℂ) * (χ (M.expSection u) : ℂ) := by
        rw [map_mul, Circle.coe_mul]
      rw [logNorm_mul_expSection M k u, hmul, star_mul']
      ring
    have hprod2 : Integrable (fun p : M.normOne × ℝ ↦
          ((star (χ (p.1 : G) : ℂ)) * φ ((p.1 : G) * M.expSection p.2)) *
            (star (χ (M.expSection p.2) : ℂ) * Complex.exp (s * (p.2 : ℂ))))
        (μ₁.prod (volume : Measure ℝ)) := by
      rw [← hrew]; exact hprod_right
    calc (∫ k : M.normOne, (∫ u : ℝ,
            φ ((k : G) * M.expSection u) * star (χ ((k : G) * M.expSection u) : ℂ) *
              Complex.exp (s * (M.logNorm ((k : G) * M.expSection u) : ℂ))) ∂μ₁)
        = ∫ p : M.normOne × ℝ,
            φ ((p.1 : G) * M.expSection p.2) * star (χ ((p.1 : G) * M.expSection p.2) : ℂ) *
              Complex.exp (s * (M.logNorm ((p.1 : G) * M.expSection p.2) : ℂ))
            ∂(μ₁.prod (volume : Measure ℝ)) := (integral_prod _ hprod_right).symm
      _ = ∫ p : M.normOne × ℝ,
            ((star (χ (p.1 : G) : ℂ)) * φ ((p.1 : G) * M.expSection p.2)) *
              (star (χ (M.expSection p.2) : ℂ) * Complex.exp (s * (p.2 : ℂ)))
            ∂(μ₁.prod (volume : Measure ℝ)) := by rw [hrew]
      _ = ∫ u : ℝ, ∫ h : M.normOne,
            ((star (χ (h : G) : ℂ)) * φ ((h : G) * M.expSection u)) *
              (star (χ (M.expSection u) : ℂ) * Complex.exp (s * (u : ℂ))) ∂μ₁ :=
          integral_prod_symm _ hprod2
      _ = ∫ u : ℝ, (∫ h : M.normOne, (star (χ (h : G) : ℂ)) * φ ((h : G) * M.expSection u) ∂μ₁) *
            (star (χ (M.expSection u) : ℂ) * Complex.exp (s * (u : ℂ))) := by
          congr 1; ext u; exact integral_mul_const _ _
  exact hleft.trans hright.symm

omit [SecondCountableTopology G] in
/-- **Difference-operator multiplier identity**: for any $\gamma \in G$ and $s \in \mathbb{C}$,
$\mathcal{M}_\chi(\varphi - T_\gamma \varphi)(s) = (1 - \chi(\gamma)|\gamma|_G^{-s})
\mathcal{M}_\chi(\varphi)(s)$. -/
theorem groupMellin_diffOpCLM (M : ModulatedLCA G) (γ : G) (χ : PontryaginDual G)
    (φ : ExpSchwartzModulated M) (s : ℂ) :
    groupMellin M χ (diffOpCLM (M := M) γ φ) s =
      (1 - (χ γ : ℂ) * Complex.exp (-s * (M.logNorm γ : ℂ))) * groupMellin M χ φ s := by
  rw [groupMellin_def, groupMellin_def]
  -- Step 1: Split the difference operator integrand by linearity of the Haar integral.
  have hfun : (fun g : G ↦
        (diffOpCLM (M := M) γ φ) g * star (χ g : ℂ) * Complex.exp (s * (M.logNorm g : ℂ))) =
      fun g : G ↦
        φ g * star (χ g : ℂ) * Complex.exp (s * (M.logNorm g : ℂ)) -
        (translateCLM (M := M) γ φ) g * star (χ g : ℂ) * Complex.exp (s * (M.logNorm g : ℂ)) := by
    ext g; simp only [diffOpCLM_apply, translateCLM_apply, sub_mul]
  rw [hfun, integral_sub (integrable_groupMellin_integrand M χ φ s)
    (integrable_groupMellin_integrand M χ (translateCLM (M := M) γ φ) s)]
  -- Step 2: Shift by γ using left invariance of M.haarMeasure.
  have hshift : (∫ g : G,
        (translateCLM (M := M) γ φ) g * star (χ g : ℂ) * Complex.exp (s * (M.logNorm g : ℂ))
          ∂M.haarMeasure) =
      (χ γ : ℂ) * Complex.exp (-s * (M.logNorm γ : ℂ)) *
        ∫ g : G, φ g * star (χ g : ℂ) * Complex.exp (s * (M.logNorm g : ℂ)) ∂M.haarMeasure := by
    let F : G → ℂ := fun h ↦
      φ h * star (χ (γ⁻¹ * h) : ℂ) * Complex.exp (s * (M.logNorm (γ⁻¹ * h) : ℂ))
    have hF_shift : (fun g : G ↦ F (γ * g)) = fun g : G ↦
        (translateCLM (M := M) γ φ) g * star (χ g : ℂ) * Complex.exp (s * (M.logNorm g : ℂ)) := by
      ext g
      dsimp only [F]
      rw [inv_mul_cancel_left, translateCLM_apply]
    have hF_fact : F = fun h : G ↦
        ((χ γ : ℂ) * Complex.exp (-s * (M.logNorm γ : ℂ))) *
          (φ h * star (χ h : ℂ) * Complex.exp (s * (M.logNorm h : ℂ))) := by
      ext h
      dsimp only [F]
      rw [map_mul, map_inv, Circle.coe_mul, Circle.coe_inv_eq_conj, star_mul',
        ← Complex.star_def, star_star, M.logNorm_mul, M.logNorm_inv, Complex.ofReal_add,
        Complex.ofReal_neg, mul_add, Complex.exp_add]
      have hneg : s * -(M.logNorm γ : ℂ) = -s * (M.logNorm γ : ℂ) := by ring
      rw [hneg]; ring
    rw [← hF_shift, integral_mul_left_eq_self F γ, hF_fact, integral_const_mul]
  rw [hshift]; ring

end WithBorel

/-- The discrete roots $s_{\chi, m} = i t_0(\chi) - 2\pi i m / \log|\gamma|_G$ ($m \in \mathbb{Z}$)
of the difference multiplier $1 - \chi(\gamma)|\gamma|_G^{-s}$. -/
noncomputable def mellinPole (M : ModulatedLCA G) (γ : G) (χ : PontryaginDual G) (m : ℤ) : ℂ :=
  Complex.I * (M.phaseParam γ χ : ℂ) -
    2 * Real.pi * Complex.I * (m : ℂ) / (M.logNorm γ : ℂ)

omit [SecondCountableTopology G] in
/-- Definitional formula for `mellinPole`. -/
theorem mellinPole_def (M : ModulatedLCA G) (γ : G) (χ : PontryaginDual G) (m : ℤ) :
    mellinPole M γ χ m =
      Complex.I * (M.phaseParam γ χ : ℂ) -
        2 * Real.pi * Complex.I * (m : ℂ) / (M.logNorm γ : ℂ) := by
  rfl

omit [SecondCountableTopology G] in
/-- Exact zero-locus characterization of the multiplier $1 - \chi(\gamma)|\gamma|_G^{-s}$ when
$\log|\gamma|_G \neq 0$. -/
theorem multiplier_eq_zero_iff (M : ModulatedLCA G) {γ : G} (hγ : M.logNorm γ ≠ 0)
    (χ : PontryaginDual G) (s : ℂ) :
    1 - (χ γ : ℂ) * Complex.exp (-s * (M.logNorm γ : ℂ)) = 0 ↔
      ∃ m : ℤ, s = mellinPole M γ χ m := by
  have hlog_ne : (M.logNorm γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ
  have hphase : (χ γ : ℂ) =
      Complex.exp (Complex.I * ((M.phaseParam γ χ * M.logNorm γ : ℝ) : ℂ)) := by
    have h := congr_arg (Subtype.val : Circle → ℂ) (M.circle_exp_phaseParam_mul_logNorm hγ χ)
    rw [Circle.coe_exp, mul_comm] at h
    exact h.symm
  rw [sub_eq_zero, eq_comm, hphase, ← Complex.exp_add, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    rw [mellinPole_def]
    have hmul : s * (M.logNorm γ : ℂ) =
        Complex.I * (M.phaseParam γ χ : ℂ) * (M.logNorm γ : ℂ) -
          (m : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast at hm
      linear_combination -hm
    apply mul_right_cancel₀ hlog_ne
    rw [hmul]
    field_simp [hlog_ne]
  · rintro ⟨m, rfl⟩
    refine ⟨m, ?_⟩
    rw [mellinPole_def]
    push_cast
    field_simp [hlog_ne]
    ring

section PoleAndInjectivity

variable [MeasurableSpace G] [BorelSpace G]

omit [SecondCountableTopology G] in
/-- At each pole $s_{\chi, m}$, the multiplicative Mellin transform coincides identically with
the character integration functional `charFunctionalCLM M (M.fiberCharacter γ χ m)`. -/
theorem groupMellin_mellinPole_eq_charFunctionalCLM (M : ModulatedLCA G) (γ : G)
    (χ : PontryaginDual G) (m : ℤ) (φ : ExpSchwartzModulated M) :
    groupMellin M χ φ (mellinPole M γ χ m) =
      charFunctionalCLM M (M.fiberCharacter γ χ m) φ := by
  rw [groupMellin_def, charFunctionalCLM_apply]
  congr 1; ext g
  rw [M.fiberCharacter_apply, star_mul', Complex.star_def, ← Complex.exp_conj]
  have hconj : starRingEnd ℂ (Complex.I *
        (((2 * Real.pi * (m : ℝ) / M.logNorm γ - M.phaseParam γ χ) * M.logNorm g : ℝ) : ℂ)) =
      mellinPole M γ χ m * (M.logNorm g : ℂ) := by
    rw [conj_I_mul_ofReal, mellinPole_def]
    push_cast; ring
  rw [hconj, ← Complex.star_def, mul_assoc]

omit [SecondCountableTopology G] in
/-- On the isotypic subspace $H^0(\chi|_{G_1}, \mathcal{S}_E(G))$, `groupMellin M χ` reduces to
the bilateral Laplace transform on `ExpSchwartzReal` via `isotypicEquivReal`. -/
theorem groupMellin_eq_laplaceTransform (M : ModulatedLCA G) (χ : PontryaginDual G)
    (ψ : isotypicSubspace M χ) (s : ℂ) :
    groupMellin M χ ψ.1 s =
      _root_.PeriodicSchauder.Monogenic.ExpSchwartzReal.laplaceTransform (isotypicEquivReal M χ ψ)
        (Complex.I * (SmoothPeriodicModulated.sectionPhaseParam M χ : ℂ) - s) := by
  rw [groupMellin_def, _root_.PeriodicSchauder.Monogenic.ExpSchwartzReal.laplaceTransform_def]
  have hprod_int := (M.integrable_haarMeasure_iff _).mp
    (integrable_groupMellin_integrand M χ ψ.1 s)
  rw [M.integral_haarMeasure_eq hprod_int]
  have hpt : ∀ k : M.normOne, (∫ u : ℝ,
        ψ.1 ((k : G) * M.expSection u) * star (χ ((k : G) * M.expSection u) : ℂ) *
          Complex.exp (s * (M.logNorm ((k : G) * M.expSection u) : ℂ))) =
      ∫ u : ℝ, (isotypicEquivReal M χ ψ) u *
        Complex.exp (-(Complex.I * (SmoothPeriodicModulated.sectionPhaseParam M χ : ℂ) - s) *
          (u : ℂ)) := fun k ↦ by
    congr 1; ext u
    rw [logNorm_mul_expSection M k u, ψ.2 k (M.expSection u), map_mul, Circle.coe_mul, star_mul',
      SmoothPeriodicModulated.chi_expSection_eq, Complex.star_def, ← Complex.exp_conj]
    have hconj : starRingEnd ℂ (Complex.I *
          ((SmoothPeriodicModulated.sectionPhaseParam M χ * u : ℝ) : ℂ)) =
        -Complex.I * (SmoothPeriodicModulated.sectionPhaseParam M χ : ℂ) * (u : ℂ) := by
      rw [conj_I_mul_ofReal]
      push_cast; ring
    rw [hconj, ← Complex.star_def, isotypicEquivReal_apply]
    calc ((χ (k : G) : ℂ) * ψ.1 (M.expSection u)) *
            (star (χ (k : G) : ℂ) *
              Complex.exp (-Complex.I * (SmoothPeriodicModulated.sectionPhaseParam M χ : ℂ) *
                (u : ℂ))) * Complex.exp (s * (u : ℂ))
        = ((χ (k : G) : ℂ) * star (χ (k : G) : ℂ)) *
            (ψ.1 (M.expSection u) *
              (Complex.exp (-Complex.I * (SmoothPeriodicModulated.sectionPhaseParam M χ : ℂ) *
                (u : ℂ)) * Complex.exp (s * (u : ℂ)))) := by ring
      _ = ψ.1 (M.expSection u) *
            Complex.exp (-(Complex.I * (SmoothPeriodicModulated.sectionPhaseParam M χ : ℂ) - s) *
              (u : ℂ)) := by
          rw [circle_coe_mul_star, one_mul, ← Complex.exp_add]
          congr 2; ring
  simp_rw [hpt]
  rw [integral_const, probReal_univ, one_smul]

omit [SecondCountableTopology G] in
/-- **Injectivity of the multiplicative Mellin transform on $H^0(\chi|_{G_1}, \mathcal{S}_E(G))$**:
if two $\chi|_{G_1}$-homogeneous functions in $\mathcal{S}_E(G)$ have the same Mellin transform
everywhere on $\mathbb{C}$, then they are equal. -/
theorem groupMellin_injective_on_isotypic (M : ModulatedLCA G) (χ : PontryaginDual G) :
    Function.Injective (fun (ψ : isotypicSubspace M χ) (s : ℂ) ↦ groupMellin M χ ψ.1 s) := by
  intro ψ₁ ψ₂ h
  apply (isotypicEquivReal M χ).injective
  apply ExpSchwartzReal.laplaceTransform_injective
  ext w
  have hs : groupMellin M χ ψ₁.1
      (Complex.I * (SmoothPeriodicModulated.sectionPhaseParam M χ : ℂ) - w) =
    groupMellin M χ ψ₂.1
      (Complex.I * (SmoothPeriodicModulated.sectionPhaseParam M χ : ℂ) - w) :=
    congr_fun h (Complex.I * (SmoothPeriodicModulated.sectionPhaseParam M χ : ℂ) - w)
  rw [groupMellin_eq_laplaceTransform, groupMellin_eq_laplaceTransform] at hs
  have heq : Complex.I * (SmoothPeriodicModulated.sectionPhaseParam M χ : ℂ) -
      (Complex.I * (SmoothPeriodicModulated.sectionPhaseParam M χ : ℂ) - w) = w := by ring
  simpa only [heq] using hs

end PoleAndInjectivity

end ExpSchwartzModulated

end GroupMellinSection

end PaperLib.PeriodicSchauder.Monogenic
