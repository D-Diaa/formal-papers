/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.AdelicTheta.Sec2_2_4P2.PolarHyperplanes
public import PaperLib.NumberTheory.AdelicTheta.Sec2_2_4P2.ThetaCompatibility

/-!
# Global Adelic Theta Functions and Directional Derivatives (Section 2.2.4, Part 2)

For a number field $F$, this module assembles the theory of directional derivatives of global
adelic theta functions and global polar hyperplanes along continuous one-parameter subgroups
$\gamma : \mathbb{R}_{>0} \to \mathbb{A}_F^\times$:

1. **One-parameter subgroups of $\mathbb{A}_F^\times$**
   (`PaperLib.NumberTheory.AdelicTheta.Sec2_2_4P2.OneParamSubgroup`):
   Every continuous homomorphism $\gamma : \mathbb{R}_{>0} \to \mathbb{A}_F^\times$ is trivial at
   every finite place, is smooth on $(0, \infty)$ in the Minkowski mixed space with canonical Lie
   generator $a_\gamma = \gamma_\infty'(1)$, and satisfies $|\gamma(t)|_F = t^{c(\gamma)}$ for an
   explicit real exponent $c(\gamma) = \mathrm{normExponent}(\gamma)$.
2. **Global adelic Schwartz--Bruhat calculus**
   (`PaperLib.NumberTheory.AdelicTheta.Sec2_2_4P2.SchwartzBruhat`):
   Defines $\mathcal{S}(\mathbb{A}_F)$ as the $\mathbb{C}$-linear span of pure tensors
   $f_\infty \otimes f_f$, develops idelic multiplicative translation, the archimedean Euler
   directional derivative, and the global directional derivative endomorphism
   $\partial_\gamma : \mathcal{S}(\mathbb{A}_F) \to \mathcal{S}(\mathbb{A}_F)$ (Lemma 2.2.4.1).
3. **Global Tamagawa measure and adelic Fourier transform**
   (`PaperLib.NumberTheory.AdelicTheta.Sec2_2_4P2.AdelicFourier`):
   Constructs the normalized local and finite-adele Haar measures, the global additive Tamagawa
   measure $\nu$, the standard global additive character $\psi = \psi_\mathbb{Q} \circ \mathrm{Tr}$,
   and the adelic Fourier transform $\widehat{f}$ with idelic scaling and infinite-times-finite
   factorization.
4. **Fractional-ideal lattice tail decay**
   (`PaperLib.NumberTheory.AdelicTheta.Sec2_2_4P2.LatticeTailDecay`):
   Establishes common integral denominators and bounding fractional-ideal lattices for compact
   subsets of $\mathbb{A}_{F,f}$, discreteness and absolute convergence of
   $\sum_{\xi \in I \setminus \{0\}} \|\xi\|^{-N}$ for $N > [F : \mathbb{Q}]$ (Proposition 2.2.1.3),
   uniform archimedean rapid-decay mean-value bounds (Equations (2.2.4.15)--(2.2.4.16)), and
   uniform lattice-sum difference-quotient convergence (Equations (2.2.4.17)--(2.2.4.20)).
5. **Global adelic theta series and compatibility with directional derivatives**
   (`PaperLib.NumberTheory.AdelicTheta.Sec2_2_4P2.ThetaCompatibility`):
   Defines $\Phi_F(f)(g) = \sum_{x \in F} f(xg)$ on $\mathbb{A}_F^\times$ and $C_F$, proves
   absolute convergence and continuity (Lemma 2.2.2.1), constructs a compact fundamental lift
   $E_F^1 \subset \mathbb{A}_F^1$ of $C_F^1$, establishes uniform convergence of difference
   quotients on every compact subset of $\mathbb{A}_F^\times$ and on $\tau([a', b']) \cdot E_F^1$
   (Equations (2.2.4.21)--(2.2.4.22)), and proves the compatibility identity
   $\partial_\gamma \Phi_F(f) = \Phi_F(\partial_\gamma f)$ and continuity of
   $\partial_\gamma \Phi_F(f)$ on $C_F$ (Equation (2.2.4.7)).
6. **Global polar hyperplanes and differentiation of the adelic Fourier transform**
   (`PaperLib.NumberTheory.AdelicTheta.Sec2_2_4P2.PolarHyperplanes`):
   Defines $\mathcal{S}_0(\mathbb{A}_F) = \ker(\delta_0) \cap \ker(\delta_{\widehat{0}})$
   (Definition 2.2.4.4), establishes placewise factorization (Equation (2.2.4.32)) and dominated
   convergence under the integral sign (Equations (2.2.4.29) and (2.2.4.33)), and proves
   invariance of $\ker(\delta_0)$, $\ker(\delta_{\widehat{0}})$, and $\mathcal{S}_0(\mathbb{A}_F)$
   under $\partial_\gamma$ (Lemma 2.2.4.5(1)) together with the exact identity
   $\widehat{\partial_\gamma f}(0) = -c(\gamma) \widehat{f}(0)$ and sharpness witnesses.

## Main declarations

* `GlobalNumberFields.ideleClassTheta_dirDeriv_compat`: combined compatibility theorem
  packaging pointwise differentiability, exact operator equality
  $\partial_\gamma \Phi_F(f) = \Phi_F(\partial_\gamma f)$, and continuity of
  $\partial_\gamma \Phi_F(f)$ on $C_F$.
* `GlobalNumberFields.dirDeriv_polarHyperplanes_summary`: combined polar-hyperplane
  theorem packaging $\delta_0(\partial_\gamma f) = 0$,
  $\delta_{\widehat{0}}(\partial_\gamma f) = -c(\gamma)\delta_{\widehat{0}}(f)$, and invariance
  of $\ker(\delta_0)$, $\ker(\delta_{\widehat{0}})$, and $\mathcal{S}_0(\mathbb{A}_F)$.
* `GlobalNumberFields.polarZeroWitness`, `GlobalNumberFields.polarZeroWitness_def`,
  `GlobalNumberFields.polarZeroWitness_mem_polarZeroSubmodule`,
  `GlobalNumberFields.polarZeroWitness_ne_zero`: concrete nonzero element of
  $\mathcal{S}_0(\mathbb{A}_F)$ constructed on every number field $F$ from the global Gaussian and
  its norm-section dilates.
-/

public section

noncomputable section

open IsDedekindDomain NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped NNReal NumberField

open TauCeti.GlobalNumberFields

namespace GlobalNumberFields

section SummaryTheorems

variable (F : Type*) [Field F] [NumberField F]

/-- **Compatibility of global adelic theta functions with directional derivatives**
(Equation (2.2.4.7), Lemma 2.2.4.1, Lemma 2.2.2.1): for every continuous one-parameter subgroup
`γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F` and every `f : AdelicSchwartz F`, the idele-class theta
function `ideleClassTheta F f.1` is pointwise differentiable along `γ` with derivative
`ideleClassTheta F (dirDeriv F γ f).1`, satisfies the exact operator identity
`∂_γ Φ_F(f) = Φ_F(∂_γ f)`, and has continuous directional derivative on `IdeleClassGroup (𝓞 F) F`.
-/
theorem ideleClassTheta_dirDeriv_compat (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F)
    (f : AdelicSchwartz F) :
    (∀ c : IdeleClassGroup (𝓞 F) F,
      HasDerivAt
        (fun r : ℝ ↦
          if hr : 0 < r then ideleClassTheta F f.1 (QuotientGroup.mk (γ (mkPos r hr)) * c) else 0)
        (ideleClassTheta F (dirDeriv F γ f).1 c) 1) ∧
    ideleClassDirDerivFun F γ (ideleClassTheta F f.1) =
      ideleClassTheta F (dirDeriv F γ f).1 ∧
    Continuous (ideleClassDirDerivFun F γ (ideleClassTheta F f.1)) :=
  ⟨fun c ↦ hasDerivAt_ideleClassTheta F γ f c,
   ideleClassDirDerivFun_ideleClassTheta F γ f,
   continuous_ideleClassDirDerivFun_ideleClassTheta F γ f⟩

/-- **Polar hyperplane compatibility with directional derivatives** (Definition 2.2.4.4 and
Lemma 2.2.4.5): for every continuous one-parameter subgroup `γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F`,
`dirDeriv F γ` satisfies `evalZero F (dirDeriv F γ f) = 0`,
`evalFourierZero F (dirDeriv F γ f) = -(normExponent γ : ℂ) * evalFourierZero F f`, and preserves
`kerEvalZero F`, `kerEvalFourierZero F`, and `polarZeroSubmodule F`. -/
theorem dirDeriv_polarHyperplanes_summary
    [MeasurableSpace (InfiniteAdeleRing F)] [BorelSpace (InfiniteAdeleRing F)]
    [MeasurableSpace (FiniteAdeleRing (𝓞 F) F)] [BorelSpace (FiniteAdeleRing (𝓞 F) F)]
    [MeasurableSpace (AdeleRing (𝓞 F) F)] [BorelSpace (AdeleRing (𝓞 F) F)]
    (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F) :
    (∀ f : AdelicSchwartz F, evalZero F (dirDeriv F γ f) = 0) ∧
    (∀ f : AdelicSchwartz F,
      evalFourierZero F (dirDeriv F γ f) = -(normExponent γ : ℂ) * evalFourierZero F f) ∧
    (∀ f ∈ kerEvalZero F, dirDeriv F γ f ∈ kerEvalZero F) ∧
    (∀ f ∈ kerEvalFourierZero F, dirDeriv F γ f ∈ kerEvalFourierZero F) ∧
    (∀ f ∈ polarZeroSubmodule F, dirDeriv F γ f ∈ polarZeroSubmodule F) :=
  ⟨fun f ↦ evalZero_dirDeriv F γ f,
   fun f ↦ evalFourierZero_dirDeriv F γ f,
   fun f _ ↦ dirDeriv_mem_kerEvalZero F γ f,
   fun _ hf ↦ dirDeriv_mem_kerEvalFourierZero F γ hf,
   fun _ hf ↦ dirDeriv_mem_polarZeroSubmodule F γ hf⟩

end SummaryTheorems

section NonVacuityWitness

variable (F : Type*) [Field F] [NumberField F]

/-- An explicit linear combination of the canonical global Gaussian and its norm-section dilates
at an infinite place `w`, belonging to the global polar submodule `polarZeroSubmodule F`. -/
def polarZeroWitness (w : InfinitePlace F) : AdelicSchwartz F :=
  stdGaussianAdelicSchwartz F -
    (4 : ℂ) • mulTranslate F (ideleNormSection F w (mkPos 2 (by norm_num)))
      (stdGaussianAdelicSchwartz F) +
    (3 : ℂ) • mulTranslate F (ideleNormSection F w (mkPos 3 (by norm_num)))
      (stdGaussianAdelicSchwartz F)

/-- Definitional expansion of `polarZeroWitness`. -/
theorem polarZeroWitness_def (w : InfinitePlace F) :
    polarZeroWitness F w =
      stdGaussianAdelicSchwartz F -
        (4 : ℂ) • mulTranslate F (ideleNormSection F w (mkPos 2 (by norm_num)))
          (stdGaussianAdelicSchwartz F) +
        (3 : ℂ) • mulTranslate F (ideleNormSection F w (mkPos 3 (by norm_num)))
          (stdGaussianAdelicSchwartz F) := by
  rfl

/-- `polarZeroWitness F w` lies in `polarZeroSubmodule F = ker(δ_0) ∩ ker(δ_{0̂})` for every
number field `F` and every infinite place `w`. -/
theorem polarZeroWitness_mem_polarZeroSubmodule
    [MeasurableSpace (InfiniteAdeleRing F)] [BorelSpace (InfiniteAdeleRing F)]
    [MeasurableSpace (FiniteAdeleRing (𝓞 F) F)] [BorelSpace (FiniteAdeleRing (𝓞 F) F)]
    [MeasurableSpace (AdeleRing (𝓞 F) F)] [BorelSpace (AdeleRing (𝓞 F) F)]
    (w : InfinitePlace F) :
    polarZeroWitness F w ∈ polarZeroSubmodule F := by
  rw [mem_polarZeroSubmodule_iff]
  refine ⟨?_, ?_⟩
  · rw [polarZeroWitness_def, map_add, map_sub, map_smul, map_smul, evalZero_apply, evalZero_apply,
      evalZero_apply, coe_mulTranslate, coe_mulTranslate, mul_zero, mul_zero,
      stdGaussianAdelicSchwartz_apply_zero]
    norm_num
  · rw [polarZeroWitness_def, map_add, map_sub, map_smul, map_smul, evalFourierZero_apply,
      evalFourierZero_apply, evalFourierZero_apply]
    have hmul (t : ℝ≥0ˣ) :
        adelicFourier F
            (mulTranslate F (ideleNormSection F w t) (stdGaussianAdelicSchwartz F) :
              AdeleRing (𝓞 F) F → ℂ) 0 =
          (((t : ℝ≥0) : ℝ)⁻¹ : ℂ) *
            adelicFourier F (stdGaussianAdelicSchwartz F : AdeleRing (𝓞 F) F → ℂ) 0 := by
      rw [mulTranslate_def, mulTranslateFun_def, adelicFourier_mulTranslate, mul_zero,
        ideleNorm_ideleNormSection, Complex.real_smul, Complex.ofReal_inv]
    rw [hmul, hmul, coe_mkPos, coe_mkPos]
    simp only [smul_eq_mul, Complex.ofReal_ofNat]
    ring

/-- The concrete witness `polarZeroWitness F w` is nonzero for every number field `F` and every
infinite place `w`, establishing non-vacuity of `polarZeroSubmodule F` in full generality. -/
theorem polarZeroWitness_ne_zero (w : InfinitePlace F) :
    polarZeroWitness F w ≠ 0 := by
  classical
  intro h0
  let xInf : mixedEmbedding.mixedSpace F :=
    if hw : w.IsReal then
      (Function.update 0 ⟨w, hw⟩ (1 : ℝ), 0)
    else
      (0, Function.update 0 ⟨w, InfinitePlace.not_isReal_iff_isComplex.mp hw⟩ (1 : ℂ))
  let x : AdeleRing (𝓞 F) F := ((InfiniteAdeleRing.homeomorphMixedSpace F).symm xInf, 0)
  have hx0 : (polarZeroWitness F w : AdeleRing (𝓞 F) F → ℂ) x = 0 := by
    rw [h0]
    rfl
  have hval_eval (t : ℝ≥0ˣ) :
      (mulTranslate F (ideleNormSection F w t) (stdGaussianAdelicSchwartz F) :
        AdeleRing (𝓞 F) F → ℂ) x =
        TauCeti.LFunctions.archGaussian (K := F) 1
          (mixedOneParamVal (ideleNormSection F w) t * xInf) := by
    rw [coe_mulTranslate, stdGaussianAdelicSchwartz_def, pureTensor_apply,
      TauCeti.LFunctions.archGaussianSchwartz_apply]
    have h1 : InfiniteAdeleRing.homeomorphMixedSpace F
        (((ideleNormSection F w t : AdeleRing (𝓞 F) F) * x).1) =
        mixedOneParamVal (ideleNormSection F w) t * xInf := by
      rw [AdeleRing.fst_mul, InfiniteAdeleRing.homeomorphMixedSpace_apply, map_mul,
        ← InfiniteAdeleRing.homeomorphMixedSpace_apply,
        ← InfiniteAdeleRing.homeomorphMixedSpace_apply, ← mixedOneParamVal_def]
      change mixedOneParamVal (ideleNormSection F w) t *
        InfiniteAdeleRing.homeomorphMixedSpace F
          ((InfiniteAdeleRing.homeomorphMixedSpace F).symm xInf) = _
      rw [Homeomorph.apply_symm_apply]
    have h2 : (((ideleNormSection F w t : AdeleRing (𝓞 F) F) * x).2) = 0 := by
      change (ideleNormSection F w t : AdeleRing (𝓞 F) F).2 * (0 : FiniteAdeleRing (𝓞 F) F) = 0
      exact mul_zero _
    rw [h1, h2, Set.indicator_of_mem (zero_mem _), mul_one]
  have hgauss_val (t : ℝ≥0ˣ) :
      (TauCeti.LFunctions.archGaussian (K := F) 1
        (mixedOneParamVal (ideleNormSection F w) t * xInf)).re =
        Real.exp (-Real.pi * (((t : ℝ≥0) : ℝ) ^ (2 / (w.mult : ℝ)))) := by
    rw [TauCeti.LFunctions.archGaussian_apply, Complex.ofReal_re]
    congr 1
    have hsum :
        ∑ v : InfinitePlace F,
          (1 : NumberField.mixedEmbedding.realSpace F) v *
            mixedEmbedding.normAtPlace v (mixedOneParamVal (ideleNormSection F w) t * xInf) ^ 2 =
          mixedEmbedding.normAtPlace w (mixedOneParamVal (ideleNormSection F w) t * xInf) ^ 2 := by
      rw [Finset.sum_eq_single w]
      · simp
      · intro v _ hvw
        have hv0 : mixedEmbedding.normAtPlace v
            (mixedOneParamVal (ideleNormSection F w) t * xInf) = 0 := by
          rw [map_mul]
          have hx_zero : mixedEmbedding.normAtPlace v xInf = 0 := by
            by_cases hw : w.IsReal
            · by_cases hv : v.IsReal
              · rw [mixedEmbedding.normAtPlace_apply_of_isReal hv]
                have hne : (⟨v, hv⟩ : {u : InfinitePlace F // u.IsReal}) ≠ ⟨w, hw⟩ :=
                  fun h ↦ hvw (congrArg Subtype.val h)
                simp [xInf, hw, Function.update_of_ne hne]
              · rw [mixedEmbedding.normAtPlace_apply_of_isComplex
                  (InfinitePlace.not_isReal_iff_isComplex.mp hv)]
                simp [xInf, hw]
            · by_cases hv : v.IsReal
              · rw [mixedEmbedding.normAtPlace_apply_of_isReal hv]
                simp [xInf, hw]
              · have hvc : v.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hv
                rw [mixedEmbedding.normAtPlace_apply_of_isComplex hvc]
                have hne : (⟨v, hvc⟩ : {u : InfinitePlace F // u.IsComplex}) ≠
                    ⟨w, InfinitePlace.not_isReal_iff_isComplex.mp hw⟩ :=
                  fun h ↦ hvw (congrArg Subtype.val h)
                simp [xInf, hw, Function.update_of_ne hne]
          rw [hx_zero, mul_zero]
        rw [hv0]
        ring
      · intro hw_abs
        exact absurd (Finset.mem_univ w) hw_abs
    have hxw : mixedEmbedding.normAtPlace w xInf = 1 := by
      by_cases hw : w.IsReal
      · rw [mixedEmbedding.normAtPlace_apply_of_isReal hw]
        simp [xInf, hw]
      · rw [mixedEmbedding.normAtPlace_apply_of_isComplex
          (InfinitePlace.not_isReal_iff_isComplex.mp hw)]
        simp [xInf, hw]
    have hnorm_tw : mixedEmbedding.normAtPlace w (mixedOneParamVal (ideleNormSection F w) t) ^
        w.mult = ((t : ℝ≥0) : ℝ) := by
      have hfin : IdeleGroup.toFiniteIdele (𝓞 F) F (ideleNormSection F w t) ∈
          FiniteAdeleRing.integralUnits (𝓞 F) F := by
        rw [toFiniteIdele_oneParamSubgroup_eq_one]
        exact one_mem _
      have hnorm := mixedEmbedding_norm_eq_ideleNorm (K := F) hfin
      rw [ideleNorm_ideleNormSection, ← InfiniteAdeleRing.homeomorphMixedSpace_apply,
        ← mixedOneParamVal_def, mixedEmbedding.norm_apply] at hnorm
      rw [Finset.prod_eq_single w] at hnorm
      · exact hnorm
      · intro v _ hvw
        have hv1 :
            mixedEmbedding.normAtPlace v (mixedOneParamVal (ideleNormSection F w) t) = 1 := by
          have hcoord : (ideleNormSection F w t : AdeleRing (𝓞 F) F).1 v = 1 := by
            rw [ideleNormSection_apply]
            simp only [IdeleGroup.ofCompletion, Units.coe_map]
            exact Pi.mulSingle_eq_of_ne hvw _
          by_cases hv : v.IsReal
          · rw [mixedEmbedding.normAtPlace_apply_of_isReal hv, mixedOneParamVal_def,
              InfiniteAdeleRing.homeomorphMixedSpace_apply]
            change ‖InfinitePlace.Completion.extensionEmbeddingOfIsReal hv
              ((ideleNormSection F w t : AdeleRing (𝓞 F) F).1 v)‖ = 1
            rw [hcoord, map_one, norm_one]
          · have hvc : v.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hv
            rw [mixedEmbedding.normAtPlace_apply_of_isComplex hvc, mixedOneParamVal_def,
              InfiniteAdeleRing.homeomorphMixedSpace_apply]
            change ‖InfinitePlace.Completion.extensionEmbedding v
              ((ideleNormSection F w t : AdeleRing (𝓞 F) F).1 v)‖ = 1
            rw [hcoord, map_one, norm_one]
        rw [hv1, one_pow]
      · intro hw_abs
        exact absurd (Finset.mem_univ w) hw_abs
    have htw_sq : mixedEmbedding.normAtPlace w (mixedOneParamVal (ideleNormSection F w) t) ^ 2 =
        ((t : ℝ≥0) : ℝ) ^ (2 / (w.mult : ℝ)) := by
      have hpos : 0 ≤ mixedEmbedding.normAtPlace w (mixedOneParamVal (ideleNormSection F w) t) :=
        mixedEmbedding.normAtPlace_nonneg w _
      have hm_ne : (w.mult : ℝ) ≠ 0 := by
        rcases w.isReal_or_isComplex with hr | hc
        · rw [hr.mult_eq_one]; norm_num
        · rw [hc.mult_eq_two]; norm_num
      calc
        mixedEmbedding.normAtPlace w (mixedOneParamVal (ideleNormSection F w) t) ^ 2
            = mixedEmbedding.normAtPlace w (mixedOneParamVal (ideleNormSection F w) t) ^
                ((w.mult : ℝ) * (2 / (w.mult : ℝ))) := by
              rw [mul_div_cancel₀ _ hm_ne]
              exact (Real.rpow_natCast _ 2).symm
        _ = (mixedEmbedding.normAtPlace w (mixedOneParamVal (ideleNormSection F w) t) ^
              (w.mult : ℝ)) ^ (2 / (w.mult : ℝ)) := by
              rw [Real.rpow_mul hpos]
        _ = ((t : ℝ≥0) : ℝ) ^ (2 / (w.mult : ℝ)) := by
              rw [Real.rpow_natCast, hnorm_tw]
    rw [hsum, map_mul, hxw, mul_one, htw_sq]
  have h1 : (stdGaussianAdelicSchwartz F : AdeleRing (𝓞 F) F → ℂ) x =
      (mulTranslate F (ideleNormSection F w 1) (stdGaussianAdelicSchwartz F) :
        AdeleRing (𝓞 F) F → ℂ) x := by
    rw [coe_mulTranslate, map_one, Units.val_one, one_mul]
  have hre0 : ((polarZeroWitness F w : AdeleRing (𝓞 F) F → ℂ) x).re = 0 := by
    rw [hx0, Complex.zero_re]
  rw [polarZeroWitness_def] at hre0
  change ((stdGaussianAdelicSchwartz F : AdeleRing (𝓞 F) F → ℂ) x -
      (4 : ℂ) * (mulTranslate F (ideleNormSection F w (mkPos 2 (by norm_num)))
        (stdGaussianAdelicSchwartz F) : AdeleRing (𝓞 F) F → ℂ) x +
      (3 : ℂ) * (mulTranslate F (ideleNormSection F w (mkPos 3 (by norm_num)))
        (stdGaussianAdelicSchwartz F) : AdeleRing (𝓞 F) F → ℂ) x).re = 0 at hre0
  rw [h1, hval_eval, hval_eval, hval_eval] at hre0
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    zero_mul, sub_zero, hgauss_val] at hre0
  have hpos3 : 0 < Real.exp (-Real.pi *
      (((mkPos 3 (by norm_num) : ℝ≥0) : ℝ) ^ (2 / (w.mult : ℝ)))) := Real.exp_pos _
  have hgt4 :
      4 * Real.exp (-Real.pi *
        (((mkPos 2 (by norm_num) : ℝ≥0) : ℝ) ^ (2 / (w.mult : ℝ)))) <
      Real.exp (-Real.pi *
        (((1 : ℝ≥0ˣ) : ℝ≥0) : ℝ) ^ (2 / (w.mult : ℝ))) := by
    rw [← lt_div_iff₀ (Real.exp_pos _), ← Real.exp_sub]
    have hdiff : Real.pi ≤
        -Real.pi * (((1 : ℝ≥0ˣ) : ℝ≥0) : ℝ) ^ (2 / (w.mult : ℝ)) -
          -Real.pi * (((mkPos 2 (by norm_num) : ℝ≥0) : ℝ) ^ (2 / (w.mult : ℝ))) := by
      simp only [Units.val_one, NNReal.coe_one, Real.one_rpow, coe_mkPos]
      rcases w.isReal_or_isComplex with hr | hc
      · rw [hr.mult_eq_one]
        norm_num
        linarith [Real.pi_pos]
      · rw [hc.mult_eq_two]
        norm_num
        linarith [Real.pi_pos]
    have h4lt : (4 : ℝ) < Real.exp Real.pi := by
      have h1e := Real.add_one_le_exp Real.pi
      linarith [Real.pi_gt_three]
    exact h4lt.trans_le (Real.exp_le_exp.mpr hdiff)
  linarith

end NonVacuityWitness

end GlobalNumberFields

end
