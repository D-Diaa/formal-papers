/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SymmetricFock.GeneralizedField
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.HilbertBasis

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Ladder

/-!
# Single-Mode Bosonic Squeezing Unitary and Bogoliubov Conjugation

Constructive realization of the single-mode bosonic squeezing unitary $U_s$ on the symmetric Fock
space `SymmetricFock.SymFock ℂ` via the Schrödinger–Hermite identification with $L^2(\mathbb{R})$
and real-line dilations, together with exact Bogoliubov conjugation of creation and annihilation
operators and invariance of higher number-operator domains $\mathcal{D}(\mathcal{N}^{k/2})$:

1. **Occupation basis (`SymmetricFock.oneModeBasis`)**: orthonormal Hilbert basis
   $e_n = \iota_n(1^{\otimes n})$ of `SymFock ℂ`, coordinate expansion, and exact ladder actions of
   $a(1)$ and $a^*(1)$.
2. **Hermite unitary equivalence (`SymmetricFock.oneModeHermiteEquiv`)**: unitary isomorphism
   $\Phi : \mathcal{F}_s(\mathbb{C}) \xrightarrow{\sim} L^2(\mathbb{R}, \mathbb{C})$ sending
   $e_n \mapsto \psi_n$.
3. **Dilation unitary (`SymmetricFock.dilationUnitary`)**: unitary group $(D_r f)(x) =
   \sqrt{r}\, f(r x)$ on $L^2(\mathbb{R}, \mathbb{C})$ for $r > 0$.
4. **Single-mode squeezer (`SymmetricFock.oneModeSqueezer`)**: $U_s = \Phi^{-1} D_{\lambda(s)} \Phi$
   with $\lambda(s) = \sqrt{1 + s^2} + s$, satisfying $U_0 = I$ and $U_s^{-1} = U_{-s}$.
5. **Exact Bogoliubov conjugation and domain invariance**: integration by parts on Hermite
   functions and formal adjointness yield $U_s a(1) U_s^{-1} = \sqrt{1 + s^2}\, a(1) + s\, a^*(1)$
   and $U_s a^*(1) U_s^{-1} = \sqrt{1 + s^2}\, a^*(1) + s\, a(1)$ on
   $\mathcal{D}(\mathcal{N}^{1/2})$, and
   $U_s(\mathcal{D}(\mathcal{N}^{k/2})) \subseteq \mathcal{D}(\mathcal{N}^{k/2})$ for all
   $k \in \mathbb{N}$.
-/

public section
noncomputable section

open Complex Filter MeasureTheory Submodule TauCeti Topology
open scoped ENNReal InnerProductSpace LinearPMap NNReal

namespace SymmetricFock

open PaperLib.SymmetricFock

private lemma symFock_ext {X Y : SymFock ℂ} (h : ∀ n : ℕ, X n = Y n) : X = Y :=
  lp.ext (funext h)

/-! ### 1. Occupation Basis of `SymFock ℂ` -/

section OccupationBasis

private def oneModeBasisVec (n : ℕ) : SymFock ℂ := sectorIncl n (symPow n (1 : ℂ))

private lemma orthonormal_oneModeBasisVec : Orthonormal ℂ oneModeBasisVec := by
  refine orthonormal_iff_ite.mpr fun m n ↦ ?_
  rw [oneModeBasisVec, oneModeBasisVec, inner_sectorIncl_left]
  by_cases h : m = n
  · subst h; simp [sectorIncl_apply_same, inner_self_eq_norm_sq_to_K]
  · simp [h, sectorIncl_apply_of_ne h]

private lemma orthogonal_span_oneModeBasisVec_eq_bot :
    (Submodule.span ℂ (Set.range oneModeBasisVec))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro Ψ hΨ
  refine symFock_ext fun n ↦ eq_of_inner_symPow_right fun z ↦ ?_
  have h0 : ⟪oneModeBasisVec n, Ψ⟫_ℂ = 0 :=
    hΨ (oneModeBasisVec n) (Submodule.subset_span ⟨n, rfl⟩)
  rw [oneModeBasisVec, inner_sectorIncl_left] at h0
  have h1 : ⟪Ψ n, symPow n (1 : ℂ)⟫_ℂ = 0 := by rw [← inner_conj_symm, h0, map_zero]
  have hz : symPow n z = (z ^ n) • symPow n (1 : ℂ) := by
    simpa only [smul_eq_mul, mul_one] using symPow_smul n z (1 : ℂ)
  rw [hz, inner_smul_right, h1, mul_zero]; simp

/-- Canonical occupation-number orthonormal Hilbert basis `e_n = sectorIncl n (symPow n 1)` of
the single-mode symmetric Fock space `SymFock ℂ`. -/
def oneModeBasis : HilbertBasis ℕ ℂ (SymFock ℂ) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_oneModeBasisVec
    orthogonal_span_oneModeBasisVec_eq_bot

/-- Evaluation of the occupation basis vector `oneModeBasis n`. -/
theorem oneModeBasis_apply (n : ℕ) :
    oneModeBasis n = sectorIncl n (symPow n (1 : ℂ)) := by
  rw [oneModeBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]; rfl

/-- The `0`-th occupation basis vector is the Fock vacuum. -/
@[simp, grind =] theorem oneModeBasis_zero : oneModeBasis 0 = (vacuum : SymFock ℂ) := by
  rw [oneModeBasis_apply, vacuum_def, symPow_zero_eq_const (1 : ℂ) (0 : ℂ)]

/-- Every occupation basis vector belongs to `FiniteParticleSubmodule ℂ`. -/
theorem oneModeBasis_mem_finiteParticleSubmodule (n : ℕ) :
    oneModeBasis n ∈ FiniteParticleSubmodule ℂ := by
  rw [oneModeBasis_apply]; exact sectorIncl_mem_finiteParticleSubmodule n _

/-- Every occupation basis vector belongs to `numberOpPowDomain k` for every `k : ℕ`. -/
theorem oneModeBasis_mem_numberOpPowDomain (k n : ℕ) :
    oneModeBasis n ∈ numberOpPowDomain k :=
  finiteParticleSubmodule_le_numberOpPowDomain k (oneModeBasis_mem_finiteParticleSubmodule n)

/-- Every occupation basis vector belongs to `(numberOpSqrt (H := ℂ)).domain`. -/
theorem oneModeBasis_mem_numberOpSqrt_domain (n : ℕ) :
    oneModeBasis n ∈ (numberOpSqrt (H := ℂ)).domain :=
  numberOpPowDomain_one_eq_numberOpSqrt (H := ℂ) ▸ oneModeBasis_mem_numberOpPowDomain 1 n

/-- Sector coordinate expansion in `SymFock ℂ`: `Ψ n = ⟪oneModeBasis n, Ψ⟫_ℂ • symPow n 1`. -/
theorem apply_eq_inner_oneModeBasis_smul (Ψ : SymFock ℂ) (n : ℕ) :
    Ψ n = ⟪oneModeBasis n, Ψ⟫_ℂ • symPow n (1 : ℂ) := by
  refine eq_of_inner_symPow_right fun z ↦ ?_
  have hz : symPow n z = (z ^ n) • symPow n (1 : ℂ) := by
    simpa only [smul_eq_mul, mul_one] using symPow_smul n z (1 : ℂ)
  rw [hz, inner_smul_right, inner_smul_right, inner_smul_left, oneModeBasis_apply,
    inner_sectorIncl_left, inner_conj_symm (Ψ n) (symPow n (1 : ℂ)), inner_symPow,
    inner_self_eq_norm_sq_to_K, norm_one]
  simp

/-- Sector norm identity `‖Ψ n‖ = ‖⟪oneModeBasis n, Ψ⟫_ℂ‖` on `SymFock ℂ`. -/
theorem norm_apply_eq_norm_inner_oneModeBasis (Ψ : SymFock ℂ) (n : ℕ) :
    ‖Ψ n‖ = ‖⟪oneModeBasis n, Ψ⟫_ℂ‖ := by
  rw [apply_eq_inner_oneModeBasis_smul Ψ n, norm_smul, norm_symPow, norm_one, one_pow, mul_one]

/-- Annihilation of the `0`-th occupation vector gives zero. -/
theorem annihilOp_one_oneModeBasis_zero :
    annihilOp (1 : ℂ) ⟨oneModeBasis 0, oneModeBasis_mem_numberOpSqrt_domain 0⟩ = 0 := by
  have h : (⟨oneModeBasis 0, oneModeBasis_mem_numberOpSqrt_domain 0⟩ :
      (annihilOp (1 : ℂ)).domain) = ⟨vacuum, vacuum_mem_numberOpSqrt_domain⟩ :=
    Subtype.ext oneModeBasis_zero
  rw [h, annihilOp_vacuum]

/-- Ladder lowering formula `a(1) e_{n+1} = √(n + 1) • e_n`. -/
theorem annihilOp_one_oneModeBasis_succ (n : ℕ) :
    annihilOp (1 : ℂ) ⟨oneModeBasis (n + 1), oneModeBasis_mem_numberOpSqrt_domain (n + 1)⟩ =
      ((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) • oneModeBasis n := by
  refine symFock_ext fun k ↦ ?_
  change annihilSector k (1 : ℂ) (oneModeBasis (n + 1) (k + 1)) =
    (((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) • oneModeBasis n) k
  rw [lp.coeFn_smul, Pi.smul_apply, oneModeBasis_apply, oneModeBasis_apply]
  by_cases hk : k = n
  · subst hk; simp [sectorIncl_apply_same, annihilSector_symPow, inner_self_eq_norm_sq_to_K]
  · rw [sectorIncl_apply_of_ne (fun h ↦ hk (Nat.succ.inj h)), sectorIncl_apply_of_ne hk,
      map_zero, smul_zero]

/-- Unified ladder lowering formula `a(1) e_n = √n • e_{n - 1}`. -/
theorem annihilOp_one_oneModeBasis (n : ℕ) :
    annihilOp (1 : ℂ) ⟨oneModeBasis n, oneModeBasis_mem_numberOpSqrt_domain n⟩ =
      ((Real.sqrt (n : ℝ) : ℝ) : ℂ) • oneModeBasis (n - 1) := by
  cases n with
  | zero =>
    rw [annihilOp_one_oneModeBasis_zero, Nat.cast_zero, Real.sqrt_zero, Complex.ofReal_zero,
      zero_smul]
  | succ m => simpa [Nat.cast_add, Nat.cast_one] using annihilOp_one_oneModeBasis_succ m

/-- Ladder raising formula `a^*(1) e_n = √(n + 1) • e_{n + 1}`. -/
theorem createOp_one_oneModeBasis (n : ℕ) :
    createOp (1 : ℂ) ⟨oneModeBasis n, oneModeBasis_mem_numberOpSqrt_domain n⟩ =
      ((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) • oneModeBasis (n + 1) := by
  refine symFock_ext fun k ↦ ?_
  cases k with
  | zero =>
    change (0 : SymSector ℂ 0) = (((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) • oneModeBasis (n + 1)) 0
    rw [lp.coeFn_smul, Pi.smul_apply, oneModeBasis_apply,
      sectorIncl_apply_of_ne (Nat.zero_ne_add_one n), smul_zero]
  | succ m =>
    change createSector m (1 : ℂ) (oneModeBasis n m) =
      (((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) • oneModeBasis (n + 1)) (m + 1)
    rw [lp.coeFn_smul, Pi.smul_apply, oneModeBasis_apply, oneModeBasis_apply]
    by_cases hm : m = n
    · subst hm; rw [sectorIncl_apply_same, sectorIncl_apply_same, createSector_symPow_self]
    · rw [sectorIncl_apply_of_ne hm, sectorIncl_apply_of_ne (fun h ↦ hm (Nat.succ.inj h)),
        map_zero, smul_zero]

end OccupationBasis

/-! ### 2. Unitary Equivalence with $L^2(\mathbb{R}, \mathbb{C})$ -/

section HermiteEquiv

/-- Canonical unitary equivalence identifying `SymFock ℂ` with `Lp ℂ 2 volume` by sending
`oneModeBasis n` to the `n`-th Hermite function `hermiteFunctionLp ℂ n`. -/
def oneModeHermiteEquiv :
    SymFock ℂ ≃ₗᵢ[ℂ] MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ) :=
  oneModeBasis.repr.trans (TauCeti.hermiteHilbertBasis ℂ).repr.symm

/-- Unfolding lemma for `oneModeHermiteEquiv`. -/
theorem oneModeHermiteEquiv_def :
    oneModeHermiteEquiv = oneModeBasis.repr.trans (TauCeti.hermiteHilbertBasis ℂ).repr.symm := by
  rfl

/-- `oneModeHermiteEquiv` maps `oneModeBasis n` to `TauCeti.hermiteHilbertBasis ℂ n`. -/
@[simp] theorem oneModeHermiteEquiv_oneModeBasis (n : ℕ) :
    oneModeHermiteEquiv (oneModeBasis n) = TauCeti.hermiteHilbertBasis ℂ n := by
  rw [oneModeHermiteEquiv_def, LinearIsometryEquiv.trans_apply, oneModeBasis.repr_self,
    (TauCeti.hermiteHilbertBasis ℂ).repr_symm_single]

/-- `oneModeHermiteEquiv.symm` maps `TauCeti.hermiteHilbertBasis ℂ n` to `oneModeBasis n`. -/
theorem oneModeHermiteEquiv_symm_hermiteHilbertBasis (n : ℕ) :
    oneModeHermiteEquiv.symm (TauCeti.hermiteHilbertBasis ℂ n) = oneModeBasis n := by
  rw [← oneModeHermiteEquiv_oneModeBasis n, oneModeHermiteEquiv.symm_apply_apply]

/-- `oneModeHermiteEquiv` maps the Fock vacuum to the zeroth Hermite function. -/
@[simp] theorem oneModeHermiteEquiv_vacuum :
    oneModeHermiteEquiv (vacuum : SymFock ℂ) = TauCeti.hermiteFunctionLp ℂ 0 := by
  rw [← oneModeBasis_zero, oneModeHermiteEquiv_oneModeBasis, TauCeti.coe_hermiteHilbertBasis]

end HermiteEquiv

/-! ### 3. Dilation Unitary Group on $L^2(\mathbb{R}, \mathbb{C})$ -/

section DilationUnitary

private lemma measurePreserving_mul_left_smul (r : ℝ) (hr : 0 < r) :
    MeasurePreserving (fun x : ℝ ↦ r * x)
      (ENNReal.ofReal r • (volume : Measure ℝ)) (volume : Measure ℝ) := by
  have hm : Measurable (fun x : ℝ ↦ r * x) := measurable_const_mul r
  refine ⟨hm, ?_⟩
  have hsmul : (fun x : ℝ ↦ r * x) = (r • ·) := funext fun x ↦ (smul_eq_mul r x).symm
  rw [Measure.map_smul _ hm.aemeasurable, hsmul, Measure.map_addHaar_smul volume hr.ne',
    Module.finrank_self, pow_one, abs_of_pos (inv_pos.mpr hr), smul_smul,
    ← ENNReal.ofReal_mul hr.le, mul_inv_cancel₀ hr.ne', ENNReal.ofReal_one, one_smul]

private lemma quasiMeasurePreserving_mul_left (r : ℝ) (hr : 0 < r) :
    QuasiMeasurePreserving (fun x : ℝ ↦ r * x) (volume : Measure ℝ) (volume : Measure ℝ) := by
  refine ⟨(measurable_const_mul r).aemeasurable, ?_⟩
  have hsmul : (fun x : ℝ ↦ r * x) = (r • ·) := funext fun x ↦ (smul_eq_mul r x).symm
  rw [hsmul, Measure.map_addHaar_smul volume hr.ne']
  exact Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _

private lemma eLpNorm_dilation_eq (r : ℝ) (hr : 0 < r) (f : ℝ → ℂ)
    (hf : AEStronglyMeasurable f volume) :
    eLpNorm (fun x : ℝ ↦ Real.sqrt r • f (r * x)) 2 volume = eLpNorm f 2 volume := by
  have hc0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
  have hsq : ‖Real.sqrt r‖ₑ = (ENNReal.ofReal r) ^ (1 / (2 : ℝ≥0∞)).toReal := by
    have h12 : (1 / (2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) := by
      rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
    rw [Real.eNorm_eq_ofReal (Real.sqrt_nonneg r), Real.sqrt_eq_rpow, h12,
      ENNReal.ofReal_rpow_of_pos hr]
  calc eLpNorm (fun x : ℝ ↦ Real.sqrt r • f (r * x)) 2 volume
      = ‖Real.sqrt r‖ₑ * eLpNorm (f ∘ fun x : ℝ ↦ r * x) 2 volume :=
        eLpNorm_const_smul (Real.sqrt r) (f ∘ fun x : ℝ ↦ r * x) 2 volume
    _ = (ENNReal.ofReal r) ^ (1 / (2 : ℝ≥0∞)).toReal •
          eLpNorm (f ∘ fun x : ℝ ↦ r * x) 2 volume := by rw [hsq]; rfl
    _ = eLpNorm (f ∘ fun x : ℝ ↦ r * x) 2 (ENNReal.ofReal r • volume) :=
        (eLpNorm_smul_measure_of_ne_zero hc0 _ 2 volume).symm
    _ = eLpNorm f 2 volume :=
        eLpNorm_comp_measurePreserving hf (measurePreserving_mul_left_smul r hr)

private lemma memLp_dilation (r : ℝ) (hr : 0 < r) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    MemLp (fun x : ℝ ↦ Real.sqrt r • f (r * x)) 2 volume := by
  rw [memLp_iff, eLpNorm_dilation_eq r hr f (Lp.aestronglyMeasurable f)]
  exact Lp.eLpNorm_lt_top f

private def dilationFun (r : ℝ) (hr : 0 < r) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Lp ℂ 2 (volume : Measure ℝ) :=
  (memLp_dilation r hr f).toLp (fun x : ℝ ↦ Real.sqrt r • f (r * x))

private lemma dilationFun_ae_apply (r : ℝ) (hr : 0 < r) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ⇑(dilationFun r hr f) =ᵐ[volume] fun x : ℝ ↦ Real.sqrt r • f (r * x) :=
  MemLp.coeFn_toLp (memLp_dilation r hr f)

private lemma dilationFun_congr {r₁ r₂ : ℝ} (h : r₁ = r₂) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (f : Lp ℂ 2 (volume : Measure ℝ)) : dilationFun r₁ hr₁ f = dilationFun r₂ hr₂ f := by
  subst h; rfl

private lemma dilationFun_comp (r₁ r₂ : ℝ) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    dilationFun r₂ hr₂ (dilationFun r₁ hr₁ f) = dilationFun (r₁ * r₂) (mul_pos hr₁ hr₂) f := by
  refine Lp.ext ?_
  have h2 := (quasiMeasurePreserving_mul_left r₂ hr₂).ae_eq_comp (dilationFun_ae_apply r₁ hr₁ f)
  filter_upwards [dilationFun_ae_apply r₂ hr₂ (dilationFun r₁ hr₁ f), h2,
    dilationFun_ae_apply (r₁ * r₂) (mul_pos hr₁ hr₂) f] with x hx1 hx2 hx3
  have hx2' : (dilationFun r₁ hr₁ f) (r₂ * x) = Real.sqrt r₁ • f (r₁ * (r₂ * x)) := hx2
  rw [hx1, hx3, hx2', smul_smul, ← Real.sqrt_mul hr₂.le, mul_comm r₂ r₁, mul_assoc]

private lemma dilationFun_one (f : Lp ℂ 2 (volume : Measure ℝ)) :
    dilationFun 1 zero_lt_one f = f := by
  refine Lp.ext ?_
  filter_upwards [dilationFun_ae_apply 1 zero_lt_one f] with x hx; simpa using hx

private lemma norm_dilationFun (r : ℝ) (hr : 0 < r) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖dilationFun r hr f‖ = ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (dilationFun_ae_apply r hr f),
    eLpNorm_dilation_eq r hr f (Lp.aestronglyMeasurable f)]

/-- The real-line dilation unitary `(dilationUnitary r hr f)(x) = √r • f(r * x)` on
`Lp ℂ 2 volume` for `r > 0`. -/
def dilationUnitary (r : ℝ) (hr : 0 < r) :
    MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ) ≃ₗᵢ[ℂ]
      MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ) where
  toFun := dilationFun r hr
  invFun := dilationFun r⁻¹ (inv_pos.mpr hr)
  map_add' f g := by
    refine Lp.ext ?_
    have hfg := (quasiMeasurePreserving_mul_left r hr).ae_eq_comp (Lp.coeFn_add f g)
    filter_upwards [dilationFun_ae_apply r hr (f + g), Lp.coeFn_add (dilationFun r hr f)
      (dilationFun r hr g), dilationFun_ae_apply r hr f, dilationFun_ae_apply r hr g, hfg]
      with x hx1 hx2 hxf hxg hadd
    have hadd' : (f + g) (r * x) = f (r * x) + g (r * x) := hadd
    simp only [Pi.add_apply] at hx2
    rw [hx1, hx2, hxf, hxg, hadd', smul_add]
  map_smul' c f := by
    refine Lp.ext ?_
    have hcf := (quasiMeasurePreserving_mul_left r hr).ae_eq_comp (Lp.coeFn_smul c f)
    filter_upwards [dilationFun_ae_apply r hr (c • f), Lp.coeFn_smul c (dilationFun r hr f),
      dilationFun_ae_apply r hr f, hcf] with x hx1 hx2 hxf hsm
    have hsm' : (c • f) (r * x) = c • f (r * x) := hsm
    simp only [Pi.smul_apply, RingHom.id_apply] at hx2 ⊢
    rw [hx1, hx2, hxf, hsm', smul_comm]
  left_inv f :=
    (dilationFun_comp r r⁻¹ hr (inv_pos.mpr hr) f).trans <|
      (dilationFun_congr (mul_inv_cancel₀ hr.ne') _ zero_lt_one f).trans (dilationFun_one f)
  right_inv f :=
    (dilationFun_comp r⁻¹ r (inv_pos.mpr hr) hr f).trans <|
      (dilationFun_congr (inv_mul_cancel₀ hr.ne') _ zero_lt_one f).trans (dilationFun_one f)
  norm_map' f := norm_dilationFun r hr f

/-- Almost-everywhere evaluation formula `(dilationUnitary r hr f)(x) = √r • f(r * x)`. -/
theorem dilationUnitary_ae_apply (r : ℝ) (hr : 0 < r)
    (f : MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ)) :
    ⇑(dilationUnitary r hr f) =ᵐ[MeasureTheory.volume] fun x : ℝ ↦ Real.sqrt r • f (r * x) :=
  dilationFun_ae_apply r hr f

/-- Dilation by `1` is the identity unitary on `Lp ℂ 2 volume`. -/
@[simp] theorem dilationUnitary_one :
    dilationUnitary 1 zero_lt_one =
      LinearIsometryEquiv.refl ℂ
        (MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ)) :=
  LinearIsometryEquiv.ext dilationFun_one

/-- Group law `(dilationUnitary r₁ hr₁).trans (dilationUnitary r₂ hr₂) =
dilationUnitary (r₁ * r₂) (mul_pos hr₁ hr₂)`. -/
theorem dilationUnitary_trans {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    (dilationUnitary r₁ hr₁).trans (dilationUnitary r₂ hr₂) =
      dilationUnitary (r₁ * r₂) (mul_pos hr₁ hr₂) :=
  LinearIsometryEquiv.ext (dilationFun_comp r₁ r₂ hr₁ hr₂)

/-- Inverse law `(dilationUnitary r hr).symm = dilationUnitary r⁻¹ (inv_pos.mpr hr)`. -/
@[simp] theorem dilationUnitary_symm (r : ℝ) (hr : 0 < r) :
    (dilationUnitary r hr).symm = dilationUnitary r⁻¹ (inv_pos.mpr hr) :=
  LinearIsometryEquiv.ext fun _ ↦ rfl

end DilationUnitary

/-! ### 4. Single-Mode Squeezing Unitary on `SymFock ℂ` -/

section OneModeSqueezerDef

/-- The dilation scale `λ(s) = √(1 + s²) + s` associated with squeezing parameter `s : ℝ`. -/
def squeezeScale (s : ℝ) : ℝ := Real.sqrt (1 + s ^ 2) + s

/-- Unfolding lemma for `squeezeScale`. -/
theorem squeezeScale_def (s : ℝ) : squeezeScale s = Real.sqrt (1 + s ^ 2) + s := by rfl

/-- `squeezeScale s > 0` for every real `s`. -/
theorem squeezeScale_pos (s : ℝ) : 0 < squeezeScale s := by
  rw [squeezeScale_def]
  have hlt : |s| < Real.sqrt (1 + s ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg s) (by linarith)
  linarith [neg_abs_le s]

/-- `squeezeScale 0 = 1`. -/
@[simp] theorem squeezeScale_zero : squeezeScale 0 = 1 := by simp [squeezeScale_def]

/-- Product identity `squeezeScale s * squeezeScale (-s) = 1`. -/
theorem squeezeScale_mul_neg (s : ℝ) : squeezeScale s * squeezeScale (-s) = 1 := by
  rw [squeezeScale_def, squeezeScale_def, neg_sq]
  have hsq : Real.sqrt (1 + s ^ 2) ^ 2 = 1 + s ^ 2 := Real.sq_sqrt (by positivity)
  nlinarith

/-- Reciprocal identity `(squeezeScale s)⁻¹ = squeezeScale (-s)`. -/
@[simp] theorem squeezeScale_inv (s : ℝ) : (squeezeScale s)⁻¹ = squeezeScale (-s) :=
  inv_eq_of_mul_eq_one_right (squeezeScale_mul_neg s)

/-- The single-mode bosonic squeezing unitary `U_s = Φ⁻¹ ∘ D_{√(1+s²) + s} ∘ Φ` on `SymFock ℂ`. -/
def oneModeSqueezer (s : ℝ) : SymFock ℂ ≃ₗᵢ[ℂ] SymFock ℂ :=
  oneModeHermiteEquiv.trans
    ((dilationUnitary (squeezeScale s) (squeezeScale_pos s)).trans oneModeHermiteEquiv.symm)

/-- Unfolding lemma for `oneModeSqueezer`. -/
theorem oneModeSqueezer_def (s : ℝ) :
    oneModeSqueezer s =
      oneModeHermiteEquiv.trans
        ((dilationUnitary (squeezeScale s) (squeezeScale_pos s)).trans
          oneModeHermiteEquiv.symm) := by rfl

/-- Zero squeezing parameter gives the identity unitary. -/
@[simp] theorem oneModeSqueezer_zero :
    oneModeSqueezer 0 = LinearIsometryEquiv.refl ℂ (SymFock ℂ) := by
  refine LinearIsometryEquiv.ext fun Ψ ↦ ?_
  rw [oneModeSqueezer_def, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.coe_refl, id_eq]
  have hd : dilationUnitary (squeezeScale 0) (squeezeScale_pos 0) (oneModeHermiteEquiv Ψ) =
      oneModeHermiteEquiv Ψ :=
    (dilationFun_congr squeezeScale_zero (squeezeScale_pos 0) zero_lt_one _).trans
      (dilationFun_one _)
  rw [hd, oneModeHermiteEquiv.symm_apply_apply]

/-- Inverse squeezing law `(oneModeSqueezer s).symm = oneModeSqueezer (-s)`. -/
@[simp] theorem oneModeSqueezer_symm (s : ℝ) :
    (oneModeSqueezer s).symm = oneModeSqueezer (-s) := by
  refine LinearIsometryEquiv.ext fun Ψ ↦ ?_
  rw [oneModeSqueezer_def, oneModeSqueezer_def, LinearIsometryEquiv.symm_trans,
    LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.symm_symm,
    LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply, dilationUnitary_symm]
  exact congrArg oneModeHermiteEquiv.symm
    (dilationFun_congr (squeezeScale_inv s) (inv_pos.mpr (squeezeScale_pos s))
      (squeezeScale_pos (-s)) _)

end OneModeSqueezerDef

/-! ### 5. Exact Bogoliubov Conjugation and Higher Number-Domain Invariance -/

section ConjugationAndDomains

/-- Matrix elements of `oneModeSqueezer s` in the occupation basis `oneModeBasis` expressed as
dilated Hermite-function overlap integrals. -/
theorem inner_oneModeBasis_oneModeSqueezer (s : ℝ) (m n : ℕ) :
    ⟪oneModeBasis m, oneModeSqueezer s (oneModeBasis n)⟫_ℂ =
      ((Real.sqrt (squeezeScale s) *
          ∫ x : ℝ, hermiteFunction m x * hermiteFunction n (squeezeScale s * x) : ℝ) : ℂ) := by
  let r := squeezeScale s
  have hr : 0 < r := squeezeScale_pos s
  calc ⟪oneModeBasis m, oneModeSqueezer s (oneModeBasis n)⟫_ℂ
      = ⟪oneModeHermiteEquiv (oneModeBasis m),
          dilationUnitary r hr (oneModeHermiteEquiv (oneModeBasis n))⟫_ℂ := by
        rw [oneModeSqueezer_def, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
          ← oneModeHermiteEquiv.inner_map_map, oneModeHermiteEquiv.apply_symm_apply]
    _ = ⟪hermiteFunctionLp ℂ m, dilationUnitary r hr (hermiteFunctionLp ℂ n)⟫_ℂ := by
        simp only [oneModeHermiteEquiv_oneModeBasis, coe_hermiteHilbertBasis]
    _ = ∫ x : ℝ, (algebraMap ℝ ℂ)
          (Real.sqrt r * (hermiteFunction m x * hermiteFunction n (r * x))) := by
        rw [MeasureTheory.L2.inner_def]
        refine integral_congr_ae ?_
        have hcomp := (quasiMeasurePreserving_mul_left r hr).ae_eq_comp
          (coeFn_hermiteFunctionLp (𝕜 := ℂ) n)
        filter_upwards [coeFn_hermiteFunctionLp (𝕜 := ℂ) m,
          dilationUnitary_ae_apply r hr (hermiteFunctionLp ℂ n), hcomp] with x hm hd hn
        have hn' : (hermiteFunctionLp ℂ n) (r * x) = algebraMap ℝ ℂ (hermiteFunction n (r * x)) :=
          hn
        rw [hm, hd, hn', Complex.real_smul, ← Complex.coe_algebraMap, ← map_mul,
          inner_algebraMap_algebraMap (𝕜 := ℂ)]
        congr 1; ring
    _ = ((Real.sqrt r * ∫ x : ℝ, hermiteFunction m x * hermiteFunction n (r * x) : ℝ) : ℂ) := by
        rw [integral_ofReal, integral_const_mul]; rfl

private lemma memLp_two_hermiteFunction_comp_mul (n : ℕ) (r : ℝ) (hr : 0 < r) :
    MemLp (fun x : ℝ ↦ hermiteFunction n (r * x)) 2 volume := by
  have hc0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
  have h1 : eLpNorm (hermiteFunction n ∘ fun x : ℝ ↦ r * x) 2 (ENNReal.ofReal r • volume) < ∞ :=
    ((memLp_two_hermiteFunction n).comp_measurePreserving (measurePreserving_mul_left_smul r hr))
  rw [eLpNorm_smul_measure_of_ne_zero hc0 _ 2 volume] at h1
  have hcpos : (0 : ℝ≥0∞) < (ENNReal.ofReal r) ^ (1 / (2 : ℝ≥0∞)).toReal :=
    ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hr) ENNReal.ofReal_ne_top
  rw [memLp_iff]
  exact lt_top_iff_ne_top.mpr fun htop ↦
    (lt_top_iff_ne_top.mp h1) (by
      change ENNReal.ofReal r ^ (1 / (2 : ℝ≥0∞)).toReal *
          eLpNorm (fun x : ℝ ↦ hermiteFunction n (r * x)) 2 volume = ∞
      rw [htop, ENNReal.mul_top hcpos.ne'])

private lemma integrable_hermite_mul_comp (m n : ℕ) (r : ℝ) (hr : 0 < r) :
    Integrable (fun x : ℝ ↦ hermiteFunction m x * hermiteFunction n (r * x)) volume :=
  (memLp_two_hermiteFunction m).integrable_mul (memLp_two_hermiteFunction_comp_mul n r hr)

private lemma memLp_two_deriv_hermiteFunction (m : ℕ) :
    MemLp (deriv (hermiteFunction m)) 2 volume := by
  rw [show deriv (hermiteFunction m) = fun x : ℝ ↦
      Real.sqrt ((m : ℝ) / 2) * hermiteFunction (m - 1) x -
        Real.sqrt (((m : ℝ) + 1) / 2) * hermiteFunction (m + 1) x from
    funext (deriv_hermiteFunction m)]
  exact ((memLp_two_hermiteFunction (m - 1)).const_mul _).sub
    ((memLp_two_hermiteFunction (m + 1)).const_mul _)

private lemma memLp_two_deriv_hermiteFunction_comp_mul (n : ℕ) (r : ℝ) (hr : 0 < r) :
    MemLp (fun x : ℝ ↦ r * deriv (hermiteFunction n) (r * x)) 2 volume := by
  rw [show (fun x : ℝ ↦ r * deriv (hermiteFunction n) (r * x)) = fun x : ℝ ↦
      (r * Real.sqrt ((n : ℝ) / 2)) * hermiteFunction (n - 1) (r * x) -
        (r * Real.sqrt (((n : ℝ) + 1) / 2)) * hermiteFunction (n + 1) (r * x) from
    funext fun x ↦ by rw [deriv_hermiteFunction n (r * x)]; ring]
  exact ((memLp_two_hermiteFunction_comp_mul (n - 1) r hr).const_mul _).sub
    ((memLp_two_hermiteFunction_comp_mul (n + 1) r hr).const_mul _)

private lemma integral_deriv_hermite_mul_comp (m n : ℕ) (r : ℝ) (hr : 0 < r) :
    ∫ x : ℝ, deriv (hermiteFunction m) x * hermiteFunction n (r * x) =
      -(r * ∫ x : ℝ, hermiteFunction m x * deriv (hermiteFunction n) (r * x)) := by
  have hu : ∀ x : ℝ, HasDerivAt (hermiteFunction m) (deriv (hermiteFunction m) x) x := fun x ↦ by
    simpa only [deriv_hermiteFunction m x] using hasDerivAt_hermiteFunction m x
  have hv : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ hermiteFunction n (r * y))
      (r * deriv (hermiteFunction n) (r * x)) x := fun x ↦ by
    have h1 : HasDerivAt (hermiteFunction n) (deriv (hermiteFunction n) (r * x)) (r * x) := by
      simpa only [deriv_hermiteFunction n (r * x)] using hasDerivAt_hermiteFunction n (r * x)
    have h2 : HasDerivAt (fun y : ℝ ↦ r * y) r x := by
      simpa only [mul_one] using (hasDerivAt_id' x).const_mul r
    simpa only [Function.comp_def, mul_comm] using h1.comp x h2
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := hermiteFunction m) (u' := deriv (hermiteFunction m))
    (v := fun x ↦ hermiteFunction n (r * x))
    (v' := fun x ↦ r * deriv (hermiteFunction n) (r * x))
    (fun x _ ↦ hu x) (fun x _ ↦ hv x)
    ((memLp_two_hermiteFunction m).integrable_mul
      (memLp_two_deriv_hermiteFunction_comp_mul n r hr))
    ((memLp_two_deriv_hermiteFunction m).integrable_mul
      (memLp_two_hermiteFunction_comp_mul n r hr))
    (integrable_hermite_mul_comp m n r hr)
  have hr_pull : ∫ x : ℝ, hermiteFunction m x * (r * deriv (hermiteFunction n) (r * x)) =
      r * ∫ x : ℝ, hermiteFunction m x * deriv (hermiteFunction n) (r * x) := by
    rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  rw [hr_pull] at hibp; linarith

private lemma integrable_mul_x_hermite_comp (m n : ℕ) (r : ℝ) (hr : 0 < r) :
    Integrable (fun x : ℝ ↦ x * hermiteFunction m x * hermiteFunction n (r * x)) volume := by
  rw [show (fun x : ℝ ↦ x * hermiteFunction m x * hermiteFunction n (r * x)) = fun x : ℝ ↦
      Real.sqrt (((m : ℝ) + 1) / 2) * (hermiteFunction (m + 1) x * hermiteFunction n (r * x)) +
        Real.sqrt ((m : ℝ) / 2) * (hermiteFunction (m - 1) x * hermiteFunction n (r * x)) from
    funext fun x ↦ by rw [mul_hermiteFunction m x]; ring]
  exact ((integrable_hermite_mul_comp (m + 1) n r hr).const_mul _).add
    ((integrable_hermite_mul_comp (m - 1) n r hr).const_mul _)

private lemma integral_ladder_sign (ε : ℝ) (m n : ℕ) (r : ℝ) (hr : 0 < r) :
    ∫ x : ℝ, (x * hermiteFunction m x + ε * deriv (hermiteFunction m) x) *
        hermiteFunction n (r * x) =
      ((r⁻¹ + ε * r) * Real.sqrt (((n : ℝ) + 1) / 2)) *
        (∫ x : ℝ, hermiteFunction m x * hermiteFunction (n + 1) (r * x)) +
      ((r⁻¹ - ε * r) * Real.sqrt ((n : ℝ) / 2)) *
        (∫ x : ℝ, hermiteFunction m x * hermiteFunction (n - 1) (r * x)) := by
  have hsplit : (fun x : ℝ ↦ (x * hermiteFunction m x + ε * deriv (hermiteFunction m) x) *
      hermiteFunction n (r * x)) = fun x : ℝ ↦
      x * hermiteFunction m x * hermiteFunction n (r * x) +
        ε * (deriv (hermiteFunction m) x * hermiteFunction n (r * x)) := funext fun x ↦ by ring
  have hint_d : Integrable (fun x : ℝ ↦ deriv (hermiteFunction m) x * hermiteFunction n (r * x))
      volume := (memLp_two_deriv_hermiteFunction m).integrable_mul
    (memLp_two_hermiteFunction_comp_mul n r hr)
  have hint_rd : Integrable
      (fun x : ℝ ↦ hermiteFunction m x * (r * deriv (hermiteFunction n) (r * x))) volume :=
    (memLp_two_hermiteFunction m).integrable_mul
      (memLp_two_deriv_hermiteFunction_comp_mul n r hr)
  rw [hsplit, integral_add (integrable_mul_x_hermite_comp m n r hr) (hint_d.const_mul ε),
    integral_const_mul, integral_deriv_hermite_mul_comp m n r hr,
    show ε * -(r * ∫ x : ℝ, hermiteFunction m x * deriv (hermiteFunction n) (r * x)) =
      (-ε) * ∫ x : ℝ, hermiteFunction m x * (r * deriv (hermiteFunction n) (r * x)) by
        rw [show (∫ x : ℝ, hermiteFunction m x * (r * deriv (hermiteFunction n) (r * x))) =
            r * ∫ x : ℝ, hermiteFunction m x * deriv (hermiteFunction n) (r * x) by
          rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)]
        ring,
    ← integral_const_mul,
    ← integral_add (integrable_mul_x_hermite_comp m n r hr) (hint_rd.const_mul (-ε)),
    ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((integrable_hermite_mul_comp m (n + 1) r hr).const_mul _)
      ((integrable_hermite_mul_comp m (n - 1) r hr).const_mul _)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  have hx : x * hermiteFunction n (r * x) = r⁻¹ * (r * x * hermiteFunction n (r * x)) := by
    field_simp [hr.ne']
  calc x * hermiteFunction m x * hermiteFunction n (r * x) +
        -ε * (hermiteFunction m x * (r * deriv (hermiteFunction n) (r * x)))
      = hermiteFunction m x *
          (r⁻¹ * (r * x * hermiteFunction n (r * x)) - ε * r * deriv (hermiteFunction n) (r * x)) :=
        by rw [← hx]; ring
    _ = _ := by rw [mul_hermiteFunction n (r * x), deriv_hermiteFunction n (r * x)]; ring

private lemma ladder_scale_cancel {a b c d I0 Im Ip r : ℝ}
    (h : Real.sqrt 2 * a * I0 =
      (2 * d) * (Real.sqrt 2)⁻¹ * Im + (2 * b) * (c / Real.sqrt 2) * Ip) :
    a * (Real.sqrt r * I0) =
      b * c * (Real.sqrt r * Ip) + d * (Real.sqrt r * Im) := by
  have h2pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hdiv : a * I0 = b * c * Ip + d * Im := by
    apply mul_left_cancel₀ h2pos.ne'
    calc Real.sqrt 2 * (a * I0) = Real.sqrt 2 * a * I0 := by ring
      _ = (2 * d) * (Real.sqrt 2)⁻¹ * Im + (2 * b) * (c / Real.sqrt 2) * Ip := h
      _ = Real.sqrt 2 * (b * c * Ip + d * Im) := by
          field_simp [h2pos.ne']; rw [hsq2]; ring
  calc a * (Real.sqrt r * I0) = Real.sqrt r * (a * I0) := by ring
    _ = Real.sqrt r * (b * c * Ip + d * Im) := by rw [hdiv]
    _ = b * c * (Real.sqrt r * Ip) + d * (Real.sqrt r * Im) := by ring

private lemma integral_ladder_sub (s : ℝ) (m n : ℕ) :
    let r := squeezeScale s
    Real.sqrt ((m : ℝ) + 1) *
        (Real.sqrt r * ∫ x : ℝ, hermiteFunction (m + 1) x * hermiteFunction n (r * x)) =
      Real.sqrt (1 + s ^ 2) * Real.sqrt (n : ℝ) *
        (Real.sqrt r * ∫ x : ℝ, hermiteFunction m x * hermiteFunction (n - 1) (r * x)) -
      s * Real.sqrt ((n : ℝ) + 1) *
        (Real.sqrt r * ∫ x : ℝ, hermiteFunction m x * hermiteFunction (n + 1) (r * x)) := by
  intro r
  have hL : Real.sqrt (2 * ((m : ℝ) + 1)) *
      (∫ x : ℝ, hermiteFunction (m + 1) x * hermiteFunction n (r * x)) =
      ∫ x : ℝ, (x * hermiteFunction m x + (-1 : ℝ) * deriv (hermiteFunction m) x) *
        hermiteFunction n (r * x) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    linarith [congrArg (· * hermiteFunction n (r * x)) (mul_sub_deriv_hermiteFunction m x)]
  have hcomb := hL.trans (integral_ladder_sign (-1) m n r (squeezeScale_pos s))
  have h1 : r⁻¹ + (-1) * r = -(2 * s) := by
    dsimp only [r]; rw [squeezeScale_inv, squeezeScale_def, squeezeScale_def, neg_sq]; ring
  have h2 : r⁻¹ - (-1) * r = 2 * Real.sqrt (1 + s ^ 2) := by
    dsimp only [r]; rw [squeezeScale_inv, squeezeScale_def, squeezeScale_def, neg_sq]; ring
  rw [h1, h2, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_div (Nat.cast_nonneg n),
    Real.sqrt_div (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)] at hcomb
  have h' := ladder_scale_cancel (a := Real.sqrt ((m : ℝ) + 1)) (b := Real.sqrt (1 + s ^ 2))
    (c := Real.sqrt (n : ℝ)) (d := -s * Real.sqrt ((n : ℝ) + 1))
    (I0 := ∫ x : ℝ, hermiteFunction (m + 1) x * hermiteFunction n (r * x))
    (Im := ∫ x : ℝ, hermiteFunction m x * hermiteFunction (n + 1) (r * x))
    (Ip := ∫ x : ℝ, hermiteFunction m x * hermiteFunction (n - 1) (r * x)) (r := r)
    (by
      calc Real.sqrt 2 * Real.sqrt ((m : ℝ) + 1) *
            ∫ x : ℝ, hermiteFunction (m + 1) x * hermiteFunction n (r * x)
          = -(2 * s) * (Real.sqrt (((n : ℝ) + 1)) / Real.sqrt 2) *
              (∫ x : ℝ, hermiteFunction m x * hermiteFunction (n + 1) (r * x)) +
            2 * Real.sqrt (1 + s ^ 2) * (Real.sqrt (n : ℝ) / Real.sqrt 2) *
              (∫ x : ℝ, hermiteFunction m x * hermiteFunction (n - 1) (r * x)) := hcomb
        _ = 2 * (-s * Real.sqrt ((n : ℝ) + 1)) * (Real.sqrt 2)⁻¹ *
              (∫ x : ℝ, hermiteFunction m x * hermiteFunction (n + 1) (r * x)) +
            2 * Real.sqrt (1 + s ^ 2) * (Real.sqrt (n : ℝ) / Real.sqrt 2) *
              (∫ x : ℝ, hermiteFunction m x * hermiteFunction (n - 1) (r * x)) := by
            rw [div_eq_mul_inv]; ring)
  linarith

private lemma integral_ladder_add (s : ℝ) (m n : ℕ) :
    let r := squeezeScale s
    Real.sqrt (m : ℝ) *
        (Real.sqrt r * ∫ x : ℝ, hermiteFunction (m - 1) x * hermiteFunction n (r * x)) =
      Real.sqrt (1 + s ^ 2) * Real.sqrt ((n : ℝ) + 1) *
        (Real.sqrt r * ∫ x : ℝ, hermiteFunction m x * hermiteFunction (n + 1) (r * x)) -
      s * Real.sqrt (n : ℝ) *
        (Real.sqrt r * ∫ x : ℝ, hermiteFunction m x * hermiteFunction (n - 1) (r * x)) := by
  intro r
  have hL : Real.sqrt (2 * (m : ℝ)) *
      (∫ x : ℝ, hermiteFunction (m - 1) x * hermiteFunction n (r * x)) =
      ∫ x : ℝ, (x * hermiteFunction m x + (1 : ℝ) * deriv (hermiteFunction m) x) *
        hermiteFunction n (r * x) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    linarith [congrArg (· * hermiteFunction n (r * x)) (mul_add_deriv_hermiteFunction m x)]
  have hcomb := hL.trans (integral_ladder_sign 1 m n r (squeezeScale_pos s))
  have h1 : r⁻¹ + 1 * r = 2 * Real.sqrt (1 + s ^ 2) := by
    dsimp only [r]; rw [squeezeScale_inv, squeezeScale_def, squeezeScale_def, neg_sq]; ring
  have h2 : r⁻¹ - 1 * r = -(2 * s) := by
    dsimp only [r]; rw [squeezeScale_inv, squeezeScale_def, squeezeScale_def, neg_sq]; ring
  rw [h1, h2, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_div (Nat.cast_nonneg n),
    Real.sqrt_div (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)] at hcomb
  have h' := ladder_scale_cancel (a := Real.sqrt (m : ℝ)) (b := Real.sqrt (1 + s ^ 2))
    (c := Real.sqrt ((n : ℝ) + 1)) (d := -s * Real.sqrt (n : ℝ))
    (I0 := ∫ x : ℝ, hermiteFunction (m - 1) x * hermiteFunction n (r * x))
    (Im := ∫ x : ℝ, hermiteFunction m x * hermiteFunction (n - 1) (r * x))
    (Ip := ∫ x : ℝ, hermiteFunction m x * hermiteFunction (n + 1) (r * x)) (r := r)
    (by
      calc Real.sqrt 2 * Real.sqrt (m : ℝ) *
            ∫ x : ℝ, hermiteFunction (m - 1) x * hermiteFunction n (r * x)
          = 2 * Real.sqrt (1 + s ^ 2) * (Real.sqrt ((n : ℝ) + 1) / Real.sqrt 2) *
              (∫ x : ℝ, hermiteFunction m x * hermiteFunction (n + 1) (r * x)) +
            -(2 * s) * (Real.sqrt (n : ℝ) / Real.sqrt 2) *
              (∫ x : ℝ, hermiteFunction m x * hermiteFunction (n - 1) (r * x)) := hcomb
        _ = 2 * (-s * Real.sqrt (n : ℝ)) * (Real.sqrt 2)⁻¹ *
              (∫ x : ℝ, hermiteFunction m x * hermiteFunction (n - 1) (r * x)) +
            2 * Real.sqrt (1 + s ^ 2) * (Real.sqrt ((n : ℝ) + 1) / Real.sqrt 2) *
              (∫ x : ℝ, hermiteFunction m x * hermiteFunction (n + 1) (r * x)) := by
            rw [div_eq_mul_inv]; ring)
  linarith

private lemma inner_one_one_complex : ⟪(1 : ℂ), (1 : ℂ)⟫_ℂ = 1 := by simp

private lemma norm_sq_annihilSector_one (Ψ : SymFock ℂ) (m : ℕ) :
    ‖annihilSector m (1 : ℂ) (Ψ (m + 1))‖ ^ 2 = ((m : ℝ) + 1) * ‖Ψ (m + 1)‖ ^ 2 := by
  rw [apply_eq_inner_oneModeBasis_smul Ψ (m + 1), map_smul, annihilSector_symPow,
    inner_one_one_complex]
  simp only [one_pow, mul_one, smul_smul, norm_smul, norm_symPow, norm_one, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)]
  ring

private lemma norm_sq_createSector_one (Ψ : SymFock ℂ) (m : ℕ) :
    ‖createSector m (1 : ℂ) (Ψ m)‖ ^ 2 = ((m : ℝ) + 1) * ‖Ψ m‖ ^ 2 := by
  rw [apply_eq_inner_oneModeBasis_smul Ψ m, map_smul, createSector_symPow_self, smul_smul,
    norm_smul, norm_smul, norm_symPow, norm_symPow, norm_one]
  simp only [one_pow, mul_one, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)]
  ring

private lemma annihilSector_oneModeSqueezer_oneModeBasis (s : ℝ) (m n : ℕ) :
    annihilSector m (1 : ℂ) (oneModeSqueezer s (oneModeBasis n) (m + 1)) =
      (oneModeSqueezer s
        (((Real.sqrt (1 + s ^ 2) : ℝ) : ℂ) •
            annihilOp (1 : ℂ) ⟨oneModeBasis n, oneModeBasis_mem_numberOpSqrt_domain n⟩ -
          (s : ℂ) •
            createOp (1 : ℂ) ⟨oneModeBasis n, oneModeBasis_mem_numberOpSqrt_domain n⟩)) m := by
  rw [apply_eq_inner_oneModeBasis_smul (oneModeSqueezer s (oneModeBasis n)) (m + 1),
    apply_eq_inner_oneModeBasis_smul _ m, map_smul, annihilSector_symPow,
    inner_one_one_complex, mul_one, smul_smul]
  congr 1
  rw [annihilOp_one_oneModeBasis, createOp_one_oneModeBasis, map_sub, map_smul, map_smul,
    map_smul, map_smul, inner_sub_right, inner_smul_right, inner_smul_right, inner_smul_right,
    inner_smul_right, inner_oneModeBasis_oneModeSqueezer, inner_oneModeBasis_oneModeSqueezer,
    inner_oneModeBasis_oneModeSqueezer]
  have h := congrArg (fun t : ℝ ↦ (t : ℂ)) (integral_ladder_sub s m n)
  push_cast at h ⊢; linear_combination h

private lemma oneModeSqueezer_oneModeBasis_mem_numberOpSqrt (s : ℝ) (n : ℕ) :
    oneModeSqueezer s (oneModeBasis n) ∈ (numberOpSqrt (H := ℂ)).domain := by
  rw [mem_numberOpSqrt_domain_iff, ← summable_nat_add_iff 1]
  let Ξ := oneModeSqueezer s
    (((Real.sqrt (1 + s ^ 2) : ℝ) : ℂ) •
        annihilOp (1 : ℂ) ⟨oneModeBasis n, oneModeBasis_mem_numberOpSqrt_domain n⟩ -
      (s : ℂ) • createOp (1 : ℂ) ⟨oneModeBasis n, oneModeBasis_mem_numberOpSqrt_domain n⟩)
  have hΞ : Summable (fun m : ℕ ↦ ‖Ξ m‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp Ξ).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  refine hΞ.congr fun m ↦ ?_
  have heq : annihilSector m (1 : ℂ) (oneModeSqueezer s (oneModeBasis n) (m + 1)) = Ξ m :=
    annihilSector_oneModeSqueezer_oneModeBasis s m n
  rw [← heq, norm_sq_annihilSector_one, Nat.cast_add, Nat.cast_one]

private lemma createOp_oneModeSqueezer_oneModeBasis_apply (s : ℝ) (m n : ℕ) :
    createOp (1 : ℂ)
        ⟨oneModeSqueezer s (oneModeBasis n), oneModeSqueezer_oneModeBasis_mem_numberOpSqrt s n⟩ m =
      (oneModeSqueezer s
        (((Real.sqrt (1 + s ^ 2) : ℝ) : ℂ) •
            createOp (1 : ℂ) ⟨oneModeBasis n, oneModeBasis_mem_numberOpSqrt_domain n⟩ -
          (s : ℂ) •
            annihilOp (1 : ℂ) ⟨oneModeBasis n, oneModeBasis_mem_numberOpSqrt_domain n⟩)) m := by
  have hrhs : (oneModeSqueezer s
        (((Real.sqrt (1 + s ^ 2) : ℝ) : ℂ) •
            createOp (1 : ℂ) ⟨oneModeBasis n, oneModeBasis_mem_numberOpSqrt_domain n⟩ -
          (s : ℂ) •
            annihilOp (1 : ℂ) ⟨oneModeBasis n, oneModeBasis_mem_numberOpSqrt_domain n⟩)) m =
      (((Real.sqrt (1 + s ^ 2) : ℝ) : ℂ) * (((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) *
          ((Real.sqrt (squeezeScale s) *
              ∫ x : ℝ, hermiteFunction m x *
                hermiteFunction (n + 1) (squeezeScale s * x) : ℝ) : ℂ)) -
        (s : ℂ) * (((Real.sqrt (n : ℝ) : ℝ) : ℂ) * ((Real.sqrt (squeezeScale s) *
            ∫ x : ℝ, hermiteFunction m x *
              hermiteFunction (n - 1) (squeezeScale s * x) : ℝ) : ℂ))) •
        symPow m (1 : ℂ) := by
    rw [apply_eq_inner_oneModeBasis_smul _ m, createOp_one_oneModeBasis, annihilOp_one_oneModeBasis,
      map_sub, map_smul, map_smul, map_smul, map_smul, inner_sub_right, inner_smul_right,
      inner_smul_right, inner_smul_right, inner_smul_right, inner_oneModeBasis_oneModeSqueezer,
      inner_oneModeBasis_oneModeSqueezer]
  rw [hrhs]
  have h := congrArg (fun t : ℝ ↦ (t : ℂ)) (integral_ladder_add s m n)
  push_cast at h
  let Φ : (numberOpSqrt (H := ℂ)).domain :=
    ⟨oneModeSqueezer s (oneModeBasis n), oneModeSqueezer_oneModeBasis_mem_numberOpSqrt s n⟩
  change createOp (1 : ℂ) Φ m = _
  cases m with
  | zero =>
    rw [createOp_apply_zero]
    simp only [Nat.cast_zero, Real.sqrt_zero, Complex.ofReal_zero, zero_mul] at h
    have h0 : ((Real.sqrt (1 + s ^ 2) : ℝ) : ℂ) * (((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) *
        ((Real.sqrt (squeezeScale s) *
            ∫ x : ℝ, hermiteFunction 0 x *
              hermiteFunction (n + 1) (squeezeScale s * x) : ℝ) : ℂ)) -
        (s : ℂ) * (((Real.sqrt (n : ℝ) : ℝ) : ℂ) * ((Real.sqrt (squeezeScale s) *
            ∫ x : ℝ, hermiteFunction 0 x *
              hermiteFunction (n - 1) (squeezeScale s * x) : ℝ) : ℂ)) =
        0 := by push_cast; linear_combination -h
    change (0 : SymSector ℂ 0) = _ • symPow 0 (1 : ℂ)
    rw [h0, zero_smul]
  | succ k =>
    rw [createOp_apply_succ,
      apply_eq_inner_oneModeBasis_smul (oneModeSqueezer s (oneModeBasis n)) k,
      map_smul, createSector_symPow_self, smul_smul, inner_oneModeBasis_oneModeSqueezer]
    congr 1
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at h ⊢
    push_cast; linear_combination h

private lemma annihil_create_oneModeSqueezer_basis_comb (s : ℝ) (m : ℕ) :
    let u : (numberOpSqrt (H := ℂ)).domain :=
      ⟨oneModeSqueezer (-s) (oneModeBasis m), oneModeSqueezer_oneModeBasis_mem_numberOpSqrt (-s) m⟩
    ((Real.sqrt (1 + s ^ 2) : ℝ) : ℂ) • createOp (1 : ℂ) u - (s : ℂ) • annihilOp (1 : ℂ) u =
        (oneModeSqueezer s).symm
          (createOp (1 : ℂ) ⟨oneModeBasis m, oneModeBasis_mem_numberOpSqrt_domain m⟩) ∧
      ((Real.sqrt (1 + s ^ 2) : ℝ) : ℂ) • annihilOp (1 : ℂ) u - (s : ℂ) • createOp (1 : ℂ) u =
        (oneModeSqueezer s).symm
          (annihilOp (1 : ℂ) ⟨oneModeBasis m, oneModeBasis_mem_numberOpSqrt_domain m⟩) := by
  intro u
  have han : annihilOp (1 : ℂ) u = oneModeSqueezer (-s)
      (((Real.sqrt (1 + s ^ 2) : ℝ) : ℂ) •
          annihilOp (1 : ℂ) ⟨oneModeBasis m, oneModeBasis_mem_numberOpSqrt_domain m⟩ +
        (s : ℂ) • createOp (1 : ℂ) ⟨oneModeBasis m, oneModeBasis_mem_numberOpSqrt_domain m⟩) := by
    refine symFock_ext fun k ↦ ?_
    change annihilSector k (1 : ℂ) (oneModeSqueezer (-s) (oneModeBasis m) (k + 1)) = _
    rw [annihilSector_oneModeSqueezer_oneModeBasis (-s) k m]
    simp [sub_eq_add_neg]
  have hcr : createOp (1 : ℂ) u = oneModeSqueezer (-s)
      (((Real.sqrt (1 + s ^ 2) : ℝ) : ℂ) •
          createOp (1 : ℂ) ⟨oneModeBasis m, oneModeBasis_mem_numberOpSqrt_domain m⟩ +
        (s : ℂ) • annihilOp (1 : ℂ) ⟨oneModeBasis m, oneModeBasis_mem_numberOpSqrt_domain m⟩) := by
    refine symFock_ext fun k ↦ ?_
    change createOp (1 : ℂ) ⟨oneModeSqueezer (-s) (oneModeBasis m),
      oneModeSqueezer_oneModeBasis_mem_numberOpSqrt (-s) m⟩ k = _
    rw [createOp_oneModeSqueezer_oneModeBasis_apply (-s) k m]
    simp [sub_eq_add_neg]
  have hsq : ((Real.sqrt (1 + s ^ 2) : ℝ) : ℂ) * ((Real.sqrt (1 + s ^ 2) : ℝ) : ℂ) -
      (s : ℂ) * (s : ℂ) = 1 := by
    norm_cast; rw [Real.mul_self_sqrt (by positivity)]; ring
  rw [oneModeSqueezer_symm, han, hcr, ← map_smul, ← map_smul, ← map_sub, ← map_smul, ← map_smul,
    ← map_sub]
  set c : ℂ := ((Real.sqrt (1 + s ^ 2) : ℝ) : ℂ)
  have hcomb (A B : SymFock ℂ) :
      c • (c • A + (s : ℂ) • B) - (s : ℂ) • (c • B + (s : ℂ) • A) = A := by
    calc c • (c • A + (s : ℂ) • B) - (s : ℂ) • (c • B + (s : ℂ) • A)
        = (c * c - (s : ℂ) * (s : ℂ)) • A := by module
      _ = A := by rw [hsq, one_smul]
  exact ⟨congrArg (oneModeSqueezer (-s)) (hcomb _ _), congrArg (oneModeSqueezer (-s)) (hcomb _ _)⟩

private lemma annihilSector_oneModeSqueezer_eq (s : ℝ) (Ψ : (numberOpSqrt (H := ℂ)).domain)
    (m : ℕ) :
    annihilSector m (1 : ℂ) (oneModeSqueezer s Ψ.1 (m + 1)) =
      (oneModeSqueezer s
        (((Real.sqrt (1 + s ^ 2) : ℝ) : ℂ) • annihilOp (1 : ℂ) Ψ -
          (s : ℂ) • createOp (1 : ℂ) Ψ)) m := by
  let u : (numberOpSqrt (H := ℂ)).domain :=
    ⟨oneModeSqueezer (-s) (oneModeBasis m), oneModeSqueezer_oneModeBasis_mem_numberOpSqrt (-s) m⟩
  have hcomb := (annihil_create_oneModeSqueezer_basis_comb s m).1
  rw [apply_eq_inner_oneModeBasis_smul (oneModeSqueezer s Ψ.1) (m + 1),
    apply_eq_inner_oneModeBasis_smul _ m, map_smul, annihilSector_symPow,
    inner_one_one_complex, mul_one, smul_smul]
  congr 1
  have hL : ((Real.sqrt ((m : ℝ) + 1) : ℝ) : ℂ) * ⟪oneModeBasis (m + 1), oneModeSqueezer s Ψ.1⟫_ℂ =
      ⟪(oneModeSqueezer s).symm
        (createOp (1 : ℂ) ⟨oneModeBasis m, oneModeBasis_mem_numberOpSqrt_domain m⟩), Ψ.1⟫_ℂ := by
    rw [createOp_one_oneModeBasis, map_smul, inner_smul_left, Complex.conj_ofReal,
      ← (oneModeSqueezer s).symm.inner_map_map, (oneModeSqueezer s).symm_apply_apply]
  have ha_eq := inner_annihilOp_eq_inner_createOp (1 : ℂ) Ψ u
  have hc_eq := inner_annihilOp_eq_inner_createOp (1 : ℂ) u Ψ
  have hu : oneModeSqueezer s u.1 = oneModeBasis m := by
    change oneModeSqueezer s (oneModeSqueezer (-s) (oneModeBasis m)) = oneModeBasis m
    rw [← oneModeSqueezer_symm, (oneModeSqueezer s).apply_symm_apply]
  change ⟪oneModeBasis (m + 1), oneModeSqueezer s Ψ.1⟫_ℂ * ((Real.sqrt ((m : ℝ) + 1) : ℝ) : ℂ) =
    ⟪oneModeBasis m, oneModeSqueezer s
      (((Real.sqrt (1 + s ^ 2) : ℝ) : ℂ) • annihilOp (1 : ℂ) Ψ -
        (s : ℂ) • createOp (1 : ℂ) Ψ)⟫_ℂ
  calc ⟪oneModeBasis (m + 1), oneModeSqueezer s Ψ.1⟫_ℂ * ((Real.sqrt ((m : ℝ) + 1) : ℝ) : ℂ)
      = ((Real.sqrt ((m : ℝ) + 1) : ℝ) : ℂ) * ⟪oneModeBasis (m + 1), oneModeSqueezer s Ψ.1⟫_ℂ :=
        mul_comm _ _
    _ = ⟪(oneModeSqueezer s).symm
          (createOp (1 : ℂ) ⟨oneModeBasis m, oneModeBasis_mem_numberOpSqrt_domain m⟩), Ψ.1⟫_ℂ :=
        hL
    _ = ⟪((Real.sqrt (1 + s ^ 2) : ℝ) : ℂ) • createOp (1 : ℂ) u -
          (s : ℂ) • annihilOp (1 : ℂ) u, Ψ.1⟫_ℂ := by rw [← hcomb]
    _ = ((Real.sqrt (1 + s ^ 2) : ℝ) : ℂ) * ⟪u.1, annihilOp (1 : ℂ) Ψ⟫_ℂ -
          (s : ℂ) * ⟪u.1, createOp (1 : ℂ) Ψ⟫_ℂ := by
        rw [inner_sub_left, inner_smul_left, inner_smul_left, Complex.conj_ofReal,
          Complex.conj_ofReal]
        change ((Real.sqrt (1 + s ^ 2) : ℝ) : ℂ) * ⟪createOp (1 : ℂ) u, Ψ.1⟫_ℂ -
            (s : ℂ) * ⟪annihilOp (1 : ℂ) u, Ψ.1⟫_ℂ = _
        rw [← inner_conj_symm (createOp (1 : ℂ) u) Ψ.1, ← ha_eq, inner_conj_symm, hc_eq]
    _ = ⟪oneModeBasis m, oneModeSqueezer s
          (((Real.sqrt (1 + s ^ 2) : ℝ) : ℂ) • annihilOp (1 : ℂ) Ψ -
            (s : ℂ) • createOp (1 : ℂ) Ψ)⟫_ℂ := by
        rw [← hu, (oneModeSqueezer s).inner_map_map, inner_sub_right, inner_smul_right,
          inner_smul_right]

/-- `oneModeSqueezer s` preserves `(numberOpSqrt (H := ℂ)).domain`. -/
theorem oneModeSqueezer_mem_numberOpSqrt_domain (s : ℝ) {Ψ : SymFock ℂ}
    (hΨ : Ψ ∈ (numberOpSqrt (H := ℂ)).domain) :
    oneModeSqueezer s Ψ ∈ (numberOpSqrt (H := ℂ)).domain := by
  rw [mem_numberOpSqrt_domain_iff, ← summable_nat_add_iff 1]
  let Ξ := oneModeSqueezer s
    (((Real.sqrt (1 + s ^ 2) : ℝ) : ℂ) • annihilOp (1 : ℂ) ⟨Ψ, hΨ⟩ -
      (s : ℂ) • createOp (1 : ℂ) ⟨Ψ, hΨ⟩)
  have hΞ : Summable (fun m : ℕ ↦ ‖Ξ m‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp Ξ).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  refine hΞ.congr fun m ↦ ?_
  have heq : annihilSector m (1 : ℂ) (oneModeSqueezer s Ψ (m + 1)) = Ξ m :=
    annihilSector_oneModeSqueezer_eq s ⟨Ψ, hΨ⟩ m
  rw [← heq, norm_sq_annihilSector_one, Nat.cast_add, Nat.cast_one]

/-- `(oneModeSqueezer s).symm` preserves `(numberOpSqrt (H := ℂ)).domain`. -/
theorem oneModeSqueezer_symm_mem_numberOpSqrt_domain (s : ℝ) {Ψ : SymFock ℂ}
    (hΨ : Ψ ∈ (numberOpSqrt (H := ℂ)).domain) :
    (oneModeSqueezer s).symm Ψ ∈ (numberOpSqrt (H := ℂ)).domain := by
  rw [oneModeSqueezer_symm]; exact oneModeSqueezer_mem_numberOpSqrt_domain (-s) hΨ

private lemma createOp_oneModeSqueezer_apply (s : ℝ) (Ψ : (numberOpSqrt (H := ℂ)).domain) (m : ℕ) :
    createOp (1 : ℂ)
        ⟨oneModeSqueezer s Ψ.1, oneModeSqueezer_mem_numberOpSqrt_domain s Ψ.2⟩ m =
      (oneModeSqueezer s
        (((Real.sqrt (1 + s ^ 2) : ℝ) : ℂ) • createOp (1 : ℂ) Ψ -
          (s : ℂ) • annihilOp (1 : ℂ) Ψ)) m := by
  let u : (numberOpSqrt (H := ℂ)).domain :=
    ⟨oneModeSqueezer (-s) (oneModeBasis m), oneModeSqueezer_oneModeBasis_mem_numberOpSqrt (-s) m⟩
  have hcomb := (annihil_create_oneModeSqueezer_basis_comb s m).2
  have hu : oneModeSqueezer s u.1 = oneModeBasis m := by
    change oneModeSqueezer s (oneModeSqueezer (-s) (oneModeBasis m)) = oneModeBasis m
    rw [← oneModeSqueezer_symm, (oneModeSqueezer s).apply_symm_apply]
  have ha_eq := inner_annihilOp_eq_inner_createOp (1 : ℂ) Ψ u
  have hc_eq := inner_annihilOp_eq_inner_createOp (1 : ℂ) u Ψ
  have hinner : ⟪annihilOp (1 : ℂ) ⟨oneModeBasis m, oneModeBasis_mem_numberOpSqrt_domain m⟩,
        oneModeSqueezer s Ψ.1⟫_ℂ =
      ⟪oneModeBasis m, oneModeSqueezer s
        (((Real.sqrt (1 + s ^ 2) : ℝ) : ℂ) • createOp (1 : ℂ) Ψ -
          (s : ℂ) • annihilOp (1 : ℂ) Ψ)⟫_ℂ := by
    calc ⟪annihilOp (1 : ℂ) ⟨oneModeBasis m, oneModeBasis_mem_numberOpSqrt_domain m⟩,
          oneModeSqueezer s Ψ.1⟫_ℂ
        = ⟪(oneModeSqueezer s).symm
            (annihilOp (1 : ℂ) ⟨oneModeBasis m, oneModeBasis_mem_numberOpSqrt_domain m⟩),
            Ψ.1⟫_ℂ := by
          rw [← (oneModeSqueezer s).symm.inner_map_map, (oneModeSqueezer s).symm_apply_apply]
      _ = ⟪((Real.sqrt (1 + s ^ 2) : ℝ) : ℂ) • annihilOp (1 : ℂ) u -
            (s : ℂ) • createOp (1 : ℂ) u, Ψ.1⟫_ℂ := by rw [← hcomb]
      _ = ((Real.sqrt (1 + s ^ 2) : ℝ) : ℂ) * ⟪u.1, createOp (1 : ℂ) Ψ⟫_ℂ -
            (s : ℂ) * ⟪u.1, annihilOp (1 : ℂ) Ψ⟫_ℂ := by
          rw [inner_sub_left, inner_smul_left, inner_smul_left, Complex.conj_ofReal,
            Complex.conj_ofReal]
          change ((Real.sqrt (1 + s ^ 2) : ℝ) : ℂ) * ⟪annihilOp (1 : ℂ) u, Ψ.1⟫_ℂ -
              (s : ℂ) * ⟪createOp (1 : ℂ) u, Ψ.1⟫_ℂ = _
          rw [hc_eq, ← inner_conj_symm (createOp (1 : ℂ) u) Ψ.1, ← ha_eq, inner_conj_symm]
      _ = ⟪oneModeBasis m, oneModeSqueezer s
            (((Real.sqrt (1 + s ^ 2) : ℝ) : ℂ) • createOp (1 : ℂ) Ψ -
              (s : ℂ) • annihilOp (1 : ℂ) Ψ)⟫_ℂ := by
          rw [← hu, (oneModeSqueezer s).inner_map_map, inner_sub_right, inner_smul_right,
            inner_smul_right]
  let Φ : (numberOpSqrt (H := ℂ)).domain :=
    ⟨oneModeSqueezer s Ψ.1, oneModeSqueezer_mem_numberOpSqrt_domain s Ψ.2⟩
  change createOp (1 : ℂ) Φ m = _
  rw [apply_eq_inner_oneModeBasis_smul (oneModeSqueezer s _) m, ← hinner]
  cases m with
  | zero =>
    rw [createOp_apply_zero, annihilOp_one_oneModeBasis_zero, inner_zero_left, zero_smul]
  | succ k =>
    rw [createOp_apply_succ, apply_eq_inner_oneModeBasis_smul (oneModeSqueezer s Ψ.1) k,
      map_smul, createSector_symPow_self, smul_smul, annihilOp_one_oneModeBasis_succ,
      inner_smul_left, Complex.conj_ofReal]
    congr 1; ring

/-- Exact annihilation intertwining `a(1) (U_s Ψ) = U_s (√(1 + s²) a(1) Ψ - s a^*(1) Ψ)`. -/
theorem annihilOp_one_oneModeSqueezer (s : ℝ) (Ψ : (numberOpSqrt (H := ℂ)).domain) :
    annihilOp (1 : ℂ)
        ⟨oneModeSqueezer s Ψ.1, oneModeSqueezer_mem_numberOpSqrt_domain s Ψ.2⟩ =
      oneModeSqueezer s
        (((Real.sqrt (1 + s ^ 2) : ℝ) : ℂ) • annihilOp (1 : ℂ) Ψ -
          (s : ℂ) • createOp (1 : ℂ) Ψ) :=
  symFock_ext (annihilSector_oneModeSqueezer_eq s Ψ)

/-- Exact creation intertwining `a^*(1) (U_s Ψ) = U_s (√(1 + s²) a^*(1) Ψ - s a(1) Ψ)`. -/
theorem createOp_one_oneModeSqueezer (s : ℝ) (Ψ : (numberOpSqrt (H := ℂ)).domain) :
    createOp (1 : ℂ)
        ⟨oneModeSqueezer s Ψ.1, oneModeSqueezer_mem_numberOpSqrt_domain s Ψ.2⟩ =
      oneModeSqueezer s
        (((Real.sqrt (1 + s ^ 2) : ℝ) : ℂ) • createOp (1 : ℂ) Ψ -
          (s : ℂ) • annihilOp (1 : ℂ) Ψ) :=
  symFock_ext (createOp_oneModeSqueezer_apply s Ψ)

/-- **Exact Bogoliubov conjugation of the annihilation operator**:
`U_s a(1) U_s⁻¹ Ψ = √(1 + s²) a(1) Ψ + s a^*(1) Ψ` on `(numberOpSqrt (H := ℂ)).domain`. -/
theorem oneModeSqueezer_annihilOp_one (s : ℝ) (Ψ : (numberOpSqrt (H := ℂ)).domain) :
    oneModeSqueezer s
        (annihilOp (1 : ℂ)
          ⟨(oneModeSqueezer s).symm Ψ.1, oneModeSqueezer_symm_mem_numberOpSqrt_domain s Ψ.2⟩) =
      ((Real.sqrt (1 + s ^ 2) : ℝ) : ℂ) • annihilOp (1 : ℂ) Ψ +
        (s : ℂ) • createOp (1 : ℂ) Ψ := by
  have hsub : (⟨(oneModeSqueezer s).symm Ψ.1,
      oneModeSqueezer_symm_mem_numberOpSqrt_domain s Ψ.2⟩ : (annihilOp (1 : ℂ)).domain) =
      ⟨oneModeSqueezer (-s) Ψ.1, oneModeSqueezer_mem_numberOpSqrt_domain (-s) Ψ.2⟩ :=
    Subtype.ext (by simp [oneModeSqueezer_symm])
  rw [hsub, annihilOp_one_oneModeSqueezer (-s) Ψ, ← oneModeSqueezer_symm s,
    (oneModeSqueezer s).apply_symm_apply, neg_sq]
  simp [sub_eq_add_neg]

/-- **Exact Bogoliubov conjugation of the creation operator**:
`U_s a^*(1) U_s⁻¹ Ψ = √(1 + s²) a^*(1) Ψ + s a(1) Ψ` on `(numberOpSqrt (H := ℂ)).domain`. -/
theorem oneModeSqueezer_createOp_one (s : ℝ) (Ψ : (numberOpSqrt (H := ℂ)).domain) :
    oneModeSqueezer s
        (createOp (1 : ℂ)
          ⟨(oneModeSqueezer s).symm Ψ.1, oneModeSqueezer_symm_mem_numberOpSqrt_domain s Ψ.2⟩) =
      ((Real.sqrt (1 + s ^ 2) : ℝ) : ℂ) • createOp (1 : ℂ) Ψ +
        (s : ℂ) • annihilOp (1 : ℂ) Ψ := by
  have hsub : (⟨(oneModeSqueezer s).symm Ψ.1,
      oneModeSqueezer_symm_mem_numberOpSqrt_domain s Ψ.2⟩ : (createOp (1 : ℂ)).domain) =
      ⟨oneModeSqueezer (-s) Ψ.1, oneModeSqueezer_mem_numberOpSqrt_domain (-s) Ψ.2⟩ :=
    Subtype.ext (by simp [oneModeSqueezer_symm])
  rw [hsub, createOp_one_oneModeSqueezer (-s) Ψ, ← oneModeSqueezer_symm s,
    (oneModeSqueezer s).apply_symm_apply, neg_sq]
  simp [sub_eq_add_neg]

private lemma add_one_pow_le_two_pow (k n : ℕ) :
    ((n : ℝ) + 1) ^ k ≤ (2 : ℝ) ^ k * ((n : ℝ) ^ k + 1) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp only [Nat.cast_zero, zero_add, one_pow]
    have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    nlinarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) k, pow_nonneg (le_refl (0 : ℝ)) k]
  · have hle : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith [Nat.one_le_cast (α := ℝ).mpr hn]
    calc ((n : ℝ) + 1) ^ k ≤ (2 * (n : ℝ)) ^ k := pow_le_pow_left₀ (by positivity) hle k
      _ = (2 : ℝ) ^ k * (n : ℝ) ^ k := mul_pow 2 (n : ℝ) k
      _ ≤ (2 : ℝ) ^ k * ((n : ℝ) ^ k + 1) := by gcongr; linarith

private lemma mem_numberOpPowDomain_succ_of_annihilOp_mem (k : ℕ) {Φ : SymFock ℂ}
    (h1 : Φ ∈ (numberOpSqrt (H := ℂ)).domain)
    (hk : annihilOp (1 : ℂ) ⟨Φ, h1⟩ ∈ numberOpPowDomain k) :
    Φ ∈ numberOpPowDomain (k + 1) := by
  rw [mem_numberOpPowDomain_iff, ← summable_nat_add_iff 1]
  have hs0 : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) * ‖Φ (n + 1)‖ ^ 2) :=
    ((summable_nat_add_iff 1).mpr ((mem_numberOpSqrt_domain_iff Φ).mp h1)).congr fun n ↦ by
      push_cast; rfl
  have hsk : Summable (fun n : ℕ ↦ (n : ℝ) ^ k * (((n : ℝ) + 1) * ‖Φ (n + 1)‖ ^ 2)) :=
    ((mem_numberOpPowDomain_iff k _).mp hk).congr fun n ↦ by
      change (n : ℝ) ^ k * ‖annihilSector n (1 : ℂ) (Φ (n + 1))‖ ^ 2 = _
      rw [norm_sq_annihilSector_one]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    ((hsk.add hs0).mul_left ((2 : ℝ) ^ k))
  rw [Nat.cast_add, Nat.cast_one, pow_succ]
  nlinarith [mul_le_mul_of_nonneg_right (add_one_pow_le_two_pow k n)
    (mul_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1) (sq_nonneg ‖Φ (n + 1)‖))]

/-- **Higher number-domain invariance**: `oneModeSqueezer s` preserves `numberOpPowDomain k` for
every `k : ℕ` and every `s : ℝ`. -/
theorem oneModeSqueezer_mem_numberOpPowDomain (k : ℕ) (s : ℝ) {Ψ : SymFock ℂ}
    (hΨ : Ψ ∈ numberOpPowDomain k) : oneModeSqueezer s Ψ ∈ numberOpPowDomain k := by
  induction k generalizing Ψ with
  | zero => rw [numberOpPowDomain_zero_eq_top]; exact Submodule.mem_top
  | succ k ih =>
    have h1 : Ψ ∈ (numberOpSqrt (H := ℂ)).domain :=
      numberOpPowDomain_le_numberOpSqrt (Nat.succ_le_succ (Nat.zero_le k)) hΨ
    refine mem_numberOpPowDomain_succ_of_annihilOp_mem k
      (oneModeSqueezer_mem_numberOpSqrt_domain s h1) ?_
    rw [annihilOp_one_oneModeSqueezer s ⟨Ψ, h1⟩]
    exact ih ((numberOpPowDomain k).sub_mem
      ((numberOpPowDomain k).smul_mem _ (annihilOp_mem_numberOpPowDomain k (1 : ℂ) hΨ))
      ((numberOpPowDomain k).smul_mem _ (createOp_mem_numberOpPowDomain k (1 : ℂ) hΨ)))

end ConjugationAndDomains

end SymmetricFock
