/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.Fourier.Hardy.BrownHalmos
public import TauCeti.Analysis.Fourier.Hardy.Multiplier
import Mathlib.Algebra.Polynomial.Roots
import TauCeti.Analysis.Fourier.Uniqueness
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.FiniteSection.Compact

/-!
# Hardy-Valued Hankel Operators, Yoshino Identities, and Kronecker's Theorem

This module develops the operator theory of Hankel operators on the boundary Hardy space
`TauCeti.HardySpace` ($H^2(\mathbb{T})$ on `UnitAddCircle`) under standard Lean axioms, connecting
the orthogonal-complement-valued Hankel operator `TauCeti.hankel` ($H^2 \to (H^2)^\perp$) with its
Hardy-valued counterpart $H_a := J (1 - P) M_a|_{H^2} : H^2 \to H^2$ via `TauCeti.hardyFlip`,
proving Yoshino's Toeplitz–Hankel identities, compact Toeplitz semicommutator rigidity, and
Kronecker's finite-rank characterization.

## Main declarations

* `AddCircle.lpInftyToLpTwo`, `AddCircle.mem_hardyMultiplierAlgebra_iff_mem_hardySubmodule`,
  `AddCircle.star_mul_self_eq_algebraMap_sq_of_ae_norm_eq`: contractive inclusion
  $L^\infty(\mathbb{T}) \hookrightarrow L^2(\mathbb{T})$ and $H^\infty = H^2 \cap L^\infty$.
* `AddCircle.hardyHankel`, `AddCircle.norm_hardyHankel`, `AddCircle.hardyHankel_eq_zero_iff`,
  `AddCircle.inner_hardyBasis_hardyHankel_hardyBasis`,
  `AddCircle.isCompactOperator_hardyHankel_iff`, `AddCircle.hasFiniteRange_hardyHankel_iff`.
* `AddCircle.adjoint_hankel_comp_hankel_eq_toeplitz_sub`,
  `AddCircle.adjoint_hardyHankel_comp_hardyHankel_eq_toeplitz_sub`,
  `AddCircle.adjoint_toeplitz_comp_self_add_adjoint_hardyHankel_comp_self`: Yoshino's identities.
* `AddCircle.not_finiteDimensional_hardySpace`, `AddCircle.tendsto_compact_hardyBasis`,
  `AddCircle.tendsto_hankel_hardyBasis`, `AddCircle.eq_mul_of_isCompactOperator_toeplitz_sub_comp`.
* `AddCircle.IsRationalCircleFunction`,
  `AddCircle.hasFiniteRange_hankel_iff_isRationalCircleFunction`,
  `AddCircle.hasFiniteRange_hardyHankel_iff_isRationalCircleFunction`,
  `AddCircle.hardyHankel_fourierLp_neg_ne_zero`,
  `AddCircle.hasFiniteRange_hardyHankel_fourierLp_neg`: Kronecker's theorem and witnesses.
-/

public section
noncomputable section
open Filter MeasureTheory Topology
open scoped ENNReal InnerProductSpace

namespace AddCircle
open TauCeti

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)

/-! ### Contractive embedding `L^∞ → L^2` and `H^∞ = H^2 ∩ L^∞` -/
section LpInftyToLpTwo
private lemma norm_toLp_two_le (a : Lp ℂ ∞ μT) :
    ‖((Lp.memLp a).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ ∞)).toLp a‖ ≤ ‖a‖ := by
  rw [Lp.norm_toLp]
  have hle : eLpNorm (⇑a) 2 μT ≤ eLpNorm (⇑a) ∞ μT * μT Set.univ ^ (1 / (2 : ℝ≥0∞).toReal -
      1 / (∞ : ℝ≥0∞).toReal) :=
    eLpNorm_le_eLpNorm_mul_rpow_measure_univ le_top (Lp.aestronglyMeasurable a)
  rw [measure_univ, ENNReal.one_rpow, mul_one, ← MeasureTheory.Lp.eNorm_def] at hle
  exact (ENNReal.toReal_mono eNorm_ne_top hle).trans_eq (toReal_eNorm a)

/-- The canonical contractive inclusion $L^\infty(\mathbb{T}) \hookrightarrow L^2(\mathbb{T})$ on
`UnitAddCircle`. -/
def lpInftyToLpTwo : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) →L[ℂ]
    Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) :=
  LinearMap.mkContinuous
    { toFun a := ((Lp.memLp a).mono_exponent le_top).toLp a
      map_add' a b := Lp.ext <| by
        filter_upwards [((Lp.memLp (a + b)).mono_exponent le_top).coeFn_toLp,
          Lp.coeFn_add (((Lp.memLp a).mono_exponent le_top).toLp a)
            (((Lp.memLp b).mono_exponent le_top).toLp b),
          ((Lp.memLp a).mono_exponent le_top).coeFn_toLp,
          ((Lp.memLp b).mono_exponent le_top).coeFn_toLp,
          Lp.coeFn_add a b] with t h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply]
      map_smul' c a := Lp.ext <| by
        filter_upwards [((Lp.memLp (c • a)).mono_exponent le_top).coeFn_toLp,
          Lp.coeFn_smul c (((Lp.memLp a).mono_exponent le_top).toLp a),
          ((Lp.memLp a).mono_exponent le_top).coeFn_toLp,
          Lp.coeFn_smul c a] with t h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply] }
    1 fun a ↦ (one_mul ‖a‖).symm ▸ norm_toLp_two_le a

/-- Almost-everywhere agreement of `AddCircle.lpInftyToLpTwo` with the $L^\infty$ class. -/
theorem coeFn_lpInftyToLpTwo (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    ⇑(lpInftyToLpTwo a) =ᵐ[AddCircle.haarAddCircle (T := 1)] ⇑a :=
  ((Lp.memLp a).mono_exponent le_top).coeFn_toLp

/-- Contractive bound `‖lpInftyToLpTwo a‖ ≤ ‖a‖` for $L^\infty(\mathbb{T}) \hookrightarrow L^2$. -/
theorem norm_lpInftyToLpTwo_le (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    ‖lpInftyToLpTwo a‖ ≤ ‖a‖ := norm_toLp_two_le a

/-- Embedding $L^\infty(\mathbb{T})$ into $L^2(\mathbb{T})$ preserves all Fourier coefficients. -/
@[simp] theorem fourierCoeff_lpInftyToLpTwo
    (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (n : ℤ) :
    fourierCoeff (lpInftyToLpTwo a) n = fourierCoeff a n :=
  congrFun (fourierCoeff_congr_ae (coeFn_lpInftyToLpTwo a)) n

/-- Embedding $L^\infty(\mathbb{T})$ into $L^2(\mathbb{T})$ is injective. -/
theorem lpInftyToLpTwo_injective : Function.Injective lpInftyToLpTwo := fun a b hab ↦
  Lp.ext <| (coeFn_lpInftyToLpTwo a).symm.trans ((Lp.ext_iff.mp hab).trans (coeFn_lpInftyToLpTwo b))

private lemma smul_coe_hardyBasis_eq_fourierLp_smul (a : Lp ℂ ∞ μT) (k : ℕ) :
    (a • (hardyBasis k : Lp ℂ 2 μT)) = fourierLp (T := 1) ∞ (k : ℤ) • lpInftyToLpTwo a :=
  Lp.ext <| by
    filter_upwards [Lp.coeFn_lpSMul (r := 2) a (hardyBasis k : Lp ℂ 2 μT),
      coeFn_fourierLp (T := 1) 2 (k : ℤ),
      coeFn_fourierLp_smul (T := 1) (k : ℤ) (lpInftyToLpTwo a),
      coeFn_lpInftyToLpTwo a] with t h1 h2 h3 h4
    rw [h1, Pi.smul_apply', coe_hardyBasis, coe_fourierBasis, h2, h3, h4, smul_eq_mul, mul_comm]

/-- Identification $H^\infty(\mathbb{T}) = H^2(\mathbb{T}) \cap L^\infty(\mathbb{T})$: an $L^\infty$
symbol belongs to `TauCeti.hardyMultiplierAlgebra` iff its $L^2$ class lies in `hardySubmodule`. -/
theorem mem_hardyMultiplierAlgebra_iff_mem_hardySubmodule
    (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    a ∈ hardyMultiplierAlgebra ↔ lpInftyToLpTwo a ∈ hardySubmodule := by
  rw [mem_hardyMultiplierAlgebra_iff, mem_hardySubmodule_iff]
  simp only [fourierCoeff_lpInftyToLpTwo]

/-- A symbol `a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))` of a.e. constant modulus `c` satisfies
`star a * a = algebraMap ℂ _ ((c ^ 2 : ℝ) : ℂ)` in $L^\infty(\mathbb{T})$. -/
theorem star_mul_self_eq_algebraMap_sq_of_ae_norm_eq
    {a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} {c : ℝ}
    (ha : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), ‖a t‖ = c) :
    star a * a = algebraMap ℂ (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) ((c ^ 2 : ℝ) : ℂ) :=
  Lp.ext <| by
    filter_upwards [Lp.coeFn_mul (star a) a, Lp.coeFn_star a,
      Lp.coeFn_algebraMap (R := ℂ) (μ := μT) ((c ^ 2 : ℝ) : ℂ), ha] with t hmul hstar halg hnorm
    rw [hmul, Pi.mul_apply, hstar, Pi.star_apply, halg, Algebra.algebraMap_self_apply,
      RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← hnorm]

end LpInftyToLpTwo

/-! ### Hardy-valued Hankel operators and Yoshino identities -/

section HardyHankel

private lemma norm_hardyFlip_comp_hankel_le (a : Lp ℂ ∞ μT) :
    ‖(hardyFlip : ↥hardySubmoduleᗮ →L[ℂ] HardySpace) ∘L hankel a‖ ≤ ‖a‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun f ↦ ?_
  change ‖hardyFlip (hankel a f)‖ ≤ ‖a‖ * ‖f‖
  rw [LinearIsometryEquiv.norm_map]
  exact (ContinuousLinearMap.le_opNorm _ f).trans
    (mul_le_mul_of_nonneg_right (norm_hankel_le a) (norm_nonneg f))

/-- The Hardy-valued Hankel operator $H_a = J (1 - P) M_a|_{H^2} : H^2 \to H^2$, obtained by
postcomposing `TauCeti.hankel a` with the canonical flip unitary `TauCeti.hardyFlip`. -/
def hardyHankel :
    Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) →L[ℂ] HardySpace →L[ℂ] HardySpace :=
  LinearMap.mkContinuous
    { toFun a := (hardyFlip : ↥hardySubmoduleᗮ →L[ℂ] HardySpace) ∘L hankel a
      map_add' a b := by rw [map_add, ContinuousLinearMap.comp_add]
      map_smul' c a := by rw [map_smul, ContinuousLinearMap.comp_smul, RingHom.id_apply] }
    1 fun a ↦ (one_mul ‖a‖).symm ▸ norm_hardyFlip_comp_hankel_le a

/-- Operator-level characterization of `AddCircle.hardyHankel` as `hardyFlip ∘L hankel a`. -/
theorem hardyHankel_def (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    hardyHankel a = (hardyFlip : ↥hardySubmoduleᗮ →L[ℂ] HardySpace) ∘L hankel a := (rfl)

/-- Pointwise evaluation of `AddCircle.hardyHankel`. -/
@[simp, grind =] theorem hardyHankel_apply
    (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (f : HardySpace) :
    hardyHankel a f = hardyFlip (hankel a f) := (rfl)

/-- `hardyHankel a` and `hankel a` have equal operator norms. -/
@[simp] theorem norm_hardyHankel (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    ‖hardyHankel a‖ = ‖hankel a‖ := by
  refine le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (hankel a)) fun f ↦ ?_)
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (hardyHankel a)) fun f ↦ ?_)
  · rw [hardyHankel_apply, LinearIsometryEquiv.norm_map]
    exact ContinuousLinearMap.le_opNorm (hankel a) f
  · simpa only [hardyHankel_apply, LinearIsometryEquiv.norm_map] using
      ContinuousLinearMap.le_opNorm (hardyHankel a) f

/-- The operator norm of `hardyHankel a` is bounded above by `‖a‖`. -/
theorem norm_hardyHankel_le (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    ‖hardyHankel a‖ ≤ ‖a‖ := (norm_hardyHankel a).le.trans (norm_hankel_le a)

/-- Constant symbols induce the zero Hardy-valued Hankel operator. -/
@[simp] theorem hardyHankel_const (c : ℂ) :
    hardyHankel (Lp.const ∞ (AddCircle.haarAddCircle (T := 1)) c) = 0 := by
  rw [hardyHankel_def, hankel_const, ContinuousLinearMap.comp_zero]

/-- Scalar algebra-map symbols induce the zero Hardy-valued Hankel operator. -/
@[simp] theorem hardyHankel_algebraMap (c : ℂ) :
    hardyHankel (algebraMap ℂ (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) c) = 0 := by
  rw [Lp.algebraMap_eq_const, Algebra.algebraMap_self_apply, hardyHankel_const]

/-- `hardyHankel a = 0` if and only if all negative Fourier coefficients of `a` vanish. -/
theorem hardyHankel_eq_zero_iff (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    hardyHankel a = 0 ↔ ∀ n : ℤ, n < 0 → fourierCoeff a n = 0 := by
  rw [← hankel_eq_zero_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [hardyHankel_def, h, ContinuousLinearMap.comp_zero]⟩
  ext f : 1; rw [zero_apply]
  have hf := DFunLike.congr_fun h f
  simp only [hardyHankel_apply, zero_apply] at hf
  exact hardyFlip.injective (hf.trans (map_zero hardyFlip).symm)

/-- Matrix entries of `hardyHankel a` in the Hardy basis equal `â(-i - 1 - j)`. -/
theorem inner_hardyBasis_hardyHankel_hardyBasis
    (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (i j : ℕ) :
    ⟪hardyBasis i, hardyHankel a (hardyBasis j)⟫_ℂ = fourierCoeff a (-(i : ℤ) - 1 - j) := by
  rw [hardyHankel_apply, ← hardyFlip_negativeHardyBasis i, hardyFlip.inner_map_map,
    inner_negativeHardyBasis_hankel_hardyBasis]

/-- `hardyHankel a` is compact if and only if `hankel a` is compact. -/
theorem isCompactOperator_hardyHankel_iff (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    IsCompactOperator (hardyHankel a) ↔ IsCompactOperator (hankel a) := by
  rw [hardyHankel_def]
  refine ⟨fun h ↦ ?_, fun h ↦ h.clm_comp (hardyFlip : ↥hardySubmoduleᗮ →L[ℂ] HardySpace)⟩
  have hcomp := h.clm_comp (hardyFlip.symm : HardySpace →L[ℂ] ↥hardySubmoduleᗮ)
  have heq : (⇑(hardyFlip.symm : HardySpace →L[ℂ] ↥hardySubmoduleᗮ) ∘
      ⇑((hardyFlip : ↥hardySubmoduleᗮ →L[ℂ] HardySpace) ∘L hankel a)) = ⇑(hankel a) :=
    funext fun f ↦ by simp
  rwa [heq] at hcomp

/-- `hardyHankel a` has finite-dimensional range iff `hankel a` has finite-dimensional range. -/
theorem hasFiniteRange_hardyHankel_iff (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    (hardyHankel a : HardySpace →ₗ[ℂ] HardySpace).HasFiniteRange ↔
      (hankel a : HardySpace →ₗ[ℂ] ↥hardySubmoduleᗮ).HasFiniteRange := by
  rw [hardyHankel_def]
  constructor <;> intro h <;> rw [LinearMap.hasFiniteRange_iff_range] at h ⊢
  · have hr : (hankel a : HardySpace →ₗ[ℂ] ↥hardySubmoduleᗮ).range =
        (((hardyFlip : ↥hardySubmoduleᗮ →L[ℂ] HardySpace) ∘L hankel a :
            HardySpace →L[ℂ] HardySpace) : HardySpace →ₗ[ℂ] HardySpace).range.map
          (hardyFlip.symm : HardySpace →ₗ[ℂ] ↥hardySubmoduleᗮ) := by
      ext y; constructor
      · rintro ⟨f, rfl⟩; exact ⟨hardyFlip (hankel a f), ⟨f, rfl⟩, by simp⟩
      · rintro ⟨_, ⟨f, rfl⟩, rfl⟩; exact ⟨f, by simp⟩
    rw [hr]; exact h.map _
  · have hr : (((hardyFlip : ↥hardySubmoduleᗮ →L[ℂ] HardySpace) ∘L hankel a :
          HardySpace →L[ℂ] HardySpace) : HardySpace →ₗ[ℂ] HardySpace).range =
        (hankel a : HardySpace →ₗ[ℂ] ↥hardySubmoduleᗮ).range.map
          (hardyFlip : ↥hardySubmoduleᗮ →ₗ[ℂ] HardySpace) := by
      ext y; constructor
      · rintro ⟨f, rfl⟩; exact ⟨hankel a f, ⟨f, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨f, rfl⟩, rfl⟩; exact ⟨f, rfl⟩
    rw [hr]; exact h.map _

/-- `hardyHankel` agrees with `hankel` in `H^* ∘ H` products because `hardyFlip` is unitary. -/
theorem adjoint_hardyHankel_comp_hardyHankel
    (a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    ContinuousLinearMap.adjoint (hardyHankel a) ∘L hardyHankel b =
      ContinuousLinearMap.adjoint (hankel a) ∘L hankel b := by
  refine ContinuousLinearMap.ext fun g ↦ ext_inner_left ℂ fun f ↦ ?_
  have hL : ⟪f, (ContinuousLinearMap.adjoint (hardyHankel a) ∘L hardyHankel b) g⟫_ℂ =
      ⟪hardyFlip (hankel a f), hardyFlip (hankel b g)⟫_ℂ :=
    ContinuousLinearMap.adjoint_inner_right (hardyHankel a) f (hardyHankel b g)
  have hR : ⟪f, (ContinuousLinearMap.adjoint (hankel a) ∘L hankel b) g⟫_ℂ =
      ⟪hankel a f, hankel b g⟫_ℂ :=
    ContinuousLinearMap.adjoint_inner_right (hankel a) f (hankel b g)
  rw [hL, hR, hardyFlip.inner_map_map]

/-- Yoshino's identity for `TauCeti.hankel`: `H_ψ^* H_φ = T_{conj ψ * φ} - T_{conj ψ} T_φ`. -/
theorem adjoint_hankel_comp_hankel_eq_toeplitz_sub
    (ψ φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    ContinuousLinearMap.adjoint (hankel ψ) ∘L hankel φ =
      toeplitz (star ψ * φ) - toeplitz (star ψ) ∘L toeplitz φ := by
  have h := toeplitz_comp_sub_toeplitz (star ψ) φ; rw [star_star] at h; ext f : 1
  have hf := DFunLike.congr_fun h f; simp only [sub_apply, neg_apply] at hf
  calc (ContinuousLinearMap.adjoint (hankel ψ) ∘L hankel φ) f
      = -(-(ContinuousLinearMap.adjoint (hankel ψ) ∘L hankel φ) f) := (neg_neg _).symm
    _ = -((toeplitz (star ψ) ∘L toeplitz φ) f - toeplitz (star ψ * φ) f) := by rw [← hf]
    _ = (toeplitz (star ψ * φ) - toeplitz (star ψ) ∘L toeplitz φ) f := by rw [neg_sub, sub_apply]

/-- Yoshino's identity for `hardyHankel`: `H_ψ^* H_φ = T_{conj ψ * φ} - T_{conj ψ} T_φ`. -/
theorem adjoint_hardyHankel_comp_hardyHankel_eq_toeplitz_sub
    (ψ φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    ContinuousLinearMap.adjoint (hardyHankel ψ) ∘L hardyHankel φ =
      toeplitz (star ψ * φ) - toeplitz (star ψ) ∘L toeplitz φ := by
  rw [adjoint_hardyHankel_comp_hardyHankel, adjoint_hankel_comp_hankel_eq_toeplitz_sub]

/-- Pythagorean Toeplitz–Hankel identity: `T_φ^* T_φ + H_φ^* H_φ = T_{|φ|^2}` on `HardySpace`. -/
theorem adjoint_toeplitz_comp_self_add_adjoint_hardyHankel_comp_self
    (φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    ContinuousLinearMap.adjoint (toeplitz φ) ∘L toeplitz φ +
        ContinuousLinearMap.adjoint (hardyHankel φ) ∘L hardyHankel φ =
      toeplitz (star φ * φ) := by
  rw [adjoint_toeplitz, adjoint_hardyHankel_comp_hardyHankel_eq_toeplitz_sub]; abel

end HardyHankel

/-! ### Infinite-dimensionality, strong basis decay, and compact Toeplitz semicommutators -/

section DecayAndDouglas

/-- The boundary Hardy space `TauCeti.HardySpace` is infinite-dimensional over `ℂ`. -/
theorem not_finiteDimensional_hardySpace : ¬ FiniteDimensional ℂ HardySpace :=
  fun _ ↦ Module.Finite.not_linearIndependent_of_infinite _
    hardyBasis.orthonormal.linearIndependent

/-- Every compact operator from `HardySpace` maps the Hardy orthonormal basis strongly to zero. -/
theorem tendsto_compact_hardyBasis {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {K : HardySpace →L[ℂ] E} (hK : IsCompactOperator K) :
    Tendsto (fun n : ℕ ↦ K (hardyBasis n)) atTop (𝓝 0) := by
  refine (hardyBasis.tendsto_compact_comp_finiteReflection_apply K hK (hardyBasis 0)).congr
    fun n ↦ ?_
  have h0 : hardyBasis 0 = hardyBasis ((0 : Fin (n + 1)) : ℕ) := rfl
  rw [h0, HilbertBasis.finiteReflection_basis, Fin.val_rev, Fin.val_zero,
    Nat.zero_add, Nat.add_sub_cancel]

/-- Every Hankel operator maps the Hardy orthonormal basis strongly to zero. -/
theorem tendsto_hankel_hardyBasis (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    Tendsto (fun n : ℕ ↦ hankel a (hardyBasis n)) atTop (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero, Metric.tendsto_nhds, Real.dist_eq, abs_norm, eventually_atTop]
  intro ε hε
  let a2 : Lp ℂ 2 μT := lpInftyToLpTwo a
  obtain ⟨s, hs⟩ := Metric.tendsto_atTop.mp
    ((fourierBasis (T := 1)).hasSum_repr a2) (ε / 2) (by positivity)
  let p : Lp ℂ 2 μT := ∑ m ∈ s, (fourierBasis (T := 1)).repr a2 m • fourierBasis m
  have hp_dist : ‖a2 - p‖ < ε := by
    have hlt : dist p a2 < ε := lt_trans (hs s le_rfl) (half_lt_self hε)
    rwa [dist_comm, dist_eq_norm] at hlt
  have hp_mem : p ∈ Submodule.span ℂ (Set.range (fourierBasis (T := 1))) :=
    Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp (eventually_fourierLp_smul_mem_hardySubmodule hp_mem)
  obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le (le_max_right N0 0)
  refine ⟨N, fun k hk ↦ ?_⟩
  have hkill : hardySubmoduleᗮ.orthogonalProjectionOnto
      (fourierLp (T := 1) ∞ (k : ℤ) • p : Lp ℂ 2 μT) = 0 :=
    Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero (hN0 (k : ℤ) (by omega))
  have hsub : hankel a (hardyBasis k) =
      hardySubmoduleᗮ.orthogonalProjectionOnto (fourierLp (T := 1) ∞ (k : ℤ) • (a2 - p)) := by
    rw [hankel_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply, Lp.multiplicationOperator_apply,
      smul_coe_hardyBasis_eq_fourierLp_smul]
    have hlin : (fourierLp (T := 1) ∞ (k : ℤ) • (a2 - p) : Lp ℂ 2 μT) =
        fourierLp (T := 1) ∞ (k : ℤ) • a2 - fourierLp (T := 1) ∞ (k : ℤ) • p := by
      simp only [← Lp.multiplicationOperator_apply, map_sub]
    rw [hlin, map_sub, hkill, sub_zero]
  rw [hsub]
  calc ‖hardySubmoduleᗮ.orthogonalProjectionOnto (fourierLp (T := 1) ∞ (k : ℤ) • (a2 - p))‖
      ≤ ‖(fourierLp (T := 1) ∞ (k : ℤ) • (a2 - p) : Lp ℂ 2 μT)‖ :=
        hardySubmoduleᗮ.norm_orthogonalProjectionOnto_apply_le _
    _ = ‖a2 - p‖ := by
        rw [← Lp.multiplicationOperator_apply]
        exact Lp.norm_multiplicationOperator_apply_of_ae_norm_eq_one
          (ae_norm_fourierLp_eq_one ∞ (k : ℤ)) _
    _ < ε := hp_dist

private lemma toeplitz_sub_eq_sub_adjoint_hankel_apply (a b c : Lp ℂ ∞ μT) (f : HardySpace) :
    toeplitz (c - a * b) f = (toeplitz c - toeplitz a ∘L toeplitz b) f -
      (ContinuousLinearMap.adjoint (hankel (star a)) ∘L hankel b) f := by
  have h0 := congrArg (fun T : HardySpace →L[ℂ] HardySpace ↦ T f) (toeplitz_comp_sub_toeplitz a b)
  simp only [sub_apply, neg_apply] at h0
  rw [map_sub, sub_apply, ← neg_eq_iff_eq_neg.mpr h0, neg_sub]
  exact (sub_sub_sub_cancel_right _ _ _).symm

private lemma tendsto_inner_hardyBasis_of_tendsto {u : ℕ → HardySpace}
    (hu : Tendsto u atTop (𝓝 0)) (i : ℕ) :
    Tendsto (fun n : ℕ ↦ ⟪hardyBasis (n + i), u n⟫_ℂ) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by simpa only [norm_zero] using hu.norm)
  calc ‖⟪hardyBasis (n + i), u n⟫_ℂ‖ ≤ ‖hardyBasis (n + i)‖ * ‖u n‖ := norm_inner_le_norm _ _
    _ = ‖u n‖ := by rw [hardyBasis.orthonormal.1 (n + i), one_mul]

private lemma tendsto_inner_hankel_hardyBasis (a b : Lp ℂ ∞ μT) (i j : ℕ) :
    Tendsto (fun n : ℕ ↦
      ⟪hankel a (hardyBasis (n + i)), hankel b (hardyBasis (n + j))⟫_ℂ) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hA := ((tendsto_hankel_hardyBasis a).comp (tendsto_add_atTop_nat i)).norm
  have hB := ((tendsto_hankel_hardyBasis b).comp (tendsto_add_atTop_nat j)).norm
  have hmul : Tendsto (fun n : ℕ ↦
      ‖hankel a (hardyBasis (n + i))‖ * ‖hankel b (hardyBasis (n + j))‖) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, norm_zero, mul_zero] using hA.mul hB
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ norm_inner_le_norm _ _) hmul

/-- Compact Toeplitz semicommutator rigidity: if `T_c - T_a T_b` is compact for symbols
`a, b, c ∈ L^∞(𝕋)`, then `c = a * b`. -/
theorem eq_mul_of_isCompactOperator_toeplitz_sub_comp
    {a b c : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hK : IsCompactOperator (toeplitz c - toeplitz a ∘L toeplitz b)) : c = a * b := by
  have htendK := tendsto_compact_hardyBasis hK
  have hcoeff (k : ℤ) : fourierCoeff (c - a * b) k = 0 := by
    obtain ⟨i, j, hij⟩ : ∃ i j : ℕ, (i : ℤ) - j = k :=
      if hk : 0 ≤ k then ⟨k.toNat, 0, by omega⟩ else ⟨0, (-k).toNat, by omega⟩
    have hconst (n : ℕ) : fourierCoeff (c - a * b) k =
        ⟪hardyBasis (n + i), (toeplitz c - toeplitz a ∘L toeplitz b) (hardyBasis (n + j))⟫_ℂ -
        ⟪hankel (star a) (hardyBasis (n + i)), hankel b (hardyBasis (n + j))⟫_ℂ := by
      rw [show k = ((n + i : ℕ) : ℤ) - ((n + j : ℕ) : ℤ) by omega,
        ← inner_hardyBasis_toeplitz_hardyBasis (c - a * b) (n + i) (n + j),
        toeplitz_sub_eq_sub_adjoint_hankel_apply, inner_sub_right,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
    have hnorm1 := tendsto_inner_hardyBasis_of_tendsto (htendK.comp (tendsto_add_atTop_nat j)) i
    have hnorm2 := tendsto_inner_hankel_hardyBasis (star a) b i j
    have hzero : Tendsto (fun _ : ℕ ↦ fourierCoeff (c - a * b) k) atTop (𝓝 (0 - 0)) :=
      (hnorm1.sub hnorm2).congr fun n ↦ (hconst n).symm
    rw [sub_zero] at hzero
    exact tendsto_nhds_unique tendsto_const_nhds hzero
  have hae : (c - a * b : Lp ℂ ∞ μT) =ᵐ[μT] 0 :=
    ((Lp.memLp (c - a * b)).integrable le_top).ae_eq_zero_of_forall_fourierCoeff_eq_zero hcoeff
  exact sub_eq_zero.mp (Lp.eq_zero_iff_ae_eq_zero.mpr hae)

end DecayAndDouglas

/-! ### Rational circle functions and Kronecker's theorem -/

section Kronecker

/-- A function `g ∈ L^2(𝕋)` is a *rational circle function* if there exist complex polynomials
`p, q` with `q ≠ 0` such that `g(t) = p(toCircle t) / q(toCircle t)` almost everywhere on
`UnitAddCircle`. -/
def IsRationalCircleFunction (g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) : Prop :=
  ∃ p q : Polynomial ℂ, q ≠ 0 ∧ ∀ᵐ t : UnitAddCircle ∂AddCircle.haarAddCircle,
    g t = p.eval (AddCircle.toCircle t : ℂ) / q.eval (AddCircle.toCircle t : ℂ)

/-- Unapplied definitional equality for `AddCircle.IsRationalCircleFunction`. -/
theorem isRationalCircleFunction_def :
    IsRationalCircleFunction = fun g ↦
      ∃ p q : Polynomial ℂ, q ≠ 0 ∧ ∀ᵐ t : UnitAddCircle ∂AddCircle.haarAddCircle,
        g t = p.eval (AddCircle.toCircle t : ℂ) / q.eval (AddCircle.toCircle t : ℂ) := (rfl)

@[simp, grind =]
theorem isRationalCircleFunction_iff (g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
    IsRationalCircleFunction g ↔
      ∃ p q : Polynomial ℂ, q ≠ 0 ∧ ∀ᵐ t : UnitAddCircle ∂AddCircle.haarAddCircle,
        g t = p.eval (AddCircle.toCircle t : ℂ) / q.eval (AddCircle.toCircle t : ℂ) := (Iff.rfl)

/-- The zero element of $L^2(\mathbb{T})$ is a rational circle function. -/
theorem isRationalCircleFunction_zero : IsRationalCircleFunction 0 := by
  refine ⟨0, 1, one_ne_zero, ?_⟩
  filter_upwards [Lp.coeFn_zero ℂ 2 μT] with t ht
  rw [ht, Pi.zero_apply, Polynomial.eval_zero, zero_div]

private lemma fourier_natCast_eq_toCircle_pow (k : ℕ) (t : UnitAddCircle) :
    fourier (T := 1) (k : ℤ) t = (AddCircle.toCircle t : ℂ) ^ k := by
  induction k with
  | zero => rw [Nat.cast_zero, fourier_zero, pow_zero]
  | succ k ih => rw [Nat.cast_succ, fourier_add, ih, fourier_one, pow_succ]

/-- Every negative Fourier basis vector $e_{-n-1}$ ($n \in \mathbb{N}$) in $L^2(\mathbb{T})$ is a
rational circle function, represented by $z \mapsto 1 / z^{n + 1}$ on the unit circle. -/
theorem isRationalCircleFunction_fourierBasis_neg (n : ℕ) :
    IsRationalCircleFunction (fourierBasis (T := 1) (-(n : ℤ) - 1)) := by
  refine ⟨1, Polynomial.X ^ (n + 1), pow_ne_zero (n + 1) Polynomial.X_ne_zero, ?_⟩
  filter_upwards [coeFn_fourierLp (T := 1) 2 (-(n : ℤ) - 1)] with t ht
  rw [coe_fourierBasis, ht, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X,
    ← fourier_natCast_eq_toCircle_pow, show (-(n : ℤ) - 1) = -((n + 1 : ℕ) : ℤ) by omega,
    eq_div_iff (fourier_apply_ne_zero ((n + 1 : ℕ) : ℤ) t)]
  exact fourier_neg_mul_fourier ((n + 1 : ℕ) : ℤ) t

private def mulOpRight (g : Lp ℂ 2 μT) : Lp ℂ ∞ μT →ₗ[ℂ] Lp ℂ 2 μT where
  toFun a := a • g
  map_add' a b := by
    simp only [← Lp.multiplicationOperator_apply, Lp.multiplicationOperator_add, add_apply]
  map_smul' c a := by
    simp only [← Lp.multiplicationOperator_apply, Lp.multiplicationOperator_smul,
      smul_apply, RingHom.id_apply]

private def polyToLpInfty (q : Polynomial ℂ) : Lp ℂ ∞ μT :=
  ∑ k ∈ Finset.range (q.natDegree + 1), q.coeff k • fourierLp (T := 1) ∞ (k : ℤ)

private lemma lpInftyToLpTwo_fourierLp (k : ℤ) :
    lpInftyToLpTwo (fourierLp (T := 1) ∞ k) = fourierBasis (T := 1) k := Lp.ext <| by
  filter_upwards [coeFn_lpInftyToLpTwo (fourierLp (T := 1) ∞ k),
    coeFn_fourierLp (T := 1) ∞ k, coeFn_fourierLp (T := 1) 2 k] with t h1 h2 h3
  rw [h1, h2, coe_fourierBasis, h3]

private lemma lpInftyToLpTwo_polyToLpInfty (q : Polynomial ℂ) :
    lpInftyToLpTwo (polyToLpInfty q) =
      ∑ k ∈ Finset.range (q.natDegree + 1), q.coeff k • fourierBasis (T := 1) (k : ℤ) := by
  simp only [polyToLpInfty, map_sum, map_smul, lpInftyToLpTwo_fourierLp]

private lemma lpInftyToLpTwo_polyToLpInfty_mem_hardySubmodule (q : Polynomial ℂ) :
    lpInftyToLpTwo (polyToLpInfty q) ∈ hardySubmodule := by
  rw [lpInftyToLpTwo_polyToLpInfty]
  exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (fourierBasis_mem_hardySubmodule k)

private lemma coeFn_sum_fourierLp_natCast (s : Finset ℕ) (c : ℕ → ℂ) :
    ∀ᵐ t : UnitAddCircle ∂μT, (∑ k ∈ s, c k • fourierLp (T := 1) ∞ (k : ℤ)) t =
      ∑ k ∈ s, c k * (AddCircle.toCircle t : ℂ) ^ k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℂ ∞ μT] with t ht
    rw [Finset.sum_empty, Finset.sum_empty, ht, Pi.zero_apply]
  | insert k s hks ih =>
    filter_upwards [Lp.coeFn_add (c k • fourierLp (T := 1) ∞ (k : ℤ))
        (∑ j ∈ s, c j • fourierLp (T := 1) ∞ (j : ℤ)),
      Lp.coeFn_smul (c k) (fourierLp (T := 1) ∞ (k : ℤ)),
      coeFn_fourierLp (T := 1) ∞ (k : ℤ), ih] with t hadd hsmul hfour hs
    rw [Finset.sum_insert hks, Finset.sum_insert hks, hadd, Pi.add_apply, hsmul, Pi.smul_apply,
      hfour, fourier_natCast_eq_toCircle_pow, smul_eq_mul, hs]

private lemma coeFn_polyToLpInfty (q : Polynomial ℂ) :
    ∀ᵐ t : UnitAddCircle ∂μT, polyToLpInfty q t = q.eval (AddCircle.toCircle t : ℂ) := by
  filter_upwards [coeFn_sum_fourierLp_natCast (Finset.range (q.natDegree + 1)) q.coeff] with t ht
  simpa only [polyToLpInfty, Polynomial.eval_eq_sum_range] using ht

private lemma ae_eval_toCircle_ne_zero {q : Polynomial ℂ} (hq : q ≠ 0) :
    ∀ᵐ t : UnitAddCircle ∂μT, q.eval (AddCircle.toCircle t : ℂ) ≠ 0 := by
  rw [ae_iff]; classical
  have : Nontrivial UnitAddCircle := ⟨⟨0, ↑(1 / 2 : ℝ), fun h ↦ by
    have hf := fourier_add_half_inv_index (T := 1) (n := 1) one_ne_zero zero_lt_one 0
    norm_num [← h, fourier_eval_zero] at hf⟩⟩
  have hinj : Function.Injective (fun t : UnitAddCircle ↦ (AddCircle.toCircle t : ℂ)) :=
    Subtype.val_injective.comp (AddCircle.injective_toCircle (T := 1) one_ne_zero)
  have hfin : {t : UnitAddCircle | ¬ q.eval (AddCircle.toCircle t : ℂ) ≠ 0}.Finite :=
    (q.roots.toFinset.finite_toSet.preimage hinj.injOn).subset fun t ht ↦ by
      simp only [Set.mem_ofPred_eq, not_not] at ht
      simp only [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset,
        Polynomial.mem_roots hq, Polynomial.IsRoot.def, ht]
  exact Set.Finite.measure_zero hfin μT

private lemma antiAnalytic_mem_orthogonal (f : Lp ℂ 2 μT) :
    (1 - hardySubmodule.starProjection) f ∈ hardySubmoduleᗮ := by
  rw [sub_apply, one_apply_eq_self]; exact Submodule.sub_starProjection_mem_orthogonal f

private lemma hankel_hardyBasis_eq_proj (φ : Lp ℂ ∞ μT) (k : ℕ) :
    hankel φ (hardyBasis k) = hardySubmoduleᗮ.orthogonalProjectionOnto
      (fourierLp (T := 1) ∞ (k : ℤ) •
        (1 - hardySubmodule.starProjection) (lpInftyToLpTwo φ)) := by
  let a2 := lpInftyToLpTwo φ
  let p := hardySubmodule.starProjection a2
  let g := (1 - hardySubmodule.starProjection) a2
  have ha2 : a2 = p + g := by
    change a2 = p + (1 - hardySubmodule.starProjection) a2
    rw [sub_apply, one_apply_eq_self, add_sub_cancel]
  have hp_mem : fourierLp (T := 1) ∞ (k : ℤ) • p ∈ hardySubmodule :=
    fourierLp_natCast_smul_mem_hardySubmodule k (Submodule.starProjection_apply_mem _ a2)
  rw [hankel_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply, Lp.multiplicationOperator_apply,
    smul_coe_hardyBasis_eq_fourierLp_smul]
  change hardySubmoduleᗮ.orthogonalProjectionOnto (fourierLp (T := 1) ∞ (k : ℤ) • a2) =
    hardySubmoduleᗮ.orthogonalProjectionOnto (fourierLp (T := 1) ∞ (k : ℤ) • g)
  have hadd : (fourierLp (T := 1) ∞ (k : ℤ) • a2 : Lp ℂ 2 μT) =
      fourierLp (T := 1) ∞ (k : ℤ) • p + fourierLp (T := 1) ∞ (k : ℤ) • g := by
    rw [ha2, ← Lp.multiplicationOperator_apply, map_add,
      Lp.multiplicationOperator_apply, Lp.multiplicationOperator_apply]
  rw [hadd, map_add, Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero hp_mem, zero_add]

private lemma sum_smul_hankel_hardyBasis (φ : Lp ℂ ∞ μT) (M n : ℕ) (c : ℕ → ℂ) :
    ∑ k ∈ Finset.range (M + 1), c k • hankel φ (hardyBasis (n + k)) =
      hardySubmoduleᗮ.orthogonalProjectionOnto (fourierLp (T := 1) ∞ (n : ℤ) •
        ((∑ k ∈ Finset.range (M + 1), c k • fourierLp (T := 1) ∞ (k : ℤ)) •
          (1 - hardySubmodule.starProjection) (lpInftyToLpTwo φ))) := by
  let g := (1 - hardySubmodule.starProjection) (lpInftyToLpTwo φ)
  have hsum : ((∑ k ∈ Finset.range (M + 1), c k • fourierLp (T := 1) ∞ (k : ℤ)) • g) =
      ∑ k ∈ Finset.range (M + 1), c k • (fourierLp (T := 1) ∞ (k : ℤ) • g) := by
    change mulOpRight g _ = _
    simp only [map_sum, map_smul, mulOpRight, LinearMap.coe_mk, AddHom.coe_mk]
  have hshift : (fourierLp (T := 1) ∞ (n : ℤ) •
        ∑ k ∈ Finset.range (M + 1), c k • (fourierLp (T := 1) ∞ (k : ℤ) • g)) =
      ∑ k ∈ Finset.range (M + 1), c k • (fourierLp (T := 1) ∞ ((n + k : ℕ) : ℤ) • g) := by
    rw [← Lp.multiplicationOperator_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, Lp.multiplicationOperator_apply, fourierLp_smul_fourierLp_smul, Nat.cast_add]
  rw [hsum, hshift, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, hankel_hardyBasis_eq_proj]

private lemma fourierCoeff_lpTwo_eq_inner (f : Lp ℂ 2 μT) (n : ℤ) :
    fourierCoeff f n = ⟪fourierBasis (T := 1) n, f⟫_ℂ := by
  rw [← fourierBasis_repr, HilbertBasis.repr_apply_apply]

private lemma fourierCoeff_polyToLpInfty (p : Polynomial ℂ) (n : ℤ) :
    fourierCoeff (polyToLpInfty p) n = if 0 ≤ n then p.coeff n.toNat else 0 := by
  rw [← fourierCoeff_lpInftyToLpTwo, lpInftyToLpTwo_polyToLpInfty, fourierCoeff_lpTwo_eq_inner,
    inner_sum]
  simp_rw [inner_smul_right, ← fourierCoeff_lpTwo_eq_inner, coe_fourierBasis,
    fourierCoeff_fourierLp]
  rcases lt_or_ge n 0 with hn | hn
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hn)]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [ite_eq_right_iff.mpr (by omega), mul_zero]
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hn h]
    by_cases hnd : n.toNat < p.natDegree + 1
    · rw [Finset.sum_eq_single n.toNat]
      · rw [ite_eq_left_iff.mpr (by omega), mul_one]
      · exact fun b _ hbn ↦ by rw [ite_eq_right_iff.mpr (by omega), mul_zero]
      · exact fun hn' ↦ absurd (Finset.mem_range.mpr hnd) hn'
    · rw [Finset.sum_eq_zero fun b hb ↦ by
        have hnb : n ≠ (b : ℤ) := by have := Finset.mem_range.mp hb; omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnb), mul_zero]]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

private lemma isRationalCircleFunction_of_hasFiniteRange_hankel {φ : Lp ℂ ∞ μT}
    (hfin : (hankel φ : HardySpace →ₗ[ℂ] ↥hardySubmoduleᗮ).HasFiniteRange) :
    IsRationalCircleFunction ((1 - hardySubmodule.starProjection) (lpInftyToLpTwo φ)) := by
  classical
  let R := LinearMap.range (hankel φ : HardySpace →ₗ[ℂ] ↥hardySubmoduleᗮ)
  have : FiniteDimensional ℂ R :=
    Module.Finite.iff_fg.mpr (LinearMap.hasFiniteRange_iff_range.mp hfin)
  let m := Module.finrank ℂ R
  let w : Fin (m + 1) → R := fun k ↦ ⟨hankel φ (hardyBasis k), ⟨hardyBasis k, rfl⟩⟩
  have hnotli : ¬ LinearIndependent ℂ w := fun hli ↦ by
    have hle := hli.fintype_card_le_finrank; simp [m] at hle
  obtain ⟨c, hc0, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.mp hnotli
  let q : Polynomial ℂ := ∑ i : Fin (m + 1), Polynomial.monomial (i : ℕ) (c i)
  have hq_coeff_fin (i : Fin (m + 1)) : q.coeff i = c i := by
    rw [← Polynomial.lcoeff_apply, map_sum, Fintype.sum_eq_single i]
    · simp
    · intro j hij; simp [Polynomial.coeff_monomial, Fin.val_ne_of_ne hij]
  have hq_ne : q ≠ 0 := fun hq0 ↦ hi₀ (by simpa [hq0] using (hq_coeff_fin i₀).symm)
  have hq_deg : q.natDegree ≤ m := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN ↦ by
    rw [← Polynomial.lcoeff_apply, map_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by
      simp [Polynomial.coeff_monomial, show (i : ℕ) ≠ N by omega]
  have hpoly_eq : polyToLpInfty q =
      ∑ k ∈ Finset.range (m + 1), q.coeff k • fourierLp (T := 1) ∞ (k : ℤ) := by
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hq_deg)) fun k _ hnot ↦ ?_
    have hk' : q.natDegree < k := by simp only [Finset.mem_range, not_lt] at hnot; omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk', zero_smul]
  let g := (1 - hardySubmodule.starProjection) (lpInftyToLpTwo φ)
  have hg_orth : g ∈ hardySubmoduleᗮ := antiAnalytic_mem_orthogonal _
  have hproj_zero : hardySubmoduleᗮ.orthogonalProjectionOnto (polyToLpInfty q • g) = 0 := by
    have hw_zero : ∑ k ∈ Finset.range (m + 1), q.coeff k • hankel φ (hardyBasis k) = 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      have hsub := congrArg Subtype.val hc0
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero, w] at hsub
      simpa only [hq_coeff_fin] using hsub
    have h0 := sum_smul_hankel_hardyBasis φ m 0 q.coeff
    simp only [Nat.zero_add, Nat.cast_zero, fourierLp_zero_smul, ← hpoly_eq] at h0
    exact h0.symm.trans hw_zero
  let h : Lp ℂ 2 μT := polyToLpInfty q • g
  have hh_mem : h ∈ hardySubmodule := by
    have horth2 := Submodule.orthogonalProjectionOnto_eq_zero_iff.mp hproj_zero
    rwa [Submodule.orthogonal_orthogonal (K := hardySubmodule)] at horth2
  have hh_expand : h = ∑ k ∈ Finset.range (q.natDegree + 1),
      q.coeff k • (fourierLp (T := 1) ∞ (k : ℤ) • g) := by
    change mulOpRight g (polyToLpInfty q) = _
    simp only [polyToLpInfty, map_sum, map_smul, mulOpRight, LinearMap.coe_mk, AddHom.coe_mk]
  have hh_high (n : ℤ) (hn : (q.natDegree : ℤ) ≤ n) : fourierCoeff h n = 0 := by
    rw [fourierCoeff_lpTwo_eq_inner, hh_expand, inner_sum]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [inner_smul_right, ← fourierCoeff_lpTwo_eq_inner, fourierCoeff_fourierLp_smul]
    have hk' := Finset.mem_range.mp hk
    rw [show n - (k : ℤ) = ((n - k).toNat : ℤ) by omega,
      (mem_hardySubmodule_orthogonal_iff g).mp hg_orth (n - k).toNat, mul_zero]
  let p : Polynomial ℂ :=
    ∑ j ∈ Finset.range q.natDegree, Polynomial.monomial j (fourierCoeff h (j : ℤ))
  have hp_coeff (j : ℕ) : p.coeff j = fourierCoeff h (j : ℤ) := by
    rw [← Polynomial.lcoeff_apply, map_sum]
    by_cases hj : j < q.natDegree
    · rw [Finset.sum_eq_single j]
      · simp
      · exact fun b _ hbj ↦ by simp [Polynomial.coeff_monomial, hbj]
      · exact fun hj' ↦ absurd (Finset.mem_range.mpr hj) hj'
    · rw [Finset.sum_eq_zero fun b hb ↦ by
        have hbj : b ≠ j := fun heq ↦ hj (heq ▸ Finset.mem_range.mp hb)
        simp [Polynomial.coeff_monomial, hbj]]
      exact (hh_high j (by omega)).symm
  have hcoeff_eq (n : ℤ) :
      fourierCoeff h n = fourierCoeff (lpInftyToLpTwo (polyToLpInfty p)) n := by
    rw [fourierCoeff_lpInftyToLpTwo, fourierCoeff_polyToLpInfty]
    rcases lt_or_ge n 0 with hn | hn
    · rw [(mem_hardySubmodule_iff h).mp hh_mem n hn,
        ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (not_le_of_gt hn)]
    · rw [ite_eq_left_iff.mpr fun h0 ↦ absurd hn h0, hp_coeff, Int.toNat_of_nonneg hn]
  have h12 : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hae_hp : (h : UnitAddCircle → ℂ) =ᵐ[μT] ⇑(lpInftyToLpTwo (polyToLpInfty p)) :=
    ((Lp.memLp h).integrable h12).ae_eq_of_forall_fourierCoeff_eq
      ((Lp.memLp (lpInftyToLpTwo (polyToLpInfty p))).integrable h12) hcoeff_eq
  refine ⟨p, q, hq_ne, ?_⟩
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (polyToLpInfty q) g, coeFn_polyToLpInfty q,
    coeFn_lpInftyToLpTwo (polyToLpInfty p), coeFn_polyToLpInfty p, hae_hp,
    ae_eval_toCircle_ne_zero hq_ne] with t hsmul hqt hp2 hpt heq hqnz
  have hmul_eq : q.eval (AddCircle.toCircle t : ℂ) * g t = p.eval (AddCircle.toCircle t : ℂ) := by
    rw [← hqt, ← smul_eq_mul, ← Pi.smul_apply', ← hsmul, heq, hp2, hpt]
  exact (eq_div_iff hqnz).mpr (by linear_combination hmul_eq)

private lemma hasFiniteRange_hankel_of_isRationalCircleFunction {φ : Lp ℂ ∞ μT}
    (hrat : IsRationalCircleFunction ((1 - hardySubmodule.starProjection) (lpInftyToLpTwo φ))) :
    (hankel φ : HardySpace →ₗ[ℂ] ↥hardySubmoduleᗮ).HasFiniteRange := by
  rcases hrat with ⟨p, q, hq_ne, hgae⟩
  let g := (1 - hardySubmodule.starProjection) (lpInftyToLpTwo φ)
  have hqg_eq : polyToLpInfty q • g = lpInftyToLpTwo (polyToLpInfty p) := Lp.ext <| by
    filter_upwards [Lp.coeFn_lpSMul (r := 2) (polyToLpInfty q) g, coeFn_polyToLpInfty q,
      coeFn_lpInftyToLpTwo (polyToLpInfty p), coeFn_polyToLpInfty p, hgae,
      ae_eval_toCircle_ne_zero hq_ne] with t hsmul hqt hp2 hpt hgt hqnz
    rw [hsmul, Pi.smul_apply', smul_eq_mul, hqt, hgt, mul_div_cancel₀ _ hqnz, hp2, hpt]
  have hqg_mem : polyToLpInfty q • g ∈ hardySubmodule :=
    hqg_eq ▸ lpInftyToLpTwo_polyToLpInfty_mem_hardySubmodule p
  let M := q.natDegree
  have hlead : q.coeff M ≠ 0 := by simpa [M] using Polynomial.leadingCoeff_ne_zero.mpr hq_ne
  let v : ℕ → ↥hardySubmoduleᗮ := fun r ↦ hankel φ (hardyBasis r)
  have hrec (n : ℕ) : ∑ k ∈ Finset.range (M + 1), q.coeff k • v (n + k) = 0 := by
    have hshift_mem := fourierLp_natCast_smul_mem_hardySubmodule n hqg_mem
    change ∑ k ∈ Finset.range (M + 1), q.coeff k • v (n + k) = 0
    rw [sum_smul_hankel_hardyBasis φ M n q.coeff]
    exact Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero hshift_mem
  let W : Submodule ℂ ↥hardySubmoduleᗮ := Submodule.span ℂ (Set.range fun r : Fin M ↦ v r)
  have hv_mem (r : ℕ) : v r ∈ W := by
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      by_cases hrM : r < M
      · exact Submodule.subset_span ⟨⟨r, hrM⟩, rfl⟩
      · have hsplit := hrec (r - M)
        rw [Finset.sum_range_succ, show r - M + M = r by omega] at hsplit
        have hvr : v r = -(q.coeff M)⁻¹ • ∑ k ∈ Finset.range M, q.coeff k • v (r - M + k) := by
          rw [← inv_smul_smul₀ hlead (v r), eq_neg_of_add_eq_zero_right hsplit, smul_neg, neg_smul]
        rw [hvr]
        refine Submodule.smul_mem W _ (Submodule.sum_mem W fun k hk ↦ ?_)
        have hkM := Finset.mem_range.mp hk
        exact Submodule.smul_mem W _ (ih (r - M + k) (by omega))
  have : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  let U : Submodule ℂ HardySpace := W.comap (hankel φ : HardySpace →ₗ[ℂ] ↥hardySubmoduleᗮ)
  have hU_closed : IsClosed (U : Set HardySpace) :=
    W.isClosed_of_finiteDimensional.preimage (hankel φ).continuous
  have hspan_le : Submodule.span ℂ (Set.range hardyBasis) ≤ U := by
    rw [Submodule.span_le]; rintro _ ⟨r, rfl⟩; exact hv_mem r
  have hU_top : U = ⊤ := by
    have hcl := Submodule.topologicalClosure_mono hspan_le
    rw [hardyBasis.dense_span, hU_closed.submodule_topologicalClosure_eq] at hcl
    exact top_unique hcl
  have hrange_le : LinearMap.range (hankel φ : HardySpace →ₗ[ℂ] ↥hardySubmoduleᗮ) ≤ W := by
    rintro _ ⟨f, rfl⟩; exact (hU_top.symm ▸ Submodule.mem_top : f ∈ U)
  exact LinearMap.hasFiniteRange_iff_range.mpr
    (Module.Finite.iff_fg.mp (Submodule.finiteDimensional_of_le hrange_le))

/-- **Kronecker's theorem** for `TauCeti.hankel`: `hankel φ` has finite-dimensional range iff the
anti-analytic projection `(1 - P) φ` is a rational circle function. -/
theorem hasFiniteRange_hankel_iff_isRationalCircleFunction
    (φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    (hankel φ : HardySpace →ₗ[ℂ] ↥hardySubmoduleᗮ).HasFiniteRange ↔
      IsRationalCircleFunction ((1 - hardySubmodule.starProjection) (lpInftyToLpTwo φ)) :=
  ⟨isRationalCircleFunction_of_hasFiniteRange_hankel,
    hasFiniteRange_hankel_of_isRationalCircleFunction⟩

/-- **Kronecker's theorem** for `AddCircle.hardyHankel`: `hardyHankel φ` has finite-dimensional
range iff the anti-analytic projection `(1 - P) φ` is a rational circle function. -/
theorem hasFiniteRange_hardyHankel_iff_isRationalCircleFunction
    (φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    (hardyHankel φ : HardySpace →ₗ[ℂ] HardySpace).HasFiniteRange ↔
      IsRationalCircleFunction ((1 - hardySubmodule.starProjection) (lpInftyToLpTwo φ)) :=
  (hasFiniteRange_hardyHankel_iff φ).trans (hasFiniteRange_hankel_iff_isRationalCircleFunction φ)

/-- Every negative Fourier mode $e_{-n-1} \in L^\infty(\mathbb{T})$ induces a nonzero `hardyHankel`
operator. -/
theorem hardyHankel_fourierLp_neg_ne_zero (n : ℕ) :
    hardyHankel (fourierLp (T := 1) ∞ (-(n : ℤ) - 1)) ≠ 0 := fun h0 ↦ by
  have hcoeff := (hardyHankel_eq_zero_iff _).mp h0 (-(n : ℤ) - 1) (by omega)
  rw [fourierCoeff_fourierLp, ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hcoeff
  exact one_ne_zero hcoeff

/-- Every negative Fourier mode $e_{-n-1} \in L^\infty(\mathbb{T})$ induces a finite-rank
`hardyHankel` operator via Kronecker's theorem. -/
theorem hasFiniteRange_hardyHankel_fourierLp_neg (n : ℕ) :
    (hardyHankel (fourierLp (T := 1) ∞ (-(n : ℤ) - 1)) :
      HardySpace →ₗ[ℂ] HardySpace).HasFiniteRange := by
  rw [hasFiniteRange_hardyHankel_iff_isRationalCircleFunction, lpInftyToLpTwo_fourierLp]
  have horth := fourierBasis_mem_hardySubmodule_orthogonal n
  have hproj : hardySubmodule.starProjection (fourierBasis (T := 1) (-(n : ℤ) - 1)) = 0 := by
    rw [Submodule.starProjection_apply, Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr horth,
      ZeroMemClass.coe_zero]
  rw [sub_apply, one_apply_eq_self, hproj, sub_zero]
  exact isRationalCircleFunction_fourierBasis_neg n

end Kronecker
end AddCircle
