/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_3_2.SchwartzBruhatBridge
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_3_2.NuclearMontel
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_3_3P3.ExpDecayAction

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Special Exponential-Decay Schwartz Subspaces, Translation Actions, and Inversion Symmetry

This module develops the multiplicative left-translation action on `SchwartzBruhat.SchwartzPos`,
the inversion symmetry $t \mapsto t^{-1}$ relating exponent sets $I$ and $-I$, and the intrinsic
subspace realizations of `ExpDecaySchwartz I` inside `SchwartzBruhat.SchwartzPos` whenever
$0 \in I$, culminating in the three canonical special spaces $\mathcal{S}_{SE}$,
$\check{\mathcal{S}}_{SE}$, and $\mathcal{S}_E$.

## Main declarations

- `SchwartzBruhat.instUniformSpaceNNRealUnits`: scoped right-invariant uniform structure on
  `ℝ≥0ˣ`.
- `SchwartzBruhat.SchwartzPos.leftTranslateCLM`, `leftTranslateCLE`, `expCLE_leftTranslateCLM`,
  `continuous_leftTranslate`, `uniformContinuousOn_compact`,
  `equicontinuous_leftTranslateCLM_compact`, `invSymmCLE`, `denseRange_ofTestFunctionPosCLM`.
- `SchwartzBruhat.ExpSchwartzPos.invSymmCLE`: topological `ℂ`-linear inversion equivalence
  `ExpSchwartzPos I ≃L[ℂ] ExpSchwartzPos (-I)`.
- `HarmonicAnalysis.SchwartzBruhat.ExpDecaySchwartz.twistPosCLM_leftTranslateCLM`,
  `weightSchwartzCLM_leftTranslateCLM`, `uniformContinuousOn_compact`,
  `exists_seminorm_leftTranslateCLM_le_compact`, `equicontinuous_leftTranslateCLM_compact`,
  `invSymmCLE`, `seminorm_invSymmCLE`, `invSymmCLE_leftTranslateCLM`, `twistPosCLM_invSymmCLE`,
  `ofMemZeroCLM_invSymmCLE`.
- `HarmonicAnalysis.SchwartzBruhat.ExpDecaySchwartz.subspaceInSchwartzPos`,
  `mem_subspaceInSchwartzPos_iff`, `mem_subspaceInSchwartzPos_iff_exists_schwartzReal`,
  `mem_subspaceInSchwartzPos_iff_exists_schwartzPos`, `subspaceInSchwartzPos_anti`,
  `subspaceInSchwartzPos_singleton_zero`, `toSubspaceCLM`, `toSubspaceCLM_bijective`,
  `isNuclearSpace_subspaceInSchwartzPos`, `dense_subspaceInSchwartzPos`.
- `HarmonicAnalysis.SchwartzBruhat.ExpDecaySchwartz.subspaceSE`, `subspaceCheckSE`,
  `subspaceEntire`, `subspaceEntire_eq_inf`, `subspaceSE_map_invSymmCLE`,
  `subspaceCheckSE_map_invSymmCLE`, `subspaceEntire_map_invSymmCLE`, `invSymmSEEquivCheckSE`, and
  concrete non-vacuity and strict-inclusion separation witnesses.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology UniformSpace
open scoped BigOperators ContDiff NNReal Pointwise Real SchwartzMap Uniformity

namespace SchwartzBruhat

/-- Canonical right-invariant uniform structure on `ℝ≥0ˣ`, enabled via
`open scoped SchwartzBruhat`. -/
scoped instance instUniformSpaceNNRealUnits : UniformSpace ℝ≥0ˣ :=
  IsTopologicalGroup.rightUniformSpace ℝ≥0ˣ

namespace SchwartzPos

open scoped SchwartzBruhat

private lemma expPosHomeo_sub_log (t₀ : ℝ≥0ˣ) (u : ℝ) :
    expPosHomeo (u - Real.log ((t₀ : ℝ≥0) : ℝ)) = t₀⁻¹ * expPosHomeo u := by
  apply Units.ext
  apply NNReal.coe_injective
  simp only [coe_expPosHomeo, Units.val_mul, NNReal.coe_mul, Units.val_inv_eq_inv_val,
    NNReal.coe_inv]
  rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg,
    Real.exp_log (NNReal.coe_pos.mpr (Units.zero_lt t₀)), mul_comm]

/-- Multiplicative left-translation operator `f ↦ (t ↦ f (t₀⁻¹ * t))` as a continuous linear
endomorphism of `SchwartzPos`. -/
def leftTranslateCLM (t₀ : ℝ≥0ˣ) : SchwartzPos →L[ℂ] SchwartzPos :=
  let e := HarmonicAnalysis.SchwartzBruhat.expDecaySchwartzSingletonZeroEquivSchwartzPos
  (e.toContinuousLinearMap.comp
    (HarmonicAnalysis.SchwartzBruhat.ExpDecaySchwartz.leftTranslateCLM t₀)).comp
    e.symm.toContinuousLinearMap

@[simp]
theorem leftTranslateCLM_apply (t₀ : ℝ≥0ˣ) (f : SchwartzPos) (t : ℝ≥0ˣ) :
    leftTranslateCLM t₀ f t = f (t₀⁻¹ * t) := by
  change HarmonicAnalysis.SchwartzBruhat.expDecaySchwartzSingletonZeroEquivSchwartzPos
    (HarmonicAnalysis.SchwartzBruhat.ExpDecaySchwartz.leftTranslateCLM t₀
      (HarmonicAnalysis.SchwartzBruhat.expDecaySchwartzSingletonZeroEquivSchwartzPos.symm f)) t =
    f (t₀⁻¹ * t)
  simp

/-- Pulling back `leftTranslateCLM t₀ f` along `exp` corresponds to argument shift by
`Real.log t₀` on `𝓢(ℝ, ℂ)`. -/
theorem expCLE_leftTranslateCLM (t₀ : ℝ≥0ˣ) (f : SchwartzPos) :
    expCLE (leftTranslateCLM t₀ f) =
      SchwartzMap.compSubConstCLM ℂ (Real.log ((t₀ : ℝ≥0) : ℝ)) (expCLE f) := by
  ext u
  rw [expCLE_apply, leftTranslateCLM_apply, SchwartzMap.compSubConstCLM_apply, expCLE_apply,
    expPosHomeo_sub_log]

/-- Left translation by `1` is the identity on `SchwartzPos`. -/
theorem leftTranslateCLM_one :
    leftTranslateCLM 1 = ContinuousLinearMap.id ℂ SchwartzPos := by
  ext f t
  simp

/-- Left translation on `SchwartzPos` is multiplicative in `ℝ≥0ˣ`. -/
theorem leftTranslateCLM_mul (t₁ t₂ : ℝ≥0ˣ) :
    leftTranslateCLM (t₁ * t₂) = (leftTranslateCLM t₁).comp (leftTranslateCLM t₂) := by
  ext f t
  simp [mul_assoc]

/-- Left translation on `SchwartzPos` as a continuous linear equivalence. -/
def leftTranslateCLE (t₀ : ℝ≥0ˣ) : SchwartzPos ≃L[ℂ] SchwartzPos :=
  ContinuousLinearEquiv.equivOfInverse (leftTranslateCLM t₀) (leftTranslateCLM t₀⁻¹)
    (fun f ↦ by ext t; simp) (fun f ↦ by ext t; simp)

@[simp]
theorem leftTranslateCLE_apply (t₀ : ℝ≥0ˣ) (f : SchwartzPos) :
    leftTranslateCLE t₀ f = leftTranslateCLM t₀ f := by
  rfl

@[simp]
theorem leftTranslateCLE_symm_apply (t₀ : ℝ≥0ˣ) (f : SchwartzPos) :
    (leftTranslateCLE t₀).symm f = leftTranslateCLM t₀⁻¹ f := by
  rfl

/-- Joint continuity of the multiplicative left-translation action
`ℝ≥0ˣ × SchwartzPos → SchwartzPos`. -/
theorem continuous_leftTranslate :
    Continuous (fun p : ℝ≥0ˣ × SchwartzPos ↦ leftTranslateCLM p.1 p.2) := by
  let e := HarmonicAnalysis.SchwartzBruhat.expDecaySchwartzSingletonZeroEquivSchwartzPos
  have heq : (fun p : ℝ≥0ˣ × SchwartzPos ↦ leftTranslateCLM p.1 p.2) =
      fun p ↦ e (HarmonicAnalysis.SchwartzBruhat.ExpDecaySchwartz.leftTranslateCLM p.1
        (e.symm p.2)) := by
    funext p
    rfl
  rw [heq]
  exact e.continuous.comp
    (HarmonicAnalysis.SchwartzBruhat.ExpDecaySchwartz.continuous_leftTranslate.comp
      (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)))

/-- For any fixed `f : SchwartzPos`, the orbit map `t ↦ leftTranslateCLM t f` is uniformly
continuous on every compact subset `K ⊆ ℝ≥0ˣ`. -/
theorem uniformContinuousOn_compact (f : SchwartzPos) {K : Set ℝ≥0ˣ} (hK : IsCompact K) :
    UniformContinuousOn (fun t : ℝ≥0ˣ ↦ leftTranslateCLM t f) K :=
  hK.uniformContinuousOn_of_continuous
    (continuous_leftTranslate.comp (continuous_id.prodMk continuous_const)).continuousOn

/-- For every compact subset `K ⊆ ℝ≥0ˣ`, the family `{leftTranslateCLM t | t ∈ K}` is
equicontinuous on `SchwartzPos`. -/
theorem equicontinuous_leftTranslateCLM_compact {K : Set ℝ≥0ˣ} (hK : IsCompact K) :
    Equicontinuous (fun (t : K) (f : SchwartzPos) ↦ leftTranslateCLM t.1 f) := by
  intro f₀ u hu
  obtain ⟨v, hv, hvu⟩ := hK.mem_uniformity_of_prod
    (f := fun (f : SchwartzPos) (t : ℝ≥0ˣ) ↦ leftTranslateCLM t f)
    (continuous_leftTranslate.comp continuous_swap).continuousOn
    (Set.mem_univ f₀) (symm_le_uniformity hu)
  rw [nhdsWithin_univ] at hv
  exact Filter.eventually_of_mem hv fun f hf t ↦ hvu f hf t.1 t.2

/-- Multiplicative inversion symmetry `f ↦ (t ↦ f t⁻¹)` as a continuous linear automorphism of
`SchwartzPos`. -/
def invSymmCLE : SchwartzPos ≃L[ℂ] SchwartzPos :=
  let negCLM : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ)
  let invCLM : SchwartzPos →L[ℂ] SchwartzPos :=
    (expCLE.symm.toContinuousLinearMap.comp negCLM).comp expCLE.toContinuousLinearMap
  ContinuousLinearEquiv.equivOfInverse invCLM invCLM
    (fun f ↦ by
      ext t
      change (expCLE.symm (negCLM (expCLE (expCLE.symm (negCLM (expCLE f)))))) t = f t
      simp only [negCLM, expCLE_symm_apply, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
        Function.comp_apply, ContinuousLinearEquiv.neg_apply, expCLE_apply]
      congr 1
      apply Units.ext
      apply NNReal.coe_injective
      simp [Real.exp_log (NNReal.coe_pos.mpr (Units.zero_lt t))])
    (fun f ↦ by
      ext t
      change (expCLE.symm (negCLM (expCLE (expCLE.symm (negCLM (expCLE f)))))) t = f t
      simp only [negCLM, expCLE_symm_apply, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
        Function.comp_apply, ContinuousLinearEquiv.neg_apply, expCLE_apply]
      congr 1
      apply Units.ext
      apply NNReal.coe_injective
      simp [Real.exp_log (NNReal.coe_pos.mpr (Units.zero_lt t))])

@[simp]
theorem invSymmCLE_apply (f : SchwartzPos) (t : ℝ≥0ˣ) : invSymmCLE f t = f t⁻¹ := by
  change (expCLE.symm
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ) (expCLE f))) t =
    f t⁻¹
  rw [expCLE_symm_apply, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    ContinuousLinearEquiv.neg_apply, expCLE_apply]
  congr 1
  apply Units.ext
  apply NNReal.coe_injective
  simp only [coe_expPosHomeo, Units.val_inv_eq_inv_val, NNReal.coe_inv, Real.exp_neg,
    Real.exp_log (NNReal.coe_pos.mpr (Units.zero_lt t))]

@[simp]
theorem invSymmCLE_symm_apply (f : SchwartzPos) (t : ℝ≥0ˣ) : invSymmCLE.symm f t = f t⁻¹ := by
  change (expCLE.symm
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ) (expCLE f))) t =
    f t⁻¹
  rw [expCLE_symm_apply, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    ContinuousLinearEquiv.neg_apply, expCLE_apply]
  congr 1
  apply Units.ext
  apply NNReal.coe_injective
  simp only [coe_expPosHomeo, Units.val_inv_eq_inv_val, NNReal.coe_inv, Real.exp_neg,
    Real.exp_log (NNReal.coe_pos.mpr (Units.zero_lt t))]

/-- Inversion symmetry on `SchwartzPos` is an involution. -/
theorem invSymmCLE_invSymmCLE (f : SchwartzPos) : invSymmCLE (invSymmCLE f) = f := by
  ext t
  simp

/-- Inversion intertwines left translation by `t₀` with left translation by `t₀⁻¹` on
`SchwartzPos`. -/
theorem invSymmCLE_leftTranslateCLM (t₀ : ℝ≥0ˣ) (f : SchwartzPos) :
    invSymmCLE (leftTranslateCLM t₀ f) = leftTranslateCLM t₀⁻¹ (invSymmCLE f) := by
  ext t
  simp [mul_comm]

/-- The compactly supported smooth test functions `TestFunctionPos` have dense range in
`SchwartzPos`. -/
theorem denseRange_ofTestFunctionPosCLM : DenseRange ofTestFunctionPosCLM := by
  let e₀ : ExpSchwartzPos ({0} : Set ℝ) ≃L[ℂ] SchwartzPos :=
    (HarmonicAnalysis.SchwartzBruhat.expDecaySchwartzEquivExpSchwartzPos {0}).symm.trans
      HarmonicAnalysis.SchwartzBruhat.expDecaySchwartzSingletonZeroEquivSchwartzPos
  have hcomp : ofTestFunctionPosCLM =
      e₀.toContinuousLinearMap.comp (ExpSchwartzPos.ofTestFunctionPosCLM {0}) := by
    ext f t
    simp [e₀]
  rw [hcomp]
  exact e₀.surjective.denseRange.comp
    (ExpSchwartzPos.denseRange_ofTestFunctionPosCLM {0}) e₀.continuous

end SchwartzPos

end SchwartzBruhat

namespace HarmonicAnalysis.SchwartzBruhat

namespace ExpDecaySchwartz

open scoped _root_.SchwartzBruhat

variable {I : Set ℝ}

/-! ### Multiplicative left translation on `ExpDecaySchwartz I` -/

/-- The multiplicative twist `twistPosCLM a` intertwines `leftTranslateCLM t₀` with
`SchwartzPos.leftTranslateCLM t₀`, picking up the character factor `t₀ ^ a`. -/
theorem twistPosCLM_leftTranslateCLM (a : I) (t₀ : ℝ≥0ˣ) (f : ExpDecaySchwartz I) :
    twistPosCLM a (leftTranslateCLM t₀ f) =
      ((((t₀ : ℝ≥0) : ℝ) ^ a.1 : ℝ) : ℂ) •
        _root_.SchwartzBruhat.SchwartzPos.leftTranslateCLM t₀ (twistPosCLM a f) := by
  ext t
  change twistPosCLM a (leftTranslateCLM t₀ f) t =
    ((((t₀ : ℝ≥0) : ℝ) ^ a.1 : ℝ) : ℂ) *
      _root_.SchwartzBruhat.SchwartzPos.leftTranslateCLM t₀ (twistPosCLM a f) t
  rw [twistPosCLM_apply, leftTranslateCLM_apply,
    _root_.SchwartzBruhat.SchwartzPos.leftTranslateCLM_apply, twistPosCLM_apply]
  simp only [Units.val_mul, NNReal.coe_mul, Units.val_inv_eq_inv_val, NNReal.coe_inv]
  have ht₀ : (0 : ℝ) < ((t₀ : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr (Units.zero_lt t₀)
  have ht : (0 : ℝ) < ((t : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr (Units.zero_lt t)
  rw [← mul_assoc, ← Complex.ofReal_mul, Real.mul_rpow (inv_nonneg.mpr ht₀.le) ht.le,
    ← mul_assoc, Real.inv_rpow ht₀.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos ht₀ a.1).ne',
    one_mul]

/-- The exponential-weight map `weightSchwartzCLM a` intertwines `leftTranslateCLM t₀` with
argument shift by `Real.log t₀` on `𝓢(ℝ, ℂ)` up to the factor `t₀ ^ a`. -/
theorem weightSchwartzCLM_leftTranslateCLM (a : I) (t₀ : ℝ≥0ˣ) (f : ExpDecaySchwartz I) :
    weightSchwartzCLM a (leftTranslateCLM t₀ f) =
      ((((t₀ : ℝ≥0) : ℝ) ^ a.1 : ℝ) : ℂ) •
        SchwartzMap.compSubConstCLM ℂ (Real.log ((t₀ : ℝ≥0) : ℝ)) (weightSchwartzCLM a f) := by
  have h := congrArg (_root_.SchwartzBruhat.SchwartzPos.expCLE)
    (twistPosCLM_leftTranslateCLM a t₀ f)
  simpa only [twistPosCLM_eq_expCLE_symm_weightSchwartzCLM,
    ContinuousLinearEquiv.apply_symm_apply, map_smul,
    _root_.SchwartzBruhat.SchwartzPos.expCLE_leftTranslateCLM] using h

/-- For any fixed `f : ExpDecaySchwartz I`, the orbit map `t ↦ leftTranslateCLM t f` is
uniformly continuous on every compact subset `K ⊆ ℝ≥0ˣ`. -/
theorem uniformContinuousOn_compact (f : ExpDecaySchwartz I) {K : Set ℝ≥0ˣ} (hK : IsCompact K) :
    UniformContinuousOn (fun t : ℝ≥0ˣ ↦ leftTranslateCLM t f) K :=
  hK.uniformContinuousOn_of_continuous
    (continuous_leftTranslate.comp (continuous_id.prodMk continuous_const)).continuousOn

/-- On any compact set `K ⊆ ℝ≥0ˣ`, the translation operator `leftTranslateCLM t₀` satisfies a
uniform seminorm bound independent of `t₀ ∈ K`. -/
theorem exists_seminorm_leftTranslateCLM_le_compact (a : I) (k n : ℕ) {K : Set ℝ≥0ˣ}
    (hK : IsCompact K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t₀ ∈ K, ∀ f : ExpDecaySchwartz I,
      seminorm a k n (leftTranslateCLM t₀ f) ≤
        M * ((Finset.range (k + 1)).sup (fun j ↦ seminorm a j n)) f := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨0, le_rfl, fun _ h ↦ False.elim h⟩
  let φ : ℝ≥0ˣ → ℝ := fun t₀ ↦
    Real.exp (a.1 * Real.log ((t₀ : ℝ≥0) : ℝ)) * (1 + |Real.log ((t₀ : ℝ≥0) : ℝ)|) ^ k
  have hlog : Continuous (fun t₀ : ℝ≥0ˣ ↦ Real.log ((t₀ : ℝ≥0) : ℝ)) :=
    continuous_toAdd.comp posRealExp.symm.continuous
  have hφ_cont : Continuous φ :=
    (Real.continuous_exp.comp (continuous_const.mul hlog)).mul
      ((continuous_const.add hlog.abs).pow k)
  obtain ⟨t₁, _, ht₁_max⟩ := hK.exists_isMaxOn hKne hφ_cont.continuousOn
  refine ⟨φ t₁, by dsimp [φ]; positivity, fun t₀ ht₀ f ↦ ?_⟩
  exact (seminorm_leftTranslateCLM_le a k n t₀ f).trans
    (mul_le_mul_of_nonneg_right (ht₁_max ht₀) (apply_nonneg _ f))

/-- For every compact subset `K ⊆ ℝ≥0ˣ`, the family `{leftTranslateCLM t | t ∈ K}` is
equicontinuous on `ExpDecaySchwartz I`. -/
theorem equicontinuous_leftTranslateCLM_compact {K : Set ℝ≥0ˣ} (hK : IsCompact K) :
    Equicontinuous (fun (t : K) (f : ExpDecaySchwartz I) ↦ leftTranslateCLM t.1 f) := by
  intro f₀ u hu
  obtain ⟨v, hv, hvu⟩ := hK.mem_uniformity_of_prod
    (f := fun (f : ExpDecaySchwartz I) (t : ℝ≥0ˣ) ↦ leftTranslateCLM t f)
    (continuous_leftTranslate.comp continuous_swap).continuousOn
    (Set.mem_univ f₀) (symm_le_uniformity hu)
  rw [nhdsWithin_univ] at hv
  exact Filter.eventually_of_mem hv fun f hf t ↦ hvu f hf t.1 t.2

/-! ### Inversion symmetry $t \mapsto t^{-1}$ (`I` vs `-I`) -/

private lemma iteratedDeriv_comp_neg (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun v : ℝ ↦ f (-v)) x = (-1 : ℂ) ^ n * iteratedDeriv n f (-x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, funext ih, iteratedDeriv_succ]
    have hcd : ContDiff ℝ (n + 1 : ℕ) f := hf.of_le (by simp)
    have hd : HasDerivAt (iteratedDeriv n f) (deriv (iteratedDeriv n f) (-x)) (-x) :=
      (hcd.differentiable_iteratedDeriv' n (-x)).hasDerivAt
    have hcomp := (hd.scomp x (hasDerivAt_neg x)).const_mul ((-1 : ℂ) ^ n)
    have hderiv : deriv (fun x ↦ (-1 : ℂ) ^ n * iteratedDeriv n f (-x)) x =
        (-1 : ℂ) ^ n * ((-1 : ℝ) • deriv (iteratedDeriv n f) (-x)) := hcomp.deriv
    rw [hderiv, pow_succ, Complex.real_smul]
    push_cast
    ring

private lemma norm_iteratedDeriv_weight_neg_le {I : Set ℝ} (a : ℝ) (haI : a ∈ I)
    (k n : ℕ) (f : ExpDecaySchwartz I) (u : ℝ) :
    ‖u‖ ^ k * ‖iteratedDeriv n (fun v : ℝ ↦
      (Real.exp ((-a) * v) : ℂ) * f (expPosReal v)⁻¹) u‖ ≤
      seminorm ⟨a, haI⟩ k n f := by
  have heq : (fun v : ℝ ↦ (Real.exp ((-a) * v) : ℂ) * f (expPosReal v)⁻¹) =
      fun v : ℝ ↦ (weightSchwartz ⟨a, haI⟩ f : ℝ → ℂ) (-v) := by
    ext v
    rw [← expPosReal_neg, weightSchwartz_apply]
    dsimp only
    rw [mul_neg, neg_mul]
  rw [heq, iteratedDeriv_comp_neg _ ((weightSchwartz ⟨a, haI⟩ f).smooth ⊤) n u,
    norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have hle := le_seminorm ⟨a, haI⟩ k n f (-u)
  rw [norm_neg] at hle
  exact hle

private def invSymmCLMAux {I J : Set ℝ} (h : ∀ a ∈ J, -a ∈ I) :
    ExpDecaySchwartz I →L[ℂ] ExpDecaySchwartz J :=
  let lm : ExpDecaySchwartz I →ₗ[ℂ] ExpDecaySchwartz J :=
    { toFun := fun f ↦
        { toFun := fun t ↦ f t⁻¹
          smooth' := by
            have heq : (fun u : ℝ ↦ f (expPosReal u)⁻¹) =
                fun u : ℝ ↦ f (expPosReal (-u)) := by
              ext u
              rw [expPosReal_neg]
            rw [heq]
            exact f.smooth'.comp contDiff_neg
          decay' := fun a ha k n ↦ by
            refine ⟨seminorm ⟨-a, h a ha⟩ k n f, fun u ↦ ?_⟩
            simpa only [neg_neg] using norm_iteratedDeriv_weight_neg_le (-a) (h a ha) k n f u }
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  { toLinearMap := lm
    cont := WithSeminorms.continuous_of_isBounded (withSeminorms I) (withSeminorms J) lm
      fun ⟨a, k, n⟩ ↦ ⟨{(⟨-a.1, h a.1 a.2⟩, k, n)}, 1, fun f ↦ by
        simp only [Finset.sup_singleton, one_smul]
        change seminorm a k n (lm f) ≤ seminorm ⟨-a.1, h a.1 a.2⟩ k n f
        refine seminorm_le_bound a k n (lm f) (apply_nonneg _ f) fun u ↦ ?_
        have hle := norm_iteratedDeriv_weight_neg_le (-a.1) (h a.1 a.2) k n f u
        rw [neg_neg] at hle
        exact hle⟩ }

/-- Multiplicative inversion symmetry `f ↦ (t ↦ f t⁻¹)` as a topological `ℂ`-linear isomorphism
`ExpDecaySchwartz I ≃L[ℂ] ExpDecaySchwartz (-I)`. -/
def invSymmCLE (I : Set ℝ) : ExpDecaySchwartz I ≃L[ℂ] ExpDecaySchwartz (-I) :=
  ContinuousLinearEquiv.equivOfInverse
    (invSymmCLMAux (I := I) (J := -I) fun _ ha ↦ ha)
    (invSymmCLMAux (I := -I) (J := I) fun a ha ↦ by simpa using ha)
    (fun f ↦ by ext t; change f (t⁻¹)⁻¹ = f t; rw [inv_inv])
    (fun g ↦ by ext t; change g (t⁻¹)⁻¹ = g t; rw [inv_inv])

@[simp]
theorem invSymmCLE_apply (I : Set ℝ) (f : ExpDecaySchwartz I) (t : ℝ≥0ˣ) :
    invSymmCLE I f t = f t⁻¹ := by
  rfl

@[simp]
theorem invSymmCLE_symm_apply (I : Set ℝ) (g : ExpDecaySchwartz (-I)) (t : ℝ≥0ˣ) :
    (invSymmCLE I).symm g t = g t⁻¹ := by
  rfl

/-- `invSymmCLE I` is an isometric isomorphism with respect to reflected seminorms:
`seminorm a k n (invSymmCLE I f) = seminorm ⟨-a.1, a.2⟩ k n f`. -/
theorem seminorm_invSymmCLE (I : Set ℝ) (a : (-I : Set ℝ)) (k n : ℕ) (f : ExpDecaySchwartz I) :
    seminorm a k n (invSymmCLE I f) = seminorm ⟨-a.1, a.2⟩ k n f := by
  refine le_antisymm ?_ ?_
  · refine seminorm_le_bound a k n (invSymmCLE I f) (apply_nonneg _ f) fun u ↦ ?_
    have hle := norm_iteratedDeriv_weight_neg_le (-a.1) a.2 k n f u
    rw [neg_neg] at hle
    exact hle
  · refine seminorm_le_bound ⟨-a.1, a.2⟩ k n f (apply_nonneg _ (invSymmCLE I f)) fun u ↦ ?_
    have heq : (fun v : ℝ ↦ (Real.exp ((-a.1) * v) : ℂ) * f (expPosReal v)) =
        fun v : ℝ ↦ (Real.exp ((-a.1) * v) : ℂ) * (invSymmCLE I f) (expPosReal v)⁻¹ := by
      ext v
      rw [invSymmCLE_apply, inv_inv]
    rw [heq]
    exact norm_iteratedDeriv_weight_neg_le a.1 a.2 k n (invSymmCLE I f) u

/-- Inversion intertwines left translation by `t₀` with left translation by `t₀⁻¹` on
`ExpDecaySchwartz I`. -/
theorem invSymmCLE_leftTranslateCLM (I : Set ℝ) (t₀ : ℝ≥0ˣ) (f : ExpDecaySchwartz I) :
    invSymmCLE I (leftTranslateCLM t₀ f) = leftTranslateCLM t₀⁻¹ (invSymmCLE I f) := by
  ext t
  simp [mul_comm]

/-- Inversion intertwines multiplicative twists on `ExpDecaySchwartz I` and
`ExpDecaySchwartz (-I)` up to sign reversal of the exponent. -/
theorem twistPosCLM_invSymmCLE (I : Set ℝ) (a : (-I : Set ℝ)) (f : ExpDecaySchwartz I) :
    twistPosCLM a (invSymmCLE I f) =
      _root_.SchwartzBruhat.SchwartzPos.invSymmCLE (twistPosCLM ⟨-a.1, a.2⟩ f) := by
  ext t
  simp only [twistPosCLM_apply, invSymmCLE_apply,
    _root_.SchwartzBruhat.SchwartzPos.invSymmCLE_apply, Units.val_inv_eq_inv_val, NNReal.coe_inv]
  have ht : (0 : ℝ) < ((t : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr (Units.zero_lt t)
  rw [Real.inv_rpow ht.le, Real.rpow_neg ht.le, inv_inv]

/-- Inversion commutes with the canonical inclusion into `SchwartzPos` when `0 ∈ I`. -/
theorem ofMemZeroCLM_invSymmCLE {I : Set ℝ} (h0 : (0 : ℝ) ∈ I) (f : ExpDecaySchwartz I) :
    ofMemZeroCLM (show (0 : ℝ) ∈ -I by simpa using h0) (invSymmCLE I f) =
      _root_.SchwartzBruhat.SchwartzPos.invSymmCLE (ofMemZeroCLM h0 f) := by
  simpa only [ofMemZeroCLM_eq_twistPosCLM, neg_zero] using
    twistPosCLM_invSymmCLE I ⟨0, by simpa using h0⟩ f

/-! ### Subspace realization of `ExpDecaySchwartz I` inside `SchwartzPos` ($0 \in I$) -/

/-- Restricting along `J ⊆ I` preserves the canonical image in `SchwartzPos` when `0 ∈ J`. -/
theorem ofMemZeroCLM_restrictCLM {I J : Set ℝ} (h0J : (0 : ℝ) ∈ J) (hJI : J ⊆ I)
    (f : ExpDecaySchwartz I) :
    ofMemZeroCLM h0J (restrictCLM hJI f) = ofMemZeroCLM (hJI h0J) f := by
  ext t
  simp

/-- Intrinsic realization of `ExpDecaySchwartz I` as a `ℂ`-submodule of `SchwartzPos` whenever
`(0 : ℝ) ∈ I`. -/
def subspaceInSchwartzPos {I : Set ℝ} (h0 : (0 : ℝ) ∈ I) :
    Submodule ℂ _root_.SchwartzBruhat.SchwartzPos :=
  LinearMap.range (ofMemZeroCLM h0).toLinearMap

/-- Definitional unfolding of `subspaceInSchwartzPos`. -/
theorem subspaceInSchwartzPos_def {I : Set ℝ} (h0 : (0 : ℝ) ∈ I) :
    subspaceInSchwartzPos h0 = LinearMap.range (ofMemZeroCLM h0).toLinearMap := by
  rfl

/-- Quantitative decay characterization of `subspaceInSchwartzPos h0`. -/
theorem mem_subspaceInSchwartzPos_iff {I : Set ℝ} (h0 : (0 : ℝ) ∈ I)
    (φ : _root_.SchwartzBruhat.SchwartzPos) :
    φ ∈ subspaceInSchwartzPos h0 ↔
      ∀ a ∈ I, ∀ k n : ℕ, ∃ C : ℝ, ∀ u : ℝ,
        ‖u‖ ^ k * ‖iteratedDeriv n
          (fun v : ℝ ↦ (Real.exp (a * v) : ℂ) * φ (expPosReal v)) u‖ ≤ C := by
  rw [subspaceInSchwartzPos_def]
  constructor
  · rintro ⟨f, hfeq⟩ a ha k n
    obtain ⟨C, hC⟩ := f.decay' a ha k n
    refine ⟨C, fun u ↦ ?_⟩
    have hφ : ∀ t : ℝ≥0ˣ, φ t = f t := fun t ↦ by
      rw [← hfeq, ContinuousLinearMap.coe_coe, ofMemZeroCLM_apply]
    simp only [hφ]
    exact hC u
  · intro h
    have hsmooth : ContDiff ℝ ∞ (fun u : ℝ ↦ φ (expPosReal u)) := by
      have heq : (fun u : ℝ ↦ φ (expPosReal u)) =
          (_root_.SchwartzBruhat.SchwartzPos.expCLE φ : ℝ → ℂ) := by
        ext u
        rw [_root_.SchwartzBruhat.SchwartzPos.expCLE_apply]
        rfl
      rw [heq]
      exact (_root_.SchwartzBruhat.SchwartzPos.expCLE φ).smooth ⊤
    let f : ExpDecaySchwartz I :=
      { toFun := φ
        smooth' := hsmooth
        decay' := h }
    refine ⟨f, ?_⟩
    ext t
    simp [f]

/-- Exponential-twist characterization in `𝓢(ℝ, ℂ)` of `subspaceInSchwartzPos h0`. -/
theorem mem_subspaceInSchwartzPos_iff_exists_schwartzReal {I : Set ℝ} (h0 : (0 : ℝ) ∈ I)
    (φ : _root_.SchwartzBruhat.SchwartzPos) :
    φ ∈ subspaceInSchwartzPos h0 ↔
      ∀ a ∈ I, ∃ ψ : 𝓢(ℝ, ℂ), ∀ u : ℝ,
        (Real.exp (a * u) : ℂ) * φ (expPosReal u) = ψ u := by
  constructor
  · rw [subspaceInSchwartzPos_def]
    rintro ⟨f, rfl⟩ a ha
    refine ⟨weightSchwartz ⟨a, ha⟩ f, fun u ↦ ?_⟩
    simp
  · intro h
    rw [mem_subspaceInSchwartzPos_iff h0]
    intro a ha k n
    obtain ⟨ψ, hψ⟩ := h a ha
    obtain ⟨C, hC⟩ := ψ.decay' k n
    refine ⟨C, fun u ↦ ?_⟩
    rw [show (fun v : ℝ ↦ (Real.exp (a * v) : ℂ) * φ (expPosReal v)) = (ψ : ℝ → ℂ) from
      funext hψ, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact hC u

/-- Multiplicative-twist characterization in `SchwartzPos` of `subspaceInSchwartzPos h0`:
`φ ∈ S_I(ℝ>0)` iff `t ↦ t ^ a * φ t` belongs to `SchwartzPos` for all `a ∈ I`. -/
theorem mem_subspaceInSchwartzPos_iff_exists_schwartzPos {I : Set ℝ} (h0 : (0 : ℝ) ∈ I)
    (φ : _root_.SchwartzBruhat.SchwartzPos) :
    φ ∈ subspaceInSchwartzPos h0 ↔
      ∀ a ∈ I, ∃ ψ : _root_.SchwartzBruhat.SchwartzPos, ∀ t : ℝ≥0ˣ,
        ((((t : ℝ≥0) : ℝ) ^ a : ℝ) : ℂ) * φ t = ψ t := by
  constructor
  · rw [subspaceInSchwartzPos_def]
    rintro ⟨f, rfl⟩ a ha
    refine ⟨twistPosCLM ⟨a, ha⟩ f, fun t ↦ ?_⟩
    simp
  · intro h
    rw [mem_subspaceInSchwartzPos_iff_exists_schwartzReal h0]
    intro a ha
    obtain ⟨ψ, hψ⟩ := h a ha
    refine ⟨_root_.SchwartzBruhat.SchwartzPos.expCLE ψ, fun u ↦ ?_⟩
    have hexp : expPosReal u = _root_.SchwartzBruhat.expPosHomeo u := by
      apply Units.ext
      apply NNReal.coe_injective
      simp
    rw [_root_.SchwartzBruhat.SchwartzPos.expCLE_apply, ← hexp, ← hψ (expPosReal u)]
    have hpos : (0 : ℝ) < ((expPosReal u : ℝ≥0) : ℝ) :=
      NNReal.coe_pos.mpr (Units.zero_lt (expPosReal u))
    rw [Real.rpow_def_of_pos hpos, log_expPosReal, mul_comm u a]

/-- Antitonicity of `subspaceInSchwartzPos` in the exponent set: larger `I` yields a smaller
subspace of `SchwartzPos`. -/
theorem subspaceInSchwartzPos_anti {I J : Set ℝ} (h0J : (0 : ℝ) ∈ J) (hJI : J ⊆ I) :
    subspaceInSchwartzPos (hJI h0J) ≤ subspaceInSchwartzPos h0J := by
  rw [subspaceInSchwartzPos_def, subspaceInSchwartzPos_def]
  rintro φ ⟨f, rfl⟩
  exact ⟨restrictCLM hJI f, ofMemZeroCLM_restrictCLM h0J hJI f⟩

/-- For the singleton exponent set `{0}`, `subspaceInSchwartzPos` is all of `SchwartzPos`. -/
theorem subspaceInSchwartzPos_singleton_zero :
    subspaceInSchwartzPos (Set.mem_singleton (0 : ℝ)) = ⊤ := by
  rw [eq_top_iff, subspaceInSchwartzPos_def]
  intro φ _
  refine ⟨expDecaySchwartzSingletonZeroEquivSchwartzPos.symm φ, ?_⟩
  ext t
  simp

/-- Continuous linear bijection from `ExpDecaySchwartz I` onto `subspaceInSchwartzPos h0`
equipped with the subspace topology inherited from `SchwartzPos`. (Notice that for `I ≠ {0}`,
the intrinsic projective Fréchet topology on `ExpDecaySchwartz I` is strictly finer than this
subspace topology.) -/
def toSubspaceCLM {I : Set ℝ} (h0 : (0 : ℝ) ∈ I) :
    ExpDecaySchwartz I →L[ℂ] subspaceInSchwartzPos h0 :=
  (ofMemZeroCLM h0).codRestrict (subspaceInSchwartzPos h0) fun f ↦
    LinearMap.mem_range_self _ f

@[simp]
theorem coe_toSubspaceCLM {I : Set ℝ} (h0 : (0 : ℝ) ∈ I) (f : ExpDecaySchwartz I) :
    ((toSubspaceCLM h0 f : subspaceInSchwartzPos h0) : _root_.SchwartzBruhat.SchwartzPos) =
      ofMemZeroCLM h0 f := by
  rfl

/-- `toSubspaceCLM h0` is bijective onto `subspaceInSchwartzPos h0`. -/
theorem toSubspaceCLM_bijective {I : Set ℝ} (h0 : (0 : ℝ) ∈ I) :
    Function.Bijective (toSubspaceCLM h0) := by
  refine ⟨fun f g hfg ↦ ofMemZeroCLM_injective h0 (congrArg Subtype.val hfg), ?_⟩
  rintro ⟨φ, hφ⟩
  rw [subspaceInSchwartzPos_def] at hφ
  rcases hφ with ⟨f, rfl⟩
  exact ⟨f, rfl⟩

/-- Endowed with the subspace topology inherited from `SchwartzPos`, `subspaceInSchwartzPos h0`
is nuclear over `ℂ`. -/
theorem isNuclearSpace_subspaceInSchwartzPos {I : Set ℝ} (h0 : (0 : ℝ) ∈ I) :
    IsNuclearSpace ℂ (subspaceInSchwartzPos h0) :=
  let _ : IsNuclearSpace ℂ _root_.SchwartzBruhat.SchwartzPos :=
    _root_.SchwartzBruhat.SchwartzPos.isNuclearSpace
  IsNuclearSpace.submodule (subspaceInSchwartzPos h0)

/-- Every subspace `subspaceInSchwartzPos h0` contains `TestFunctionPos` and is therefore dense
in `SchwartzPos`. -/
theorem dense_subspaceInSchwartzPos {I : Set ℝ} (h0 : (0 : ℝ) ∈ I) :
    Dense (subspaceInSchwartzPos h0 : Set _root_.SchwartzBruhat.SchwartzPos) := by
  refine _root_.SchwartzBruhat.SchwartzPos.denseRange_ofTestFunctionPosCLM.mono ?_
  rintro _ ⟨g, rfl⟩
  let f : ExpDecaySchwartz I :=
    (expDecaySchwartzEquivExpSchwartzPos I).symm
      (_root_.SchwartzBruhat.ExpSchwartzPos.ofTestFunctionPosCLM I g)
  rw [subspaceInSchwartzPos_def]
  refine ⟨f, ?_⟩
  ext t
  simp [f]

/-! ### Special exponential-decay subspaces $\mathcal{S}_{SE}$, $\check{\mathcal{S}}_{SE}$, and
$\mathcal{S}_E$ -/

/-- The space $\mathcal{S}_{SE}$ of Schwartz functions on `ℝ>0` with superexponential (faster
than all powers $t^{-a}$, $a \ge 0$) decay as $t \to +\infty$, realized as the submodule
`subspaceInSchwartzPos` for `I = [0, ∞)`. -/
def subspaceSE : Submodule ℂ _root_.SchwartzBruhat.SchwartzPos :=
  subspaceInSchwartzPos (Set.mem_Ici.mpr le_rfl : (0 : ℝ) ∈ Set.Ici (0 : ℝ))

/-- Definitional unfolding of `subspaceSE`. -/
theorem subspaceSE_def :
    subspaceSE = subspaceInSchwartzPos (Set.mem_Ici.mpr le_rfl : (0 : ℝ) ∈ Set.Ici (0 : ℝ)) := by
  rfl

/-- The space $\check{\mathcal{S}}_{SE}$ of Schwartz functions on `ℝ>0` with superexponential
decay as $t \to 0^+$, realized as the submodule `subspaceInSchwartzPos` for `I = (-∞, 0]`. -/
def subspaceCheckSE : Submodule ℂ _root_.SchwartzBruhat.SchwartzPos :=
  subspaceInSchwartzPos (Set.mem_Iic.mpr le_rfl : (0 : ℝ) ∈ Set.Iic (0 : ℝ))

/-- Definitional unfolding of `subspaceCheckSE`. -/
theorem subspaceCheckSE_def :
    subspaceCheckSE =
      subspaceInSchwartzPos (Set.mem_Iic.mpr le_rfl : (0 : ℝ) ∈ Set.Iic (0 : ℝ)) := by
  rfl

/-- The space $\mathcal{S}_E$ of entire superexponentially decaying Schwartz functions on `ℝ>0`
at both $t \to 0^+$ and $t \to +\infty$, realized as `subspaceInSchwartzPos` for `I = ℝ`. -/
def subspaceEntire : Submodule ℂ _root_.SchwartzBruhat.SchwartzPos :=
  subspaceInSchwartzPos (Set.mem_univ (0 : ℝ))

/-- Definitional unfolding of `subspaceEntire`. -/
theorem subspaceEntire_def :
    subspaceEntire = subspaceInSchwartzPos (Set.mem_univ (0 : ℝ)) := by
  rfl

/-- Multiplicative-twist characterization of `subspaceSE`. -/
theorem mem_subspaceSE_iff (φ : _root_.SchwartzBruhat.SchwartzPos) :
    φ ∈ subspaceSE ↔
      ∀ a : ℝ, 0 ≤ a → ∃ ψ : _root_.SchwartzBruhat.SchwartzPos, ∀ t : ℝ≥0ˣ,
        ((((t : ℝ≥0) : ℝ) ^ a : ℝ) : ℂ) * φ t = ψ t := by
  rw [subspaceSE_def]
  exact mem_subspaceInSchwartzPos_iff_exists_schwartzPos (Set.mem_Ici.mpr le_rfl) φ

/-- Quantitative decay characterization of `subspaceSE`. -/
theorem mem_subspaceSE_iff_decay (φ : _root_.SchwartzBruhat.SchwartzPos) :
    φ ∈ subspaceSE ↔
      ∀ a : ℝ, 0 ≤ a → ∀ k n : ℕ, ∃ C : ℝ, ∀ u : ℝ,
        ‖u‖ ^ k * ‖iteratedDeriv n
          (fun v : ℝ ↦ (Real.exp (a * v) : ℂ) * φ (expPosReal v)) u‖ ≤ C := by
  rw [subspaceSE_def]
  exact mem_subspaceInSchwartzPos_iff (Set.mem_Ici.mpr le_rfl) φ

/-- Multiplicative-twist characterization of `subspaceCheckSE`. -/
theorem mem_subspaceCheckSE_iff (φ : _root_.SchwartzBruhat.SchwartzPos) :
    φ ∈ subspaceCheckSE ↔
      ∀ a : ℝ, a ≤ 0 → ∃ ψ : _root_.SchwartzBruhat.SchwartzPos, ∀ t : ℝ≥0ˣ,
        ((((t : ℝ≥0) : ℝ) ^ a : ℝ) : ℂ) * φ t = ψ t := by
  rw [subspaceCheckSE_def]
  exact mem_subspaceInSchwartzPos_iff_exists_schwartzPos (Set.mem_Iic.mpr le_rfl) φ

/-- Quantitative decay characterization of `subspaceCheckSE`. -/
theorem mem_subspaceCheckSE_iff_decay (φ : _root_.SchwartzBruhat.SchwartzPos) :
    φ ∈ subspaceCheckSE ↔
      ∀ a : ℝ, a ≤ 0 → ∀ k n : ℕ, ∃ C : ℝ, ∀ u : ℝ,
        ‖u‖ ^ k * ‖iteratedDeriv n
          (fun v : ℝ ↦ (Real.exp (a * v) : ℂ) * φ (expPosReal v)) u‖ ≤ C := by
  rw [subspaceCheckSE_def]
  exact mem_subspaceInSchwartzPos_iff (Set.mem_Iic.mpr le_rfl) φ

/-- Multiplicative-twist characterization of `subspaceEntire`. -/
theorem mem_subspaceEntire_iff (φ : _root_.SchwartzBruhat.SchwartzPos) :
    φ ∈ subspaceEntire ↔
      ∀ a : ℝ, ∃ ψ : _root_.SchwartzBruhat.SchwartzPos, ∀ t : ℝ≥0ˣ,
        ((((t : ℝ≥0) : ℝ) ^ a : ℝ) : ℂ) * φ t = ψ t := by
  rw [subspaceEntire_def]
  simpa only [Set.mem_univ, forall_true_left] using
    mem_subspaceInSchwartzPos_iff_exists_schwartzPos (Set.mem_univ (0 : ℝ)) φ

/-- Quantitative decay characterization of `subspaceEntire`. -/
theorem mem_subspaceEntire_iff_decay (φ : _root_.SchwartzBruhat.SchwartzPos) :
    φ ∈ subspaceEntire ↔
      ∀ a : ℝ, ∀ k n : ℕ, ∃ C : ℝ, ∀ u : ℝ,
        ‖u‖ ^ k * ‖iteratedDeriv n
          (fun v : ℝ ↦ (Real.exp (a * v) : ℂ) * φ (expPosReal v)) u‖ ≤ C := by
  rw [subspaceEntire_def]
  simpa only [Set.mem_univ, forall_true_left] using
    mem_subspaceInSchwartzPos_iff (Set.mem_univ (0 : ℝ)) φ

/-- $\mathcal{S}_E = \mathcal{S}_{SE} \cap \check{\mathcal{S}}_{SE}$ inside `SchwartzPos`. -/
theorem subspaceEntire_eq_inf : subspaceEntire = subspaceSE ⊓ subspaceCheckSE := by
  ext φ
  rw [Submodule.mem_inf, mem_subspaceEntire_iff, mem_subspaceSE_iff, mem_subspaceCheckSE_iff]
  constructor
  · intro h
    exact ⟨fun a _ ↦ h a, fun a _ ↦ h a⟩
  · rintro ⟨h1, h2⟩ a
    rcases le_total 0 a with ha | ha
    · exact h1 a ha
    · exact h2 a ha

private lemma exists_schwartzPos_twist_invSymm (φ : _root_.SchwartzBruhat.SchwartzPos) (a : ℝ)
    (h : ∃ χ : _root_.SchwartzBruhat.SchwartzPos, ∀ t : ℝ≥0ˣ,
      ((((t : ℝ≥0) : ℝ) ^ (-a) : ℝ) : ℂ) * φ t = χ t) :
    ∃ χ' : _root_.SchwartzBruhat.SchwartzPos, ∀ t : ℝ≥0ˣ,
      ((((t : ℝ≥0) : ℝ) ^ a : ℝ) : ℂ) *
        _root_.SchwartzBruhat.SchwartzPos.invSymmCLE φ t = χ' t := by
  obtain ⟨χ, hχ⟩ := h
  refine ⟨_root_.SchwartzBruhat.SchwartzPos.invSymmCLE χ, fun t ↦ ?_⟩
  rw [_root_.SchwartzBruhat.SchwartzPos.invSymmCLE_apply,
    _root_.SchwartzBruhat.SchwartzPos.invSymmCLE_apply, ← hχ t⁻¹]
  have ht : (0 : ℝ) < ((t : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr (Units.zero_lt t)
  simp only [Units.val_inv_eq_inv_val, NNReal.coe_inv]
  rw [Real.inv_rpow ht.le, Real.rpow_neg ht.le, inv_inv]

/-- Inversion $t \mapsto t^{-1}$ maps `subspaceSE` onto `subspaceCheckSE`. -/
theorem subspaceSE_map_invSymmCLE :
    Submodule.map _root_.SchwartzBruhat.SchwartzPos.invSymmCLE.toLinearMap subspaceSE =
      subspaceCheckSE := by
  ext φ
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨ψ, hψ, rfl⟩
    change _root_.SchwartzBruhat.SchwartzPos.invSymmCLE ψ ∈ subspaceCheckSE
    change ψ ∈ subspaceSE at hψ
    rw [mem_subspaceCheckSE_iff]
    rw [mem_subspaceSE_iff] at hψ
    intro a ha
    exact exists_schwartzPos_twist_invSymm ψ a (hψ (-a) (neg_nonneg.mpr ha))
  · intro hφ
    refine ⟨_root_.SchwartzBruhat.SchwartzPos.invSymmCLE φ, ?_, ?_⟩
    · rw [mem_subspaceSE_iff]
      rw [mem_subspaceCheckSE_iff] at hφ
      intro a ha
      exact exists_schwartzPos_twist_invSymm φ a (hφ (-a) (neg_nonpos.mpr ha))
    · exact _root_.SchwartzBruhat.SchwartzPos.invSymmCLE_invSymmCLE φ

/-- Inversion $t \mapsto t^{-1}$ maps `subspaceCheckSE` onto `subspaceSE`. -/
theorem subspaceCheckSE_map_invSymmCLE :
    Submodule.map _root_.SchwartzBruhat.SchwartzPos.invSymmCLE.toLinearMap subspaceCheckSE =
      subspaceSE := by
  ext φ
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨ψ, hψ, rfl⟩
    change ψ ∈ subspaceCheckSE at hψ
    rw [← subspaceSE_map_invSymmCLE, Submodule.mem_map] at hψ
    rcases hψ with ⟨χ, hχ, hχeq⟩
    change _root_.SchwartzBruhat.SchwartzPos.invSymmCLE ψ ∈ subspaceSE
    have hψeq : _root_.SchwartzBruhat.SchwartzPos.invSymmCLE χ = ψ := hχeq
    rw [← hψeq, _root_.SchwartzBruhat.SchwartzPos.invSymmCLE_invSymmCLE]
    exact hχ
  · intro hφ
    refine ⟨_root_.SchwartzBruhat.SchwartzPos.invSymmCLE φ, ?_, ?_⟩
    · rw [← subspaceSE_map_invSymmCLE, Submodule.mem_map]
      exact ⟨φ, hφ, rfl⟩
    · exact _root_.SchwartzBruhat.SchwartzPos.invSymmCLE_invSymmCLE φ

/-- Inversion $t \mapsto t^{-1}$ preserves `subspaceEntire`. -/
theorem subspaceEntire_map_invSymmCLE :
    Submodule.map _root_.SchwartzBruhat.SchwartzPos.invSymmCLE.toLinearMap subspaceEntire =
      subspaceEntire := by
  ext φ
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨ψ, hψ, rfl⟩
    change _root_.SchwartzBruhat.SchwartzPos.invSymmCLE ψ ∈ subspaceEntire
    change ψ ∈ subspaceEntire at hψ
    rw [mem_subspaceEntire_iff] at hψ ⊢
    intro a
    exact exists_schwartzPos_twist_invSymm ψ a (hψ (-a))
  · intro hφ
    refine ⟨_root_.SchwartzBruhat.SchwartzPos.invSymmCLE φ, ?_, ?_⟩
    · rw [mem_subspaceEntire_iff] at hφ ⊢
      intro a
      exact exists_schwartzPos_twist_invSymm φ a (hφ (-a))
    · exact _root_.SchwartzBruhat.SchwartzPos.invSymmCLE_invSymmCLE φ

/-- Topological `ℂ`-linear isomorphism $\mathcal{S}_{SE} \simeqL[\mathbb{C}]
\check{\mathcal{S}}_{SE}$ induced by $t \mapsto t^{-1}$. -/
def invSymmSEEquivCheckSE :
    ExpDecaySchwartz (Set.Ici (0 : ℝ)) ≃L[ℂ] ExpDecaySchwartz (Set.Iic (0 : ℝ)) :=
  ContinuousLinearEquiv.equivOfInverse
    ((restrictCLM (show Set.Iic (0 : ℝ) ⊆ -Set.Ici (0 : ℝ) from fun _ ha ↦ by simpa using ha))
      |>.comp (invSymmCLE (Set.Ici (0 : ℝ))).toContinuousLinearMap)
    ((restrictCLM (show Set.Ici (0 : ℝ) ⊆ -Set.Iic (0 : ℝ) from fun _ ha ↦ by simpa using ha))
      |>.comp (invSymmCLE (Set.Iic (0 : ℝ))).toContinuousLinearMap)
    (fun f ↦ by ext t; simp)
    (fun g ↦ by ext t; simp)

@[simp]
theorem invSymmSEEquivCheckSE_apply (f : ExpDecaySchwartz (Set.Ici (0 : ℝ))) (t : ℝ≥0ˣ) :
    invSymmSEEquivCheckSE f t = f t⁻¹ := by
  change (restrictCLM _ (invSymmCLE (Set.Ici (0 : ℝ)) f)) t = f t⁻¹
  simp

@[simp]
theorem invSymmSEEquivCheckSE_symm_apply (g : ExpDecaySchwartz (Set.Iic (0 : ℝ))) (t : ℝ≥0ˣ) :
    invSymmSEEquivCheckSE.symm g t = g t⁻¹ := by
  change (restrictCLM _ (invSymmCLE (Set.Iic (0 : ℝ)) g)) t = g t⁻¹
  simp

/-! ### Non-vacuity and strict-inclusion separation witnesses -/

/-- The log-Gaussian `t ↦ exp(-(log t)^2)` belongs to `subspaceEntire` (and hence to
`subspaceSE` and `subspaceCheckSE`). -/
theorem logGaussian_mem_subspaceEntire :
    ofMemZeroCLM (Set.mem_univ (0 : ℝ)) (logGaussian Set.univ) ∈ subspaceEntire := by
  rw [subspaceEntire_def, subspaceInSchwartzPos_def]
  exact ⟨logGaussian Set.univ, rfl⟩

/-- The image of `logGaussian Set.univ` in `SchwartzPos` is nonzero. -/
theorem ofMemZeroCLM_logGaussian_ne_zero :
    ofMemZeroCLM (Set.mem_univ (0 : ℝ)) (logGaussian Set.univ) ≠ 0 := by
  intro h
  have h1 := DFunLike.congr_fun h (1 : ℝ≥0ˣ)
  rw [ofMemZeroCLM_apply, logGaussian_apply] at h1
  change Complex.exp (-(Real.log (((1 : ℝ≥0ˣ) : ℝ≥0) : ℝ) : ℂ) ^ 2) = 0 at h1
  simp at h1

/-- `subspaceEntire` is nontrivial (not equal to `⊥`). -/
theorem subspaceEntire_ne_bot : subspaceEntire ≠ ⊥ := by
  intro hbot
  have hmem := logGaussian_mem_subspaceEntire
  rw [hbot, Submodule.mem_bot] at hmem
  exact ofMemZeroCLM_logGaussian_ne_zero hmem

private lemma rightExpCutoff_decay (a : ℝ) (ha : a ≤ 0) (k n : ℕ) :
    ∃ C : ℝ, ∀ u : ℝ,
      ‖u‖ ^ k * ‖iteratedDeriv n
        (fun v : ℝ ↦ (Real.exp (a * v) : ℂ) *
          ((Real.smoothTransition v * Real.exp (-v) : ℝ) : ℂ)) u‖ ≤ C := by
  let F : ℝ → ℂ := fun v ↦
    ((Real.smoothTransition v * Real.exp ((a - 1) * v) : ℝ) : ℂ)
  have hF_eq : (fun v : ℝ ↦ (Real.exp (a * v) : ℂ) *
      ((Real.smoothTransition v * Real.exp (-v) : ℝ) : ℂ)) = F := by
    ext v
    dsimp [F]
    rw [← Complex.ofReal_mul]
    congr 1
    rw [← mul_assoc, mul_comm (Real.exp (a * v)), mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [hF_eq]
  have hF_cd : ContDiff ℝ ∞ F :=
    Complex.ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.mul
      (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)))
  let g : ℝ → ℝ := fun u ↦ ‖u‖ ^ k * ‖iteratedDeriv n F u‖
  have hg_cont : Continuous g :=
    (continuous_norm.pow k).mul
      ((hF_cd.continuous_iteratedDeriv n (by exact_mod_cast le_top)).norm)
  obtain ⟨u₀, _, hu₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ), left_mem_Icc.mpr zero_le_one⟩ hg_cont.continuousOn
  let C₁ : ℝ := g u₀
  have hC₁_nn : 0 ≤ C₁ := by dsimp [C₁, g]; positivity
  refine ⟨max C₁ (|a - 1| ^ n * (k.factorial : ℝ)), fun u ↦ ?_⟩
  rcases lt_or_ge u 0 with hu0 | hu0
  · have hev : F =ᶠ[𝓝 u] 0 := by
      filter_upwards [isOpen_Iio.mem_nhds hu0] with v (hv : v < 0)
      simp [F, Real.smoothTransition.zero_of_nonpos hv.le]
    have hzero : iteratedDeriv n F u = 0 := by
      rw [hev.iteratedDeriv_eq n]
      simp
    change g u ≤ _
    rw [show g u = 0 by simp [g, hzero]]
    exact le_max_of_le_left hC₁_nn
  · rcases le_or_gt u 1 with hu1 | hu1
    · exact (hu₀_max ⟨hu0, hu1⟩).trans (le_max_left _ _)
    · have hev : F =ᶠ[𝓝 u] fun v : ℝ ↦ (Real.exp ((a - 1) * v) : ℂ) := by
        filter_upwards [isOpen_Ioi.mem_nhds hu1] with v (hv : 1 < v)
        simp [F, Real.smoothTransition.one_of_one_le hv.le]
      rw [hev.iteratedDeriv_eq n, _root_.SchwartzBruhat.ExpSchwartz.iteratedDeriv_exp_mul,
        norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs, abs_of_nonneg hu0]
      have hexp_le : Real.exp ((a - 1) * u) ≤ Real.exp (-u) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hpow_le : u ^ k * Real.exp (-u) ≤ (k.factorial : ℝ) := by
        have h1 := Real.pow_div_factorial_le_exp u hu0 k
        have hpos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
        rw [div_le_iff₀ hpos] at h1
        rw [Real.exp_neg]
        calc u ^ k * (Real.exp u)⁻¹ ≤ ((Real.exp u) * (k.factorial : ℝ)) * (Real.exp u)⁻¹ :=
              mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr (Real.exp_pos u).le)
          _ = (k.factorial : ℝ) := by
              rw [mul_assoc, mul_comm (k.factorial : ℝ), ← mul_assoc,
                mul_inv_cancel₀ (Real.exp_pos u).ne', one_mul]
      calc u ^ k * (|a - 1| ^ n * Real.exp ((a - 1) * u))
          = |a - 1| ^ n * (u ^ k * Real.exp ((a - 1) * u)) := by ring
        _ ≤ |a - 1| ^ n * (u ^ k * Real.exp (-u)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hexp_le (pow_nonneg hu0 k)) (by positivity)
        _ ≤ |a - 1| ^ n * (k.factorial : ℝ) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ ≤ max C₁ (|a - 1| ^ n * (k.factorial : ℝ)) := le_max_right _ _

/-- Explicit function `t ↦ Real.smoothTransition (log t) * t⁻¹` lying in
`ExpDecaySchwartz (Set.Iic 0)` (hence in `subspaceCheckSE`) but not in `subspaceSE`. -/
def rightExpCutoff : ExpDecaySchwartz (Set.Iic (0 : ℝ)) where
  toFun t :=
    ((Real.smoothTransition (Real.log ((t : ℝ≥0) : ℝ)) *
      Real.exp (-Real.log ((t : ℝ≥0) : ℝ)) : ℝ) : ℂ)
  smooth' := by
    have heq : (fun u : ℝ ↦
        ((Real.smoothTransition (Real.log ((expPosReal u : ℝ≥0) : ℝ)) *
          Real.exp (-Real.log ((expPosReal u : ℝ≥0) : ℝ)) : ℝ) : ℂ)) =
        fun u : ℝ ↦ ((Real.smoothTransition u * Real.exp (-u) : ℝ) : ℂ) := by
      ext u
      rw [log_expPosReal]
    rw [heq]
    exact Complex.ofRealCLM.contDiff.comp
      (Real.smoothTransition.contDiff.mul (Real.contDiff_exp.comp contDiff_neg))
  decay' := fun a ha k n ↦ by
    have heq : (fun v : ℝ ↦ (Real.exp (a * v) : ℂ) *
        ((Real.smoothTransition (Real.log ((expPosReal v : ℝ≥0) : ℝ)) *
          Real.exp (-Real.log ((expPosReal v : ℝ≥0) : ℝ)) : ℝ) : ℂ)) =
        fun v : ℝ ↦ (Real.exp (a * v) : ℂ) *
          ((Real.smoothTransition v * Real.exp (-v) : ℝ) : ℂ) := by
      ext v
      rw [log_expPosReal]
    rw [heq]
    exact rightExpCutoff_decay a ha k n

@[simp]
theorem rightExpCutoff_apply (t : ℝ≥0ˣ) :
    rightExpCutoff t =
      ((Real.smoothTransition (Real.log ((t : ℝ≥0) : ℝ)) *
        Real.exp (-Real.log ((t : ℝ≥0) : ℝ)) : ℝ) : ℂ) := by
  rfl

/-- The canonical image of `rightExpCutoff` lies in `subspaceCheckSE`. -/
theorem rightExpCutoff_mem_subspaceCheckSE :
    ofMemZeroCLM (Set.mem_Iic.mpr le_rfl : (0 : ℝ) ∈ Set.Iic (0 : ℝ)) rightExpCutoff ∈
      subspaceCheckSE := by
  rw [subspaceCheckSE_def, subspaceInSchwartzPos_def]
  exact ⟨rightExpCutoff, rfl⟩

/-- The canonical image of `rightExpCutoff` does not lie in `subspaceSE`. -/
theorem rightExpCutoff_notMem_subspaceSE :
    ofMemZeroCLM (Set.mem_Iic.mpr le_rfl : (0 : ℝ) ∈ Set.Iic (0 : ℝ)) rightExpCutoff ∉
      subspaceSE := by
  intro hmem
  rw [mem_subspaceSE_iff_decay] at hmem
  obtain ⟨C, hC⟩ := hmem 2 (by norm_num) 0 0
  let u : ℝ := max 1 C
  have hu1 : 1 ≤ u := le_max_left 1 C
  have huC : C ≤ u := le_max_right 1 C
  have hval := hC u
  rw [pow_zero, one_mul, iteratedDeriv_zero, ofMemZeroCLM_apply, rightExpCutoff_apply,
    log_expPosReal, Real.smoothTransition.one_of_one_le hu1, one_mul, ← Complex.ofReal_mul,
    ← Real.exp_add, show (2 : ℝ) * u + -u = u by ring, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos u).le] at hval
  linarith [Real.add_one_le_exp u]

/-- The inverted image of `rightExpCutoff` lies in `subspaceSE`. -/
theorem inv_rightExpCutoff_mem_subspaceSE :
    _root_.SchwartzBruhat.SchwartzPos.invSymmCLE
        (ofMemZeroCLM (Set.mem_Iic.mpr le_rfl : (0 : ℝ) ∈ Set.Iic (0 : ℝ)) rightExpCutoff) ∈
      subspaceSE := by
  rw [← subspaceCheckSE_map_invSymmCLE, Submodule.mem_map]
  exact ⟨ofMemZeroCLM (Set.mem_Iic.mpr le_rfl) rightExpCutoff,
    rightExpCutoff_mem_subspaceCheckSE, rfl⟩

/-- The inverted image of `rightExpCutoff` does not lie in `subspaceCheckSE`. -/
theorem inv_rightExpCutoff_notMem_subspaceCheckSE :
    _root_.SchwartzBruhat.SchwartzPos.invSymmCLE
        (ofMemZeroCLM (Set.mem_Iic.mpr le_rfl : (0 : ℝ) ∈ Set.Iic (0 : ℝ)) rightExpCutoff) ∉
      subspaceCheckSE := by
  intro hmem
  have h1 : _root_.SchwartzBruhat.SchwartzPos.invSymmCLE
      (_root_.SchwartzBruhat.SchwartzPos.invSymmCLE
        (ofMemZeroCLM (Set.mem_Iic.mpr le_rfl : (0 : ℝ) ∈ Set.Iic (0 : ℝ)) rightExpCutoff)) ∈
      subspaceSE := by
    rw [← subspaceCheckSE_map_invSymmCLE, Submodule.mem_map]
    exact ⟨_, hmem, rfl⟩
  rw [_root_.SchwartzBruhat.SchwartzPos.invSymmCLE_invSymmCLE] at h1
  exact rightExpCutoff_notMem_subspaceSE h1

/-- Strict inclusion $\mathcal{S}_E \subsetneq \mathcal{S}_{SE}$. -/
theorem subspaceEntire_lt_subspaceSE : subspaceEntire < subspaceSE := by
  rw [subspaceEntire_eq_inf]
  refine lt_of_le_of_ne inf_le_left fun heq ↦ ?_
  have hmem : _root_.SchwartzBruhat.SchwartzPos.invSymmCLE
      (ofMemZeroCLM (Set.mem_Iic.mpr le_rfl) rightExpCutoff) ∈
      subspaceSE ⊓ subspaceCheckSE :=
    heq.symm ▸ inv_rightExpCutoff_mem_subspaceSE
  exact inv_rightExpCutoff_notMem_subspaceCheckSE hmem.2

/-- Strict inclusion $\mathcal{S}_E \subsetneq \check{\mathcal{S}}_{SE}$. -/
theorem subspaceEntire_lt_subspaceCheckSE : subspaceEntire < subspaceCheckSE := by
  rw [subspaceEntire_eq_inf]
  refine lt_of_le_of_ne inf_le_right fun heq ↦ ?_
  have hmem : ofMemZeroCLM (Set.mem_Iic.mpr le_rfl) rightExpCutoff ∈
      subspaceSE ⊓ subspaceCheckSE :=
    heq.symm ▸ rightExpCutoff_mem_subspaceCheckSE
  exact rightExpCutoff_notMem_subspaceSE hmem.1

/-- Strict inclusion $\mathcal{S}_{SE} \subsetneq \mathcal{S}(\mathbb{R}_{>0})$. -/
theorem subspaceSE_lt_top : subspaceSE < ⊤ :=
  lt_top_iff_ne_top.mpr fun htop ↦ rightExpCutoff_notMem_subspaceSE (htop ▸ Submodule.mem_top)

/-- Strict inclusion $\check{\mathcal{S}}_{SE} \subsetneq \mathcal{S}(\mathbb{R}_{>0})$. -/
theorem subspaceCheckSE_lt_top : subspaceCheckSE < ⊤ :=
  lt_top_iff_ne_top.mpr fun htop ↦
    inv_rightExpCutoff_notMem_subspaceCheckSE (htop ▸ Submodule.mem_top)

end ExpDecaySchwartz

end HarmonicAnalysis.SchwartzBruhat

namespace SchwartzBruhat.ExpSchwartzPos

/-- Multiplicative inversion symmetry `f ↦ (t ↦ f t⁻¹)` as a topological `ℂ`-linear isomorphism
`ExpSchwartzPos I ≃L[ℂ] ExpSchwartzPos (-I)`. -/
def invSymmCLE (I : Set ℝ) : ExpSchwartzPos I ≃L[ℂ] ExpSchwartzPos (-I) :=
  (HarmonicAnalysis.SchwartzBruhat.expDecaySchwartzEquivExpSchwartzPos I).symm.trans
    ((HarmonicAnalysis.SchwartzBruhat.ExpDecaySchwartz.invSymmCLE I).trans
      (HarmonicAnalysis.SchwartzBruhat.expDecaySchwartzEquivExpSchwartzPos (-I)))

@[simp]
theorem invSymmCLE_apply (I : Set ℝ) (f : ExpSchwartzPos I) (t : ℝ≥0ˣ) :
    invSymmCLE I f t = f t⁻¹ := by
  change (HarmonicAnalysis.SchwartzBruhat.expDecaySchwartzEquivExpSchwartzPos (-I)
    (HarmonicAnalysis.SchwartzBruhat.ExpDecaySchwartz.invSymmCLE I
      ((HarmonicAnalysis.SchwartzBruhat.expDecaySchwartzEquivExpSchwartzPos I).symm f))) t =
    f t⁻¹
  simp

@[simp]
theorem invSymmCLE_symm_apply (I : Set ℝ) (g : ExpSchwartzPos (-I)) (t : ℝ≥0ˣ) :
    (invSymmCLE I).symm g t = g t⁻¹ := by
  change (HarmonicAnalysis.SchwartzBruhat.expDecaySchwartzEquivExpSchwartzPos I
    ((HarmonicAnalysis.SchwartzBruhat.ExpDecaySchwartz.invSymmCLE I).symm
      ((HarmonicAnalysis.SchwartzBruhat.expDecaySchwartzEquivExpSchwartzPos (-I)).symm g))) t =
    g t⁻¹
  simp

end SchwartzBruhat.ExpSchwartzPos
