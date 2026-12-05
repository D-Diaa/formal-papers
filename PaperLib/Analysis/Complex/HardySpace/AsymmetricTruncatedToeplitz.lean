/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HardySpace.HardyUnits
public import PaperLib.Analysis.Complex.HardySpace.TruncatedToeplitz

/-!
# Asymmetric Truncated Toeplitz Operators and Zero-Symbol Criteria

Develops bounded-symbol asymmetric truncated Toeplitz operators
$A_\varphi^{\gamma, \alpha} = P_{\mathcal{K}_\alpha} M_\varphi|_{\mathcal{K}_\gamma} :
\mathcal{K}_\gamma \to \mathcal{K}_\alpha$ between model spaces
$\mathcal{K}_\theta = (\mathrm{ran}(T_\theta))^\perp \subseteq H^2(\mathbb{T})$, their
algebraic and Hilbert-space adjoint properties, the Jurasik--{\L}anucha characterization of zero
asymmetric truncated Toeplitz operators $A_\varphi^{\gamma, \alpha} = 0 \iff
\varphi \in \overline{\gamma H^2} + \alpha H^2$ for nonconstant inner symbols, and Sarason's
zero-symbol criterion $A_\varphi^\gamma = 0 \iff \varphi \in \overline{\gamma H^2} + \gamma H^2$
for all inner symbols. All results are proved under standard Lean axioms.

## Main declarations

- `HardySpace.asymmetricTruncatedToeplitz`, `HardySpace.asymmetricTruncatedToeplitz_def`,
  `HardySpace.asymmetricTruncatedToeplitz_apply`,
  `HardySpace.coe_asymmetricTruncatedToeplitz_apply`,
  `HardySpace.inner_asymmetricTruncatedToeplitz_apply`,
  `HardySpace.adjoint_asymmetricTruncatedToeplitz`,
  `HardySpace.asymmetricTruncatedToeplitz_zero`, `HardySpace.asymmetricTruncatedToeplitz_add`,
  `HardySpace.asymmetricTruncatedToeplitz_neg`, `HardySpace.asymmetricTruncatedToeplitz_sub`,
  `HardySpace.asymmetricTruncatedToeplitz_smul`,
  `HardySpace.asymmetricTruncatedToeplitz_const`,
  `HardySpace.asymmetricTruncatedToeplitz_algebraMap`,
  `HardySpace.asymmetricTruncatedToeplitz_one`,
  `HardySpace.norm_asymmetricTruncatedToeplitz_le`,
  `HardySpace.asymmetricTruncatedToeplitz_self_eq`: bounded-symbol asymmetric truncated Toeplitz
  operators $A_\varphi^{\gamma, \alpha} : \mathcal{K}_\gamma \to \mathcal{K}_\alpha$ and their
  algebraic API.
- `HardySpace.asymmetricTruncatedToeplitz_eq_zero_of_mem`,
  `HardySpace.asymmetricTruncatedToeplitz_eq_zero_iff`,
  `HardySpace.truncatedToeplitz_eq_zero_iff`: Jurasik--{\L}anucha and Sarason zero-symbol
  characterizations $A_\varphi^{\gamma, \alpha} = 0 \iff
  \varphi \in \overline{\gamma H^2} + \alpha H^2$.
- `HardySpace.asymmetricTruncatedToeplitz_fourierLp_one_self_eq_zero`,
  `HardySpace.asymmetricTruncatedToeplitz_fourierLp_one_one_ne_zero`: concrete non-degenerate
  zero and nonzero witnesses on $\mathcal{K}_z$.

## References

- D. Sarason, *Algebraic properties of truncated Toeplitz operators*, Oper. Matrices 1 (2007),
  no. 4, 491--526.
- J. Jurasik and B. {\L}anucha, *Asymmetric truncated Toeplitz operators equal to the zero
  operator*, Ann. Univ. Mariae Curie-Sk{\l}odowska Sect. A 70 (2016), no. 2, 51--62.
- S. R. Garcia, J. Mashreghi, and W. T. Ross, *Introduction to Model Spaces and Their Operators*,
  Cambridge University Press (2016).

## Source notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set Submodule
open scoped ENNReal InnerProductSpace NNReal

namespace HardySpace

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)

private abbrev L2T := Lp ℂ 2 μT

private abbrev LinfT := Lp ℂ ∞ μT

/-! ### Private Lp, Fourier, and reproducing-kernel helpers -/

private lemma ae_hardyBasis_zero :
    ((TauCeti.hardyBasis 0 : L2T) : UnitAddCircle → ℂ) =ᵐ[μT] fun _ ↦ 1 := by
  have h0 : (TauCeti.hardyBasis 0 : L2T) = fourierLp (T := 1) 2 0 := by
    rw [TauCeti.coe_hardyBasis 0, Nat.cast_zero, ← coe_fourierBasis]
  filter_upwards [coeFn_fourierLp (T := 1) 2 0] with t ht
  rw [h0, ht, fourier_zero]

private lemma lpInftyToLpTwo_one :
    AddCircle.lpInftyToLpTwo (1 : LinfT) = (TauCeti.hardyBasis 0 : L2T) := by
  apply Lp.ext
  filter_upwards [AddCircle.coeFn_lpInftyToLpTwo 1,
    Lp.coeFn_one (E := ℂ) (μ := μT), ae_hardyBasis_zero] with t h1 ho h0
  rw [h1, ho, Pi.one_apply, h0]

private lemma lpInftyToLpTwo_algebraMap (c : ℂ) :
    AddCircle.lpInftyToLpTwo (algebraMap ℂ LinfT c) = c • (TauCeti.hardyBasis 0 : L2T) := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, lpInftyToLpTwo_one]

private lemma star_algebraMap_lp (c : ℂ) :
    star (algebraMap ℂ LinfT c) = algebraMap ℂ LinfT (starRingEnd ℂ c) := by
  apply AddCircle.lpInftyToLpTwo_injective
  rw [← star_lpInftyToLpTwo, lpInftyToLpTwo_algebraMap, lpInftyToLpTwo_algebraMap, star_smul,
    ← lpInftyToLpTwo_one, star_lpInftyToLpTwo, star_one, lpInftyToLpTwo_one]
  rfl

private lemma smul_smul_lp (a b : LinfT) (f : L2T) : a • (b • f) = (a * b) • f := by
  rw [← Lp.multiplicationOperator_apply, ← Lp.multiplicationOperator_apply,
    ← Lp.multiplicationOperator_apply, ← ContinuousLinearMap.comp_apply,
    Lp.multiplicationOperator_comp_multiplicationOperator]

private lemma one_smul_lp (f : L2T) : (1 : LinfT) • f = f := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (1 : LinfT) f,
    Lp.coeFn_one (E := ℂ) (μ := μT)] with t hmul h1
  rw [hmul, Pi.smul_apply', h1, Pi.one_apply, smul_eq_mul, one_mul]

private lemma star_smul_lp (a : LinfT) (f : L2T) : star (a • f) = star a • star f := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (a • f), Lp.coeFn_lpSMul (r := 2) a f,
    Lp.coeFn_lpSMul (r := 2) (star a) (star f), Lp.coeFn_star a, Lp.coeFn_star f] with
    t h1 h2 h3 h4 h5
  rw [h1, Pi.star_apply, h2, h3, Pi.smul_apply', Pi.smul_apply', h4, h5, Pi.star_apply,
    Pi.star_apply, smul_eq_mul, smul_eq_mul, star_mul']

private lemma inner_smul_lp_left (a : LinfT) (u v : L2T) :
    ⟪a • u, v⟫_ℂ = ⟪u, star a • v⟫_ℂ := by
  have h := ContinuousLinearMap.adjoint_inner_right (Lp.multiplicationOperator (E := ℂ) a) u v
  rw [Lp.adjoint_multiplicationOperator] at h
  simpa only [Lp.multiplicationOperator_apply] using h.symm

private lemma smul_mem_hardySubmodule {a : LinfT} (ha : a ∈ TauCeti.hardyMultiplierAlgebra)
    {f : L2T} (hf : f ∈ TauCeti.hardySubmodule) : a • f ∈ TauCeti.hardySubmodule := by
  rw [← Lp.multiplicationOperator_apply]
  exact (TauCeti.mapsTo_multiplicationOperator_hardySubmodule_iff a).mpr
    ((TauCeti.mem_hardyMultiplierAlgebra_iff a).mp ha) hf

private lemma fourierCoeff_sub_lp (a b : LinfT) (n : ℤ) :
    fourierCoeff ((a - b : LinfT) : UnitAddCircle → ℂ) n =
      fourierCoeff (a : UnitAddCircle → ℂ) n - fourierCoeff (b : UnitAddCircle → ℂ) n := by
  have ha_int : Integrable (a : UnitAddCircle → ℂ) μT := (Lp.memLp a).integrable le_top
  have hb_int : Integrable (((-1 : ℂ) • b : LinfT) : UnitAddCircle → ℂ) μT :=
    (Lp.memLp ((-1 : ℂ) • b)).integrable le_top
  have hadd : ((a - b : LinfT) : UnitAddCircle → ℂ) =ᵐ[μT]
      (a : UnitAddCircle → ℂ) + (((-1 : ℂ) • b : LinfT) : UnitAddCircle → ℂ) := by
    filter_upwards [Lp.coeFn_sub a b, Lp.coeFn_smul (-1 : ℂ) b] with t ht hs
    rw [ht, Pi.sub_apply, Pi.add_apply, hs, Pi.smul_apply, neg_one_smul, sub_eq_add_neg]
  rw [congrFun (fourierCoeff_congr_ae hadd) n,
    congrFun (fourierCoeff.add ha_int hb_int) n, Pi.add_apply,
    congrFun (fourierCoeff_congr_ae (Lp.coeFn_smul (-1 : ℂ) b)) n,
    fourierCoeff.const_smul, neg_one_smul, sub_eq_add_neg]

private lemma fourierCoeff_smul_lp (c : ℂ) (a : LinfT) (n : ℤ) :
    fourierCoeff ((c • a : LinfT) : UnitAddCircle → ℂ) n =
      c * fourierCoeff (a : UnitAddCircle → ℂ) n := by
  rw [congrFun (fourierCoeff_congr_ae (Lp.coeFn_smul c a)) n, fourierCoeff.const_smul, smul_eq_mul]

private lemma fourierCoeff_algebraMap_lp (c : ℂ) (n : ℤ) :
    fourierCoeff ((algebraMap ℂ LinfT c : LinfT) : UnitAddCircle → ℂ) n =
      if n = 0 then c else 0 := by
  rw [← AddCircle.fourierCoeff_lpInftyToLpTwo, lpInftyToLpTwo_algebraMap,
    congrFun (fourierCoeff_congr_ae (Lp.coeFn_smul c _)) n, fourierCoeff.const_smul,
    TauCeti.coe_hardyBasis 0, coe_fourierBasis, Nat.cast_zero,
    TauCeti.fourierCoeff_fourierLp 2 0 n]
  split_ifs <;> simp

/-! ### Asymmetric truncated Toeplitz operators and algebraic API -/

/-- The bounded-symbol asymmetric truncated Toeplitz operator
$A_\varphi^{\gamma, \alpha} = P_{\mathcal{K}_\alpha} T_\varphi|_{\mathcal{K}_\gamma} :
\mathcal{K}_\gamma \to \mathcal{K}_\alpha$. -/
def asymmetricTruncatedToeplitz
    (γ α φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    TauCeti.innerModelSpace γ →L[ℂ] TauCeti.innerModelSpace α :=
  (TauCeti.innerModelSpace α).orthogonalProjectionOnto ∘L
    TauCeti.toeplitz φ ∘L (TauCeti.innerModelSpace γ).subtypeL

/-- Definitional formula for `HardySpace.asymmetricTruncatedToeplitz`. -/
theorem asymmetricTruncatedToeplitz_def
    (γ α φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    asymmetricTruncatedToeplitz γ α φ =
      (TauCeti.innerModelSpace α).orthogonalProjectionOnto ∘L
        TauCeti.toeplitz φ ∘L (TauCeti.innerModelSpace γ).subtypeL := (rfl)

/-- Pointwise evaluation of `HardySpace.asymmetricTruncatedToeplitz`. -/
@[simp] theorem asymmetricTruncatedToeplitz_apply
    (γ α φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (f : TauCeti.innerModelSpace γ) :
    asymmetricTruncatedToeplitz γ α φ f =
      (TauCeti.innerModelSpace α).orthogonalProjectionOnto
        (TauCeti.toeplitz φ (f : TauCeti.HardySpace)) := (rfl)

/-- Coercion of `asymmetricTruncatedToeplitz γ α φ f` to `TauCeti.HardySpace` via
`starProjection`. -/
theorem coe_asymmetricTruncatedToeplitz_apply
    (γ α φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (f : TauCeti.innerModelSpace γ) :
    (asymmetricTruncatedToeplitz γ α φ f : TauCeti.HardySpace) =
      (TauCeti.innerModelSpace α).starProjection
        (TauCeti.toeplitz φ (f : TauCeti.HardySpace)) := by
  rw [asymmetricTruncatedToeplitz_apply, Submodule.starProjection_apply]

/-- Inner product formula for `HardySpace.asymmetricTruncatedToeplitz`. -/
theorem inner_asymmetricTruncatedToeplitz_apply
    (γ α φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (g : TauCeti.innerModelSpace α) (f : TauCeti.innerModelSpace γ) :
    ⟪g, asymmetricTruncatedToeplitz γ α φ f⟫_ℂ =
      ⟪((g : TauCeti.HardySpace) : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))),
        φ • ((f : TauCeti.HardySpace) : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))⟫_ℂ := by
  rw [asymmetricTruncatedToeplitz_apply, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    TauCeti.inner_toeplitz_apply]

/-- Hilbert-space adjoint of an asymmetric truncated Toeplitz operator:
$(A_\varphi^{\gamma, \alpha})^* = A_{\overline{\varphi}}^{\alpha, \gamma}$. -/
@[simp] theorem adjoint_asymmetricTruncatedToeplitz
    (γ α φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    ContinuousLinearMap.adjoint (asymmetricTruncatedToeplitz γ α φ) =
      asymmetricTruncatedToeplitz α γ (star φ) := by
  ext f : 1
  apply ext_inner_left ℂ
  intro g
  calc ⟪g, ContinuousLinearMap.adjoint (asymmetricTruncatedToeplitz γ α φ) f⟫_ℂ
      = ⟪asymmetricTruncatedToeplitz γ α φ g, f⟫_ℂ :=
          ContinuousLinearMap.adjoint_inner_right _ _ _
    _ = starRingEnd ℂ ⟪f, asymmetricTruncatedToeplitz γ α φ g⟫_ℂ :=
          (inner_conj_symm _ _).symm
    _ = starRingEnd ℂ ⟪((f : TauCeti.HardySpace) : L2T),
          φ • ((g : TauCeti.HardySpace) : L2T)⟫_ℂ := by
          rw [inner_asymmetricTruncatedToeplitz_apply]
    _ = ⟪φ • ((g : TauCeti.HardySpace) : L2T), ((f : TauCeti.HardySpace) : L2T)⟫_ℂ :=
          inner_conj_symm _ _
    _ = ⟪((g : TauCeti.HardySpace) : L2T),
          star φ • ((f : TauCeti.HardySpace) : L2T)⟫_ℂ :=
          inner_smul_lp_left _ _ _
    _ = ⟪g, asymmetricTruncatedToeplitz α γ (star φ) f⟫_ℂ :=
          (inner_asymmetricTruncatedToeplitz_apply _ _ _ _ _).symm

/-- The asymmetric truncated Toeplitz operator with zero symbol vanishes. -/
@[simp] theorem asymmetricTruncatedToeplitz_zero
    (γ α : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    asymmetricTruncatedToeplitz γ α 0 = 0 :=
  ContinuousLinearMap.ext fun f ↦ by simp

/-- Additivity of `HardySpace.asymmetricTruncatedToeplitz` in the symbol. -/
@[simp] theorem asymmetricTruncatedToeplitz_add
    (γ α φ ψ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    asymmetricTruncatedToeplitz γ α (φ + ψ) =
      asymmetricTruncatedToeplitz γ α φ + asymmetricTruncatedToeplitz γ α ψ :=
  ContinuousLinearMap.ext fun f ↦ by simp [map_add]

/-- Negation of the symbol in `HardySpace.asymmetricTruncatedToeplitz`. -/
@[simp] theorem asymmetricTruncatedToeplitz_neg
    (γ α φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    asymmetricTruncatedToeplitz γ α (-φ) = -asymmetricTruncatedToeplitz γ α φ :=
  ContinuousLinearMap.ext fun f ↦ by simp

/-- Subtractivity of `HardySpace.asymmetricTruncatedToeplitz` in the symbol. -/
@[simp] theorem asymmetricTruncatedToeplitz_sub
    (γ α φ ψ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    asymmetricTruncatedToeplitz γ α (φ - ψ) =
      asymmetricTruncatedToeplitz γ α φ - asymmetricTruncatedToeplitz γ α ψ :=
  ContinuousLinearMap.ext fun f ↦ by simp [map_sub]

/-- Scalar homogeneity of `HardySpace.asymmetricTruncatedToeplitz` in the symbol. -/
@[simp] theorem asymmetricTruncatedToeplitz_smul
    (γ α : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (c : ℂ) (φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    asymmetricTruncatedToeplitz γ α (c • φ) = c • asymmetricTruncatedToeplitz γ α φ :=
  ContinuousLinearMap.ext fun f ↦ by simp [map_smul]

/-- A constant symbol acts on a symmetric model space by scalar multiplication. -/
@[simp] theorem asymmetricTruncatedToeplitz_const
    (γ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (c : ℂ) :
    asymmetricTruncatedToeplitz γ γ (Lp.const ∞ (AddCircle.haarAddCircle (T := 1)) c) =
      c • ContinuousLinearMap.id ℂ (TauCeti.innerModelSpace γ) := by
  refine ContinuousLinearMap.ext fun f ↦ Subtype.ext ?_
  rw [coe_asymmetricTruncatedToeplitz_apply, TauCeti.toeplitz_const, smul_apply,
    ContinuousLinearMap.id_apply, ← Submodule.coe_smul c f,
    Submodule.starProjection_eq_self_iff.mpr (c • f).property,
    smul_apply, ContinuousLinearMap.id_apply]

/-- An `algebraMap` scalar symbol acts on a symmetric model space by scalar multiplication. -/
@[simp] theorem asymmetricTruncatedToeplitz_algebraMap
    (γ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (c : ℂ) :
    asymmetricTruncatedToeplitz γ γ
        (algebraMap ℂ (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) c) =
      c • ContinuousLinearMap.id ℂ (TauCeti.innerModelSpace γ) := by
  rw [Lp.algebraMap_eq_const, Algebra.algebraMap_self_apply, asymmetricTruncatedToeplitz_const]

/-- The symbol `1` gives the identity operator on `TauCeti.innerModelSpace γ`. -/
@[simp] theorem asymmetricTruncatedToeplitz_one
    (γ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    asymmetricTruncatedToeplitz γ γ 1 =
      ContinuousLinearMap.id ℂ (TauCeti.innerModelSpace γ) := by
  simpa only [map_one, one_smul] using asymmetricTruncatedToeplitz_algebraMap γ 1

/-- Operator-norm bound $\|A_\varphi^{\gamma, \alpha}\| \le \|\varphi\|_\infty$. -/
theorem norm_asymmetricTruncatedToeplitz_le
    (γ α φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    ‖asymmetricTruncatedToeplitz γ α φ‖ ≤ ‖φ‖ := by
  rw [asymmetricTruncatedToeplitz_def]
  calc ‖(TauCeti.innerModelSpace α).orthogonalProjectionOnto ∘L
        TauCeti.toeplitz φ ∘L (TauCeti.innerModelSpace γ).subtypeL‖
      ≤ ‖(TauCeti.innerModelSpace α).orthogonalProjectionOnto‖ *
          (‖TauCeti.toeplitz φ‖ * ‖(TauCeti.innerModelSpace γ).subtypeL‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ 1 * (‖φ‖ * 1) := by
        gcongr
        · exact (TauCeti.innerModelSpace α).orthogonalProjectionOnto_norm_le
        · exact TauCeti.norm_toeplitz_le φ
        · exact Submodule.norm_subtypeL_le _
    _ = ‖φ‖ := by ring

/-- When $\gamma = \alpha$, `HardySpace.asymmetricTruncatedToeplitz` coincides with the canonical
symmetric operator `ModelSpace.truncatedToeplitz`. -/
theorem asymmetricTruncatedToeplitz_self_eq
    (γ φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    asymmetricTruncatedToeplitz γ γ φ = ModelSpace.truncatedToeplitz γ φ := by
  rw [asymmetricTruncatedToeplitz_def, ModelSpace.truncatedToeplitz_def]

/-! ### Bounded reproducing kernels and zero-symbol criteria -/

private def szegoKernelInfty (w : Metric.ball (0 : ℂ) 1) : LinfT :=
  ∑' n : ℕ, (starRingEnd ℂ (w : ℂ)) ^ n • fourierLp (T := 1) ∞ (n : ℤ)

private lemma summable_szegoKernelInfty (w : Metric.ball (0 : ℂ) 1) :
    Summable fun n : ℕ ↦ (starRingEnd ℂ (w : ℂ)) ^ n • fourierLp (T := 1) ∞ (n : ℤ) := by
  refine Summable.of_norm_bounded (g := fun n : ℕ ↦ ‖(w : ℂ)‖ ^ n)
    (summable_geometric_of_lt_one (norm_nonneg _) (mem_ball_zero_iff.mp w.2)) fun n ↦ ?_
  have hfn : ‖fourierLp (T := 1) ∞ (n : ℤ)‖ ≤ 1 := by simp
  calc ‖(starRingEnd ℂ (w : ℂ)) ^ n • fourierLp (T := 1) ∞ (n : ℤ)‖
        = ‖(w : ℂ)‖ ^ n * ‖fourierLp (T := 1) ∞ (n : ℤ)‖ := by
            rw [norm_smul, norm_pow, Complex.norm_conj]
    _ ≤ ‖(w : ℂ)‖ ^ n * 1 := by gcongr
    _ = ‖(w : ℂ)‖ ^ n := mul_one _

private lemma szegoKernelInfty_mem_hardyMultiplierAlgebra (w : Metric.ball (0 : ℂ) 1) :
    szegoKernelInfty w ∈ TauCeti.hardyMultiplierAlgebra :=
  TauCeti.isClosed_hardyMultiplierAlgebra.mem_of_tendsto
    (summable_szegoKernelInfty w).hasSum.tendsto_sum_nat
    (Eventually.of_forall fun _ ↦ Subalgebra.sum_mem _ fun n _ ↦
      TauCeti.hardyMultiplierAlgebra.smul_mem
        ((TauCeti.fourierLp_mem_hardyMultiplierAlgebra_iff (n : ℤ)).mpr (Nat.cast_nonneg n)) _)

private lemma lpInftyToLpTwo_szegoKernelInfty (w : Metric.ball (0 : ℂ) 1) :
    AddCircle.lpInftyToLpTwo (szegoKernelInfty w) =
      (TauCeti.HardySpace.reproducingKernel w : L2T) := by
  have hmem :=
    (AddCircle.mem_hardyMultiplierAlgebra_iff_mem_hardySubmodule _).mp
      (szegoKernelInfty_mem_hardyMultiplierAlgebra w)
  suffices h : (⟨AddCircle.lpInftyToLpTwo (szegoKernelInfty w), hmem⟩ : TauCeti.HardySpace) =
      TauCeti.HardySpace.reproducingKernel w from congrArg Subtype.val h
  apply TauCeti.hardyBasis.repr.injective
  ext k
  rw [TauCeti.HardySpace.hardyBasis_repr_reproducingKernel, HilbertBasis.repr_apply_apply]
  have hterm : ∀ n : ℕ,
      AddCircle.lpInftyToLpTwo ((starRingEnd ℂ (w : ℂ)) ^ n • fourierLp (T := 1) ∞ (n : ℤ)) =
        (starRingEnd ℂ (w : ℂ)) ^ n • (TauCeti.hardyBasis n : L2T) := fun n ↦ by
    rw [map_smul]
    congr 1
    apply Lp.ext
    filter_upwards [AddCircle.coeFn_lpInftyToLpTwo (fourierLp (T := 1) ∞ (n : ℤ)),
      coeFn_fourierLp (T := 1) ∞ (n : ℤ), coeFn_fourierLp (T := 1) 2 (n : ℤ)] with t h1 h2 h3
    rw [h1, h2, TauCeti.coe_hardyBasis n, coe_fourierBasis, h3]
  have hsum2 : Summable fun n : ℕ ↦ (starRingEnd ℂ (w : ℂ)) ^ n • (TauCeti.hardyBasis n : L2T) := by
    have := ((summable_szegoKernelInfty w).hasSum.map
      AddCircle.lpInftyToLpTwo AddCircle.lpInftyToLpTwo.continuous).summable
    simpa only [Function.comp_def, hterm] using this
  have hmap : AddCircle.lpInftyToLpTwo (szegoKernelInfty w) =
      ∑' n : ℕ, (starRingEnd ℂ (w : ℂ)) ^ n • (TauCeti.hardyBasis n : L2T) := by
    rw [szegoKernelInfty, AddCircle.lpInftyToLpTwo.map_tsum (summable_szegoKernelInfty w)]
    simp_rw [hterm]
  change (innerSL ℂ (TauCeti.hardyBasis k : L2T))
      (AddCircle.lpInftyToLpTwo (szegoKernelInfty w)) =
    (starRingEnd ℂ (w : ℂ)) ^ k
  rw [hmap, (innerSL ℂ (TauCeti.hardyBasis k : L2T)).map_tsum hsum2, tsum_eq_single k]
  · simp only [innerSL_apply_apply, inner_smul_right]
    have horth : ⟪(TauCeti.hardyBasis k : L2T), (TauCeti.hardyBasis k : L2T)⟫_ℂ = 1 := by
      simpa only [Submodule.coe_inner, ↓reduceIte] using
        orthonormal_iff_ite.mp TauCeti.hardyBasis.orthonormal k k
    rw [horth, mul_one]
  · intro n hnk
    simp only [innerSL_apply_apply, inner_smul_right]
    have horth : ⟪(TauCeti.hardyBasis k : L2T), (TauCeti.hardyBasis n : L2T)⟫_ℂ = 0 := by
      simpa only [Submodule.coe_inner] using TauCeti.hardyBasis.orthonormal.2 (Ne.symm hnk)
    rw [horth, mul_zero]

private def modelKernelInfty (θ : LinfT) (w : Metric.ball (0 : ℂ) 1) : LinfT :=
  (1 - (starRingEnd ℂ ((TauCeti.toeplitz θ (TauCeti.hardyBasis 0)).diskFunction w)) • θ) *
    szegoKernelInfty w

private lemma modelKernelInfty_mem_hardyMultiplierAlgebra {θ : LinfT}
    (hθ : θ ∈ TauCeti.hardyMultiplierAlgebra) (w : Metric.ball (0 : ℂ) 1) :
    modelKernelInfty θ w ∈ TauCeti.hardyMultiplierAlgebra :=
  TauCeti.hardyMultiplierAlgebra.mul_mem
    (TauCeti.hardyMultiplierAlgebra.sub_mem TauCeti.hardyMultiplierAlgebra.one_mem
      (TauCeti.hardyMultiplierAlgebra.smul_mem hθ _))
    (szegoKernelInfty_mem_hardyMultiplierAlgebra w)

private lemma toeplitz_star_toeplitz_self {θ : LinfT} (hθ : TauCeti.IsInnerMultiplier θ)
    (f : TauCeti.HardySpace) :
    TauCeti.toeplitz (star θ) (TauCeti.toeplitz θ f) = f := by
  apply Subtype.ext
  rw [TauCeti.coe_toeplitz_apply,
    TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hθ.mem_hardyMultiplierAlgebra f,
    Lp.multiplicationOperator_apply, smul_smul_lp, star_mul_inner_eq_one hθ, one_smul_lp,
    Submodule.starProjection_eq_self_iff.mpr f.property]

private lemma lpInftyToLpTwo_modelKernelInfty_eq_starProjection {θ : LinfT}
    (hθ : TauCeti.IsInnerMultiplier θ) (w : Metric.ball (0 : ℂ) 1) :
    AddCircle.lpInftyToLpTwo (modelKernelInfty θ w) =
      (((TauCeti.innerModelSpace θ).starProjection (TauCeti.HardySpace.reproducingKernel w) :
        TauCeti.HardySpace) : L2T) := by
  set c := starRingEnd ℂ ((TauCeti.toeplitz θ (TauCeti.hardyBasis 0)).diskFunction w)
  let kw := TauCeti.HardySpace.reproducingKernel w
  let v : TauCeti.HardySpace := kw - c • TauCeti.toeplitz θ kw
  have hv_coe : (v : L2T) = AddCircle.lpInftyToLpTwo (modelKernelInfty θ w) := by
    rw [modelKernelInfty, sub_mul, one_mul, smul_mul_assoc, map_sub, map_smul,
      ← smul_lpInftyToLpTwo, lpInftyToLpTwo_szegoKernelInfty]
    change (kw : L2T) - c • (TauCeti.toeplitz θ kw : L2T) = _
    rw [TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hθ.mem_hardyMultiplierAlgebra kw,
      Lp.multiplicationOperator_apply]
  have hv_mem : v ∈ TauCeti.innerModelSpace θ := by
    rw [innerModelSpace_eq_ker_toeplitz_star hθ, LinearMap.mem_ker]
    change TauCeti.toeplitz (star θ) (kw - c • TauCeti.toeplitz θ kw) = 0
    rw [map_sub, map_smul, toeplitz_star_toeplitz_self hθ kw, ← TauCeti.adjoint_toeplitz θ,
      TauCeti.adjoint_toeplitz_reproducingKernel hθ.mem_hardyMultiplierAlgebra w, sub_self]
  have hperp : c • TauCeti.toeplitz θ kw ∈ (TauCeti.innerModelSpace θ)ᗮ := by
    rw [TauCeti.innerModelSpace_def]
    exact Submodule.le_orthogonal_orthogonal _ ⟨c • kw, by simp [map_smul]⟩
  have hsplit : (TauCeti.innerModelSpace θ).starProjection kw = v := by
    have hkw : kw = v + c • TauCeti.toeplitz θ kw := (sub_add_cancel kw _).symm
    rw [hkw, map_add, Submodule.starProjection_eq_self_iff.mpr hv_mem,
      Submodule.starProjection_apply,
      Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal hperp,
      Submodule.coe_zero, add_zero]
  rw [hsplit, hv_coe]

private lemma diskFunction_coe_innerModelSpace {θ : LinfT} (hθ : TauCeti.IsInnerMultiplier θ)
    (y : TauCeti.innerModelSpace θ) (w : Metric.ball (0 : ℂ) 1) :
    (y : TauCeti.HardySpace).diskFunction w =
      ⟪AddCircle.lpInftyToLpTwo (modelKernelInfty θ w),
        ((y : TauCeti.HardySpace) : L2T)⟫_ℂ := by
  rw [← TauCeti.HardySpace.inner_reproducingKernel,
    ← Submodule.starProjection_eq_self_iff.mpr y.property,
    ← Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr y.property,
    Submodule.coe_inner,
    ← lpInftyToLpTwo_modelKernelInfty_eq_starProjection hθ w]

private lemma inner_star_right (u v : L2T) : ⟪u, star v⟫_ℂ = ⟪v, star u⟫_ℂ := by
  simp only [L2.inner_def, RCLike.inner_apply]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_star v, Lp.coeFn_star u] with t hsv hsu
  rw [hsv, hsu, Pi.star_apply, Pi.star_apply, RCLike.star_def]
  ring

private lemma inner_lpInftyToLpTwo_mul_star_eq (h_inf g_inf φ : LinfT) :
    ⟪AddCircle.lpInftyToLpTwo h_inf, φ • AddCircle.lpInftyToLpTwo g_inf⟫_ℂ =
      ⟪AddCircle.lpInftyToLpTwo (h_inf * star g_inf), AddCircle.lpInftyToLpTwo φ⟫_ℂ := by
  rw [smul_lpInftyToLpTwo, mul_comm φ g_inf, ← smul_lpInftyToLpTwo, ← star_star g_inf,
    ← inner_smul_lp_left, star_star, smul_lpInftyToLpTwo, mul_comm (star g_inf) h_inf]

private lemma inner_bounded_pair_eq_zero_of_decomp {γ α φ : LinfT} {g h : L2T}
    (hg : g ∈ TauCeti.hardySubmodule) (hh : h ∈ TauCeti.hardySubmodule)
    (hφ : AddCircle.lpInftyToLpTwo φ = star (γ • g) + α • h) {g_inf h_inf : LinfT}
    (hg_H : g_inf ∈ TauCeti.hardyMultiplierAlgebra) (hh_H : h_inf ∈ TauCeti.hardyMultiplierAlgebra)
    (hg_K : AddCircle.lpInftyToLpTwo g_inf ∈ modelSubmodule γ)
    (hh_K : AddCircle.lpInftyToLpTwo h_inf ∈ modelSubmodule α) :
    ⟪AddCircle.lpInftyToLpTwo h_inf, φ • AddCircle.lpInftyToLpTwo g_inf⟫_ℂ = 0 := by
  rw [inner_lpInftyToLpTwo_mul_star_eq, hφ, inner_add_right]
  have h1 : ⟪AddCircle.lpInftyToLpTwo (h_inf * star g_inf), star (γ • g)⟫_ℂ = 0 := by
    rw [inner_star_right, star_lpInftyToLpTwo, star_mul', star_star,
      ← smul_lpInftyToLpTwo, ← inner_smul_lp_left, smul_smul_lp, mul_comm h_inf γ, ← smul_smul_lp]
    have hhg := smul_mem_hardySubmodule hh_H hg
    obtain ⟨hg_sub, hg_mod⟩ := (mem_modelSubmodule_iff γ _).mp hg_K
    have hperp : ⟪TauCeti.toeplitz γ ⟨h_inf • g, hhg⟩,
        ⟨AddCircle.lpInftyToLpTwo g_inf, hg_sub⟩⟫_ℂ = 0 := by
      rw [TauCeti.innerModelSpace_def] at hg_mod
      exact (Submodule.mem_orthogonal _ _).mp hg_mod _ ⟨_, rfl⟩
    rw [← inner_conj_symm,
      ← TauCeti.inner_toeplitz_apply γ ⟨AddCircle.lpInftyToLpTwo g_inf, hg_sub⟩
        ⟨h_inf • g, hhg⟩, inner_conj_symm, hperp]
  have h2 : ⟪AddCircle.lpInftyToLpTwo (h_inf * star g_inf), α • h⟫_ℂ = 0 := by
    rw [mul_comm h_inf (star g_inf), ← smul_lpInftyToLpTwo, inner_smul_lp_left, star_star,
      smul_smul_lp, mul_comm g_inf α, ← smul_smul_lp]
    have hgh := smul_mem_hardySubmodule hg_H hh
    obtain ⟨hh_sub, hh_mod⟩ := (mem_modelSubmodule_iff α _).mp hh_K
    have hperp : ⟪TauCeti.toeplitz α ⟨g_inf • h, hgh⟩,
        ⟨AddCircle.lpInftyToLpTwo h_inf, hh_sub⟩⟫_ℂ = 0 := by
      rw [TauCeti.innerModelSpace_def] at hh_mod
      exact (Submodule.mem_orthogonal _ _).mp hh_mod _ ⟨_, rfl⟩
    change ⟪((⟨AddCircle.lpInftyToLpTwo h_inf, hh_sub⟩ : TauCeti.HardySpace) : L2T),
      α • ((⟨g_inf • h, hgh⟩ : TauCeti.HardySpace) : L2T)⟫_ℂ = 0
    rw [← TauCeti.inner_toeplitz_apply, inner_eq_zero_symm]
    exact hperp
  rw [h1, h2, add_zero]

private lemma asymmetricTruncatedToeplitz_reproducingKernel_eq_zero
    {γ α φ : LinfT} (hγ : TauCeti.IsInnerMultiplier γ) (hα : TauCeti.IsInnerMultiplier α)
    {g h : L2T} (hg : g ∈ TauCeti.hardySubmodule) (hh : h ∈ TauCeti.hardySubmodule)
    (hφ : AddCircle.lpInftyToLpTwo φ = star (γ • g) + α • h)
    (w : Metric.ball (0 : ℂ) 1) :
    asymmetricTruncatedToeplitz γ α φ
      ((TauCeti.innerModelSpace γ).orthogonalProjectionOnto
        (TauCeti.HardySpace.reproducingKernel w)) = 0 := by
  set y := asymmetricTruncatedToeplitz γ α φ
    ((TauCeti.innerModelSpace γ).orthogonalProjectionOnto
      (TauCeti.HardySpace.reproducingKernel w))
  apply Subtype.ext
  rw [Submodule.coe_zero, ← TauCeti.HardySpace.eqOn_diskFunction_zero_iff]
  intro u hu
  rw [Pi.zero_apply]
  let ub : Metric.ball (0 : ℂ) 1 := ⟨u, hu⟩
  rw [diskFunction_coe_innerModelSpace hα y ub]
  have hku : AddCircle.lpInftyToLpTwo (modelKernelInfty α ub) =
      (((TauCeti.innerModelSpace α).orthogonalProjectionOnto
        (TauCeti.HardySpace.reproducingKernel ub) : TauCeti.HardySpace) : L2T) := by
    rw [lpInftyToLpTwo_modelKernelInfty_eq_starProjection hα ub, Submodule.starProjection_apply]
  have hkw : (((TauCeti.innerModelSpace γ).orthogonalProjectionOnto
      (TauCeti.HardySpace.reproducingKernel w) : TauCeti.HardySpace) : L2T) =
      AddCircle.lpInftyToLpTwo (modelKernelInfty γ w) := by
    rw [lpInftyToLpTwo_modelKernelInfty_eq_starProjection hγ w, Submodule.starProjection_apply]
  have hmem_γ : AddCircle.lpInftyToLpTwo (modelKernelInfty γ w) ∈ modelSubmodule γ := by
    rw [← hkw]
    exact (mem_modelSubmodule_iff γ _).mpr ⟨_, ((TauCeti.innerModelSpace γ).orthogonalProjectionOnto
      (TauCeti.HardySpace.reproducingKernel w)).property⟩
  have hmem_α : AddCircle.lpInftyToLpTwo (modelKernelInfty α ub) ∈ modelSubmodule α := by
    rw [hku]
    exact (mem_modelSubmodule_iff α _).mpr ⟨_, ((TauCeti.innerModelSpace α).orthogonalProjectionOnto
      (TauCeti.HardySpace.reproducingKernel ub)).property⟩
  rw [hku, ← Submodule.coe_inner, ← Submodule.coe_inner,
    inner_asymmetricTruncatedToeplitz_apply, hkw, ← hku]
  exact inner_bounded_pair_eq_zero_of_decomp hg hh hφ
    (modelKernelInfty_mem_hardyMultiplierAlgebra hγ.mem_hardyMultiplierAlgebra w)
    (modelKernelInfty_mem_hardyMultiplierAlgebra hα.mem_hardyMultiplierAlgebra ub)
    hmem_γ hmem_α

/-- Sufficient condition for a bounded-symbol asymmetric truncated Toeplitz operator to vanish:
if $\varphi \in \overline{\gamma H^2} + \alpha H^2$, then $A_\varphi^{\gamma, \alpha} = 0$. -/
theorem asymmetricTruncatedToeplitz_eq_zero_of_mem
    {γ α φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hγ : TauCeti.IsInnerMultiplier γ) (hα : TauCeti.IsInnerMultiplier α)
    {g h : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))}
    (hg : g ∈ TauCeti.hardySubmodule) (hh : h ∈ TauCeti.hardySubmodule)
    (hφ : AddCircle.lpInftyToLpTwo φ = star (γ • g) + α • h) :
    asymmetricTruncatedToeplitz γ α φ = 0 := by
  have hadj : ContinuousLinearMap.adjoint (asymmetricTruncatedToeplitz γ α φ) = 0 := by
    refine ContinuousLinearMap.ext fun g' ↦ Subtype.ext ?_
    set z : TauCeti.innerModelSpace γ :=
      ContinuousLinearMap.adjoint (asymmetricTruncatedToeplitz γ α φ) g'
    rw [zero_apply, Submodule.coe_zero, ← TauCeti.HardySpace.eqOn_diskFunction_zero_iff]
    intro w hw
    rw [Pi.zero_apply]
    let wb : Metric.ball (0 : ℂ) 1 := ⟨w, hw⟩
    rw [diskFunction_coe_innerModelSpace hγ z wb,
      lpInftyToLpTwo_modelKernelInfty_eq_starProjection hγ wb, Submodule.starProjection_apply,
      ← Submodule.coe_inner, ← Submodule.coe_inner, ContinuousLinearMap.adjoint_inner_right,
      asymmetricTruncatedToeplitz_reproducingKernel_eq_zero hγ hα hg hh hφ wb, inner_zero_left]
  rw [← ContinuousLinearMap.adjoint_adjoint (asymmetricTruncatedToeplitz γ α φ), hadj, map_zero]

private lemma star_mem_hardySubmodule_of_mem_orthogonal {v : L2T}
    (hv : v ∈ TauCeti.hardySubmoduleᗮ) : star v ∈ TauCeti.hardySubmodule := by
  rw [TauCeti.mem_hardySubmodule_iff]
  rw [TauCeti.mem_hardySubmodule_orthogonal_iff] at hv
  intro n hn
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -n)
  rw [Lp.fourierCoeff_star, hk, hv k, star_zero]

private lemma star_fourierLp_one_smul_mem_hardySubmodule_of_mem_orthogonal {v : L2T}
    (hv : v ∈ TauCeti.hardySubmoduleᗮ) :
    star (fourierLp (T := 1) ∞ 1 • v) ∈ TauCeti.hardySubmodule := by
  rw [TauCeti.mem_hardySubmodule_iff]
  rw [TauCeti.mem_hardySubmodule_orthogonal_iff] at hv
  intro n hn
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -n - 1)
  rw [Lp.fourierCoeff_star, TauCeti.fourierCoeff_fourierLp_smul, hk, hv k, star_zero]

private lemma exists_decomp_of_asymmetricTruncatedToeplitz_apply_eq_zero {γ α φ : LinfT}
    (hα : TauCeti.IsInnerMultiplier α) {g : TauCeti.innerModelSpace γ}
    (hg : asymmetricTruncatedToeplitz γ α φ g = 0) :
    ∃ (v : L2T) (u : TauCeti.HardySpace),
      v ∈ TauCeti.hardySubmoduleᗮ ∧ φ • ((g : TauCeti.HardySpace) : L2T) = v + α • (u : L2T) := by
  set x : L2T := φ • ((g : TauCeti.HardySpace) : L2T)
  have hsplit := TauCeti.hardySubmodule.starProjection_add_starProjection_orthogonal x
  have hproj : TauCeti.toeplitz φ (g : TauCeti.HardySpace) ∈ (TauCeti.innerModelSpace α)ᗮ := by
    rw [asymmetricTruncatedToeplitz_apply, Submodule.orthogonalProjectionOnto_eq_zero_iff] at hg
    exact hg
  have hrange : TauCeti.toeplitz φ (g : TauCeti.HardySpace) ∈
      LinearMap.range (TauCeti.toeplitz α).toLinearMap := by
    have : CompleteSpace (LinearMap.range (TauCeti.toeplitz α).toLinearMap) :=
      (TauCeti.isClosed_range_toeplitz_of_isInnerMultiplier hα).completeSpace_coe
    rw [TauCeti.innerModelSpace_def, Submodule.orthogonal_orthogonal] at hproj
    exact hproj
  obtain ⟨u, hu⟩ := hrange
  refine ⟨TauCeti.hardySubmoduleᗮ.starProjection x, u,
    TauCeti.hardySubmoduleᗮ.starProjection_apply_mem x, ?_⟩
  have htoe : TauCeti.hardySubmodule.starProjection x = α • (u : L2T) := by
    rw [← TauCeti.coe_toeplitz_apply φ (g : TauCeti.HardySpace),
      show TauCeti.toeplitz φ (g : TauCeti.HardySpace) = TauCeti.toeplitz α u from hu.symm,
      TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hα.mem_hardyMultiplierAlgebra u,
      Lp.multiplicationOperator_apply]
  rw [← htoe, add_comm]
  exact hsplit.symm

private lemma fourierLp_neg_one_mul_sub_mem_modelSubmodule {γ : LinfT}
    (hγ : TauCeti.IsInnerMultiplier γ) :
    let c := fourierCoeff (γ : UnitAddCircle → ℂ) 0
    let w := fourierLp (T := 1) ∞ (-1) * (γ - algebraMap ℂ LinfT c)
    w ∈ TauCeti.hardyMultiplierAlgebra ∧ AddCircle.lpInftyToLpTwo w ∈ modelSubmodule γ := by
  intro c w
  have hw_H : w ∈ TauCeti.hardyMultiplierAlgebra := by
    rw [TauCeti.mem_hardyMultiplierAlgebra_iff]
    intro n hn
    change fourierCoeff (fourierLp (T := 1) ∞ (-1) • (γ - algebraMap ℂ LinfT c)) n = 0
    rw [TauCeti.fourierCoeff_fourierLp_smul, sub_neg_eq_add, fourierCoeff_sub_lp,
      fourierCoeff_algebraMap_lp]
    by_cases h0 : n + 1 = 0
    · have hne : n = -1 := by omega
      subst hne; simp [c]
    · rw [ite_eq_right (fun h ↦ absurd h h0), sub_zero]
      exact (TauCeti.mem_hardyMultiplierAlgebra_iff γ).mp hγ.mem_hardyMultiplierAlgebra
        (n + 1) (by omega)
  refine ⟨hw_H, (mem_modelSubmodule_iff γ _).mpr
    ⟨(AddCircle.mem_hardyMultiplierAlgebra_iff_mem_hardySubmodule _).mp hw_H, ?_⟩⟩
  rw [innerModelSpace_eq_ker_toeplitz_star hγ, LinearMap.mem_ker]
  change TauCeti.toeplitz (star γ) ⟨AddCircle.lpInftyToLpTwo w, _⟩ = 0
  rw [TauCeti.toeplitz_apply_eq_zero_iff, TauCeti.mem_hardySubmodule_orthogonal_iff]
  intro n
  have hprod : star γ • AddCircle.lpInftyToLpTwo w =
      AddCircle.lpInftyToLpTwo (fourierLp (T := 1) ∞ (-1) * (1 - c • star γ)) := by
    rw [smul_lpInftyToLpTwo]; congr 1
    calc star γ * (fourierLp (T := 1) ∞ (-1) * (γ - algebraMap ℂ LinfT c))
          = fourierLp (T := 1) ∞ (-1) * (star γ * γ - star γ * algebraMap ℂ LinfT c) := by ring
      _ = fourierLp (T := 1) ∞ (-1) * (1 - c • star γ) := by
            rw [star_mul_inner_eq_one hγ, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
  change fourierCoeff (star γ • AddCircle.lpInftyToLpTwo w) (n : ℤ) = 0
  rw [hprod, AddCircle.fourierCoeff_lpInftyToLpTwo, ← smul_eq_mul,
    TauCeti.fourierCoeff_fourierLp_smul, sub_neg_eq_add, fourierCoeff_sub_lp,
    fourierCoeff_smul_lp, Lp.fourierCoeff_star]
  have h1fc : fourierCoeff ((1 : LinfT) : UnitAddCircle → ℂ) ((n : ℤ) + 1) = 0 := by
    rw [← AddCircle.fourierCoeff_lpInftyToLpTwo, lpInftyToLpTwo_one, TauCeti.coe_hardyBasis 0,
      Nat.cast_zero, coe_fourierBasis, TauCeti.fourierCoeff_fourierLp 2 0 ((n : ℤ) + 1),
      ite_eq_right (fun h ↦ by omega)]
  rw [h1fc,
    (TauCeti.mem_hardyMultiplierAlgebra_iff γ).mp hγ.mem_hardyMultiplierAlgebra (-((n : ℤ) + 1))
      (by omega), star_zero, mul_zero, sub_zero]

/-- **Jurasik--{\L}anucha zero-symbol criterion**: for nonconstant inner multipliers $\gamma$ and
$\alpha$ ($\mathcal{K}_\gamma \neq \bot$, $\mathcal{K}_\alpha \neq \bot$),
$A_\varphi^{\gamma, \alpha} = 0$ if and only if
$\varphi \in \overline{\gamma H^2} + \alpha H^2$. -/
theorem asymmetricTruncatedToeplitz_eq_zero_iff
    {γ α φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hγ : TauCeti.IsInnerMultiplier γ) (hα : TauCeti.IsInnerMultiplier α)
    (hγ_ne : TauCeti.innerModelSpace γ ≠ ⊥) (hα_ne : TauCeti.innerModelSpace α ≠ ⊥) :
    asymmetricTruncatedToeplitz γ α φ = 0 ↔
      ∃ g ∈ TauCeti.hardySubmodule, ∃ h ∈ TauCeti.hardySubmodule,
        AddCircle.lpInftyToLpTwo φ = star (γ • g) + α • h := by
  refine ⟨fun hT ↦ ?_, fun ⟨g, hg, h, hh, hφ⟩ ↦
    asymmetricTruncatedToeplitz_eq_zero_of_mem hγ hα hg hh hφ⟩
  set c : ℂ := fourierCoeff (γ : UnitAddCircle → ℂ) 0
  have hc_lt : ‖c‖ < 1 := norm_fourierCoeff_zero_lt_one_of_innerModelSpace_ne_bot hγ hγ_ne
  set k₀ : LinfT := reproducingKernelZero γ
  obtain ⟨hk₀_sub, hk₀_mod⟩ :=
    (mem_modelSubmodule_iff γ _).mp (lpInftyToLpTwo_reproducingKernelZero_mem_modelSubmodule hγ)
  set w₀ : LinfT := fourierLp (T := 1) ∞ (-1) * (γ - algebraMap ℂ LinfT c)
  obtain ⟨_, hw₀_K⟩ := fourierLp_neg_one_mul_sub_mem_modelSubmodule hγ
  obtain ⟨hw₀_sub, hw₀_mod⟩ := (mem_modelSubmodule_iff γ _).mp hw₀_K
  obtain ⟨v₁, u₁, hv₁_perp, hdec₁⟩ :=
    exists_decomp_of_asymmetricTruncatedToeplitz_apply_eq_zero hα
      (show asymmetricTruncatedToeplitz γ α φ
        ⟨⟨AddCircle.lpInftyToLpTwo k₀, hk₀_sub⟩, hk₀_mod⟩ = 0 by rw [hT]; rfl)
  obtain ⟨v₂, u₂, hv₂_perp, hdec₂⟩ :=
    exists_decomp_of_asymmetricTruncatedToeplitz_apply_eq_zero hα
      (show asymmetricTruncatedToeplitz γ α φ
        ⟨⟨AddCircle.lpInftyToLpTwo w₀, hw₀_sub⟩, hw₀_mod⟩ = 0 by rw [hT]; rfl)
  have hdec₁' : AddCircle.lpInftyToLpTwo φ - (starRingEnd ℂ c) • (φ • AddCircle.lpInftyToLpTwo γ) =
      v₁ + α • (u₁ : L2T) := by
    have hlhs : φ • AddCircle.lpInftyToLpTwo k₀ =
        AddCircle.lpInftyToLpTwo φ - (starRingEnd ℂ c) • (φ • AddCircle.lpInftyToLpTwo γ) := by
      have hk₀_eq : k₀ = 1 - (starRingEnd ℂ c) • γ := by
        rw [show k₀ = reproducingKernelZero γ from rfl, reproducingKernelZero_def,
          AddCircle.fourierCoeff_lpInftyToLpTwo]
      rw [smul_lpInftyToLpTwo, smul_lpInftyToLpTwo, hk₀_eq,
        mul_sub, mul_one, mul_smul_comm, map_sub, map_smul]
    simpa only [hlhs] using hdec₁
  have hdec₂' : φ • AddCircle.lpInftyToLpTwo γ - c • AddCircle.lpInftyToLpTwo φ =
      fourierLp (T := 1) ∞ 1 • v₂ + α • (fourierLp (T := 1) ∞ 1 • (u₂ : L2T)) := by
    have hmul := congrArg (fun x : L2T ↦ fourierLp (T := 1) ∞ 1 • x) hdec₂
    have hzinv : fourierLp (T := 1) ∞ 1 * fourierLp (T := 1) ∞ (-1) = 1 := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_mul (fourierLp (T := 1) ∞ 1) (fourierLp (T := 1) ∞ (-1)),
        coeFn_fourierLp (T := 1) ∞ 1, coeFn_fourierLp (T := 1) ∞ (-1),
        Lp.coeFn_one (E := ℂ) (μ := μT)] with t hm h1 hm1 ho
      rw [hm, Pi.mul_apply, h1, hm1, ho, Pi.one_apply, mul_comm, TauCeti.fourier_neg_mul_fourier]
    have hlhs : fourierLp (T := 1) ∞ 1 • (φ • AddCircle.lpInftyToLpTwo w₀) =
        φ • AddCircle.lpInftyToLpTwo γ - c • AddCircle.lpInftyToLpTwo φ := by
      rw [smul_lpInftyToLpTwo, smul_lpInftyToLpTwo, smul_lpInftyToLpTwo]
      have heq : fourierLp (T := 1) ∞ 1 * (φ * w₀) = φ * γ - c • φ := by
        calc fourierLp (T := 1) ∞ 1 * (φ * w₀)
              = φ * ((fourierLp (T := 1) ∞ 1 * fourierLp (T := 1) ∞ (-1)) *
                  (γ - algebraMap ℂ LinfT c)) := by simp only [w₀]; ring
          _ = φ * (γ - algebraMap ℂ LinfT c) := by rw [hzinv, one_mul]
          _ = φ * γ - c • φ := by
                rw [mul_sub, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
      rw [heq, map_sub, map_smul]
    have hrhs : fourierLp (T := 1) ∞ 1 • (v₂ + α • (u₂ : L2T)) =
        fourierLp (T := 1) ∞ 1 • v₂ + α • (fourierLp (T := 1) ∞ 1 • (u₂ : L2T)) := by
      rw [← Lp.multiplicationOperator_apply, map_add, Lp.multiplicationOperator_apply,
        Lp.multiplicationOperator_apply, smul_smul_lp, mul_comm (fourierLp (T := 1) ∞ 1) α,
        ← smul_smul_lp]
    simpa only [hlhs, hrhs] using hmul
  set d : ℂ := 1 - starRingEnd ℂ c * c
  have hd_ne : d ≠ 0 := by
    have hd_real : d = ((1 - ‖c‖ ^ 2 : ℝ) : ℂ) := by
      rw [show d = 1 - starRingEnd ℂ c * c from rfl, Complex.conj_mul',
        Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]
    rw [hd_real, ne_eq, Complex.ofReal_eq_zero]
    nlinarith [norm_nonneg c]
  have hcomb : d • AddCircle.lpInftyToLpTwo φ =
      (v₁ + (starRingEnd ℂ c) • (fourierLp (T := 1) ∞ 1 • v₂)) +
        α • ((u₁ : L2T) + (starRingEnd ℂ c) • (fourierLp (T := 1) ∞ 1 • (u₂ : L2T))) := by
    have h2 := congrArg (fun x : L2T ↦ (starRingEnd ℂ c) • x) hdec₂'
    have hadd := congrArg₂ (· + ·) hdec₁' h2
    have hlhs : (AddCircle.lpInftyToLpTwo φ -
          (starRingEnd ℂ c) • (φ • AddCircle.lpInftyToLpTwo γ)) +
        (starRingEnd ℂ c) • (φ • AddCircle.lpInftyToLpTwo γ - c • AddCircle.lpInftyToLpTwo φ) =
        d • AddCircle.lpInftyToLpTwo φ := by
      rw [smul_sub, smul_smul, sub_smul, one_smul]; abel
    have hα_lin : α • ((u₁ : L2T) + (starRingEnd ℂ c) • (fourierLp (T := 1) ∞ 1 • (u₂ : L2T))) =
        α • (u₁ : L2T) + (starRingEnd ℂ c) • (α • (fourierLp (T := 1) ∞ 1 • (u₂ : L2T))) := by
      rw [← Lp.multiplicationOperator_apply, map_add, map_smul, Lp.multiplicationOperator_apply,
        Lp.multiplicationOperator_apply]
    have hrhs : (v₁ + α • (u₁ : L2T)) +
        (starRingEnd ℂ c) • (fourierLp (T := 1) ∞ 1 • v₂ +
          α • (fourierLp (T := 1) ∞ 1 • (u₂ : L2T))) =
        (v₁ + (starRingEnd ℂ c) • (fourierLp (T := 1) ∞ 1 • v₂)) +
          α • ((u₁ : L2T) + (starRingEnd ℂ c) • (fourierLp (T := 1) ∞ 1 • (u₂ : L2T))) := by
      rw [smul_add, hα_lin]; abel
    simpa only [hlhs, hrhs] using hadd
  have hneg_mem : star (d⁻¹ • (v₁ + (starRingEnd ℂ c) • (fourierLp (T := 1) ∞ 1 • v₂))) ∈
      TauCeti.hardySubmodule := by
    rw [star_smul, star_add, star_smul]
    exact TauCeti.hardySubmodule.smul_mem _
      (TauCeti.hardySubmodule.add_mem (star_mem_hardySubmodule_of_mem_orthogonal hv₁_perp)
        (TauCeti.hardySubmodule.smul_mem _
          (star_fourierLp_one_smul_mem_hardySubmodule_of_mem_orthogonal hv₂_perp)))
  have hpos_mem : d⁻¹ • ((u₁ : L2T) + (starRingEnd ℂ c) • (fourierLp (T := 1) ∞ 1 • (u₂ : L2T))) ∈
      TauCeti.hardySubmodule :=
    TauCeti.hardySubmodule.smul_mem _
      (TauCeti.hardySubmodule.add_mem u₁.property
        (TauCeti.hardySubmodule.smul_mem _
          (TauCeti.fourierLp_natCast_smul_mem_hardySubmodule 1 u₂.property)))
  let h : TauCeti.HardySpace := ⟨_, hneg_mem⟩
  let f₂ : TauCeti.HardySpace := ⟨_, hpos_mem⟩
  have hφ_split : AddCircle.lpInftyToLpTwo φ = star (h : L2T) + α • (f₂ : L2T) := by
    have hmul := congrArg (fun x : L2T ↦ d⁻¹ • x) hcomb
    rw [smul_smul, inv_mul_cancel₀ hd_ne, one_smul, smul_add] at hmul
    have hαsmul : d⁻¹ • (α • ((u₁ : L2T) +
        (starRingEnd ℂ c) • (fourierLp (T := 1) ∞ 1 • (u₂ : L2T)))) = α • (f₂ : L2T) := by
      rw [← Lp.multiplicationOperator_apply, ← map_smul, Lp.multiplicationOperator_apply]
    rw [hαsmul] at hmul
    simpa only [h, star_star] using hmul
  set kα : LinfT := reproducingKernelZero α
  have hkα_unit : IsHardyUnit kα := isHardyUnit_reproducingKernelZero hα hα_ne
  obtain ⟨hkα_sub, hkα_mod⟩ :=
    (mem_modelSubmodule_iff α _).mp (lpInftyToLpTwo_reproducingKernelZero_mem_modelSubmodule hα)
  have hkαh_mem : kα • (h : L2T) ∈ TauCeti.hardySubmodule :=
    smul_mem_hardySubmodule hkα_unit.mem_hardyMultiplierAlgebra h.property
  let kh : TauCeti.HardySpace := ⟨kα • (h : L2T), hkαh_mem⟩
  have hkh_perp : kh ∈ (TauCeti.innerModelSpace γ)ᗮ := by
    rw [← Submodule.orthogonalProjectionOnto_eq_zero_iff]
    apply Subtype.ext
    rw [Submodule.coe_zero, ← TauCeti.HardySpace.eqOn_diskFunction_zero_iff]
    intro w hw
    let wb : Metric.ball (0 : ℂ) 1 := ⟨w, hw⟩
    rw [diskFunction_coe_innerModelSpace hγ _ wb,
      lpInftyToLpTwo_modelKernelInfty_eq_starProjection hγ wb, Submodule.starProjection_apply,
      ← Submodule.coe_inner, ← Submodule.coe_inner,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    have hkw_K : AddCircle.lpInftyToLpTwo (modelKernelInfty γ wb) ∈ modelSubmodule γ := by
      rw [lpInftyToLpTwo_modelKernelInfty_eq_starProjection hγ wb]
      exact (mem_modelSubmodule_iff γ _).mpr
        ⟨_, (TauCeti.innerModelSpace γ).starProjection_apply_mem _⟩
    obtain ⟨hkw_sub, hkw_mod⟩ := (mem_modelSubmodule_iff γ _).mp hkw_K
    have h0 : ⟪AddCircle.lpInftyToLpTwo kα,
        φ • AddCircle.lpInftyToLpTwo (modelKernelInfty γ wb)⟫_ℂ = 0 := by
      have hTapp : asymmetricTruncatedToeplitz γ α φ
          ⟨⟨AddCircle.lpInftyToLpTwo (modelKernelInfty γ wb), hkw_sub⟩, hkw_mod⟩ = 0 := by
        rw [hT]; rfl
      have hin := inner_asymmetricTruncatedToeplitz_apply γ α φ
        ⟨⟨AddCircle.lpInftyToLpTwo kα, hkα_sub⟩, hkα_mod⟩
        ⟨⟨AddCircle.lpInftyToLpTwo (modelKernelInfty γ wb), hkw_sub⟩, hkw_mod⟩
      rw [hTapp, inner_zero_right] at hin
      exact hin.symm
    rw [inner_lpInftyToLpTwo_mul_star_eq, hφ_split, inner_add_right] at h0
    have hterm2 :
        ⟪AddCircle.lpInftyToLpTwo (kα * star (modelKernelInfty γ wb)), α • (f₂ : L2T)⟫_ℂ = 0 := by
      rw [mul_comm kα (star (modelKernelInfty γ wb)), ← smul_lpInftyToLpTwo, inner_smul_lp_left,
        star_star, smul_smul_lp, mul_comm (modelKernelInfty γ wb) α, ← smul_smul_lp]
      have hmf₂ := smul_mem_hardySubmodule
        (modelKernelInfty_mem_hardyMultiplierAlgebra hγ.mem_hardyMultiplierAlgebra wb) f₂.property
      have hperp : ⟪TauCeti.toeplitz α ⟨modelKernelInfty γ wb • (f₂ : L2T), hmf₂⟩,
          ⟨AddCircle.lpInftyToLpTwo kα, hkα_sub⟩⟫_ℂ = 0 := by
        rw [TauCeti.innerModelSpace_def] at hkα_mod
        exact (Submodule.mem_orthogonal _ _).mp hkα_mod _ ⟨_, rfl⟩
      change ⟪((⟨AddCircle.lpInftyToLpTwo kα, hkα_sub⟩ : TauCeti.HardySpace) : L2T),
        α • ((⟨modelKernelInfty γ wb • (f₂ : L2T), hmf₂⟩ : TauCeti.HardySpace) : L2T)⟫_ℂ = 0
      rw [← TauCeti.inner_toeplitz_apply, inner_eq_zero_symm]
      exact hperp
    rw [hterm2, add_zero, inner_star_right, star_lpInftyToLpTwo, star_mul', star_star,
      ← smul_lpInftyToLpTwo, ← inner_smul_lp_left] at h0
    have hkw_eq : ((TauCeti.innerModelSpace γ).orthogonalProjectionOnto
        (TauCeti.HardySpace.reproducingKernel wb) : TauCeti.HardySpace) =
        ⟨AddCircle.lpInftyToLpTwo (modelKernelInfty γ wb), hkw_sub⟩ := by
      apply Subtype.ext
      rw [Submodule.coe_orthogonalProjectionOnto_apply,
        ← lpInftyToLpTwo_modelKernelInfty_eq_starProjection hγ wb]
    rw [hkw_eq, Submodule.coe_inner]
    exact inner_eq_zero_symm.mp h0
  have hkh_range : kh ∈ LinearMap.range (TauCeti.toeplitz γ).toLinearMap := by
    have : CompleteSpace (LinearMap.range (TauCeti.toeplitz γ).toLinearMap) :=
      (TauCeti.isClosed_range_toeplitz_of_isInnerMultiplier hγ).completeSpace_coe
    rw [TauCeti.innerModelSpace_def, Submodule.orthogonal_orthogonal] at hkh_perp
    exact hkh_perp
  obtain ⟨q, hq⟩ := hkh_range
  obtain ⟨_, b, hb_mem, hkαb⟩ := (isHardyUnit_iff kα).mp hkα_unit
  have hbq_mem := smul_mem_hardySubmodule hb_mem q.property
  refine ⟨b • (q : L2T), hbq_mem, (f₂ : L2T), f₂.property, ?_⟩
  rw [hφ_split]; congr 2
  have hq_coe : γ • (q : L2T) = kα • (h : L2T) := by
    have h1 : ((TauCeti.toeplitz γ q : TauCeti.HardySpace) : L2T) = (kh : L2T) :=
      congrArg Subtype.val hq
    rwa [TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hγ.mem_hardyMultiplierAlgebra q,
      Lp.multiplicationOperator_apply] at h1
  calc (h : L2T) = (b * kα) • (h : L2T) := by rw [mul_comm, hkαb, one_smul_lp]
    _ = b • (kα • (h : L2T)) := (smul_smul_lp _ _ _).symm
    _ = b • (γ • (q : L2T)) := by rw [← hq_coe]
    _ = γ • (b • (q : L2T)) := by rw [smul_smul_lp, mul_comm b γ, ← smul_smul_lp]

/-- **Sarason zero-symbol criterion**: for any inner multiplier $\gamma$ (including unimodular
constants), $A_\varphi^\gamma = 0$ if and only if
$\varphi \in \overline{\gamma H^2} + \gamma H^2$. -/
theorem truncatedToeplitz_eq_zero_iff
    {γ φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hγ : TauCeti.IsInnerMultiplier γ) :
    ModelSpace.truncatedToeplitz γ φ = 0 ↔
      ∃ g ∈ TauCeti.hardySubmodule, ∃ h ∈ TauCeti.hardySubmodule,
        AddCircle.lpInftyToLpTwo φ = star (γ • g) + γ • h := by
  rw [← asymmetricTruncatedToeplitz_self_eq]
  by_cases hne : TauCeti.innerModelSpace γ ≠ ⊥
  · exact asymmetricTruncatedToeplitz_eq_zero_iff hγ hγ hne hne
  · push Not at hne
    refine ⟨fun _ ↦ ?_, fun ⟨g, hg, h, hh, hφ⟩ ↦
      asymmetricTruncatedToeplitz_eq_zero_of_mem hγ hγ hg hh hφ⟩
    have : CompleteSpace (LinearMap.range (TauCeti.toeplitz γ).toLinearMap) :=
      (TauCeti.isClosed_range_toeplitz_of_isInnerMultiplier hγ).completeSpace_coe
    have htop : LinearMap.range (TauCeti.toeplitz γ).toLinearMap = ⊤ := by
      rw [← Submodule.orthogonal_orthogonal (LinearMap.range (TauCeti.toeplitz γ).toLinearMap),
        ← TauCeti.innerModelSpace_def, hne, Submodule.bot_orthogonal_eq_top]
    obtain ⟨g, hg⟩ : TauCeti.hardyBasis 0 ∈ LinearMap.range (TauCeti.toeplitz γ).toLinearMap := by
      rw [htop]; trivial
    have hstar_mem : star γ ∈ TauCeti.hardyMultiplierAlgebra := by
      rw [AddCircle.mem_hardyMultiplierAlgebra_iff_mem_hardySubmodule]
      have hcoe : γ • (g : L2T) = (TauCeti.hardyBasis 0 : L2T) := by
        have h1 : ((TauCeti.toeplitz γ g : TauCeti.HardySpace) : L2T) =
            (TauCeti.hardyBasis 0 : L2T) := congrArg Subtype.val hg
        rwa [TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra
          hγ.mem_hardyMultiplierAlgebra g, Lp.multiplicationOperator_apply] at h1
      rw [← mul_one (star γ), ← smul_lpInftyToLpTwo, lpInftyToLpTwo_one, ← hcoe,
        smul_smul_lp, star_mul_inner_eq_one hγ, one_smul_lp]
      exact g.property
    obtain ⟨c, rfl⟩ := (mem_hardyMultiplierAlgebra_and_star_iff γ).mp
      ⟨hγ.mem_hardyMultiplierAlgebra, hstar_mem⟩
    have hc_mul : starRingEnd ℂ c * c = 1 := by
      have h1 := star_mul_inner_eq_one hγ
      rw [star_algebraMap_lp, ← map_mul] at h1
      have h2 := congrArg AddCircle.lpInftyToLpTwo h1
      rw [lpInftyToLpTwo_algebraMap, lpInftyToLpTwo_one] at h2
      have h3 := congrArg (fun x ↦ ⟪(TauCeti.hardyBasis 0 : L2T), x⟫_ℂ) h2
      have horth : ⟪(TauCeti.hardyBasis 0 : L2T), (TauCeti.hardyBasis 0 : L2T)⟫_ℂ = 1 := by
        simpa only [Submodule.coe_inner, ↓reduceIte] using
          orthonormal_iff_ite.mp TauCeti.hardyBasis.orthonormal 0 0
      simpa only [inner_smul_right, horth, mul_one] using h3
    have hsplit :=
      TauCeti.hardySubmodule.starProjection_add_starProjection_orthogonal
        (AddCircle.lpInftyToLpTwo φ)
    let u : TauCeti.HardySpace :=
      ⟨TauCeti.hardySubmodule.starProjection (AddCircle.lpInftyToLpTwo φ),
        TauCeti.hardySubmodule.starProjection_apply_mem (AddCircle.lpInftyToLpTwo φ)⟩
    let v : L2T := TauCeti.hardySubmoduleᗮ.starProjection (AddCircle.lpInftyToLpTwo φ)
    have hv_star : star v ∈ TauCeti.hardySubmodule :=
      star_mem_hardySubmodule_of_mem_orthogonal
        (TauCeti.hardySubmoduleᗮ.starProjection_apply_mem (AddCircle.lpInftyToLpTwo φ))
    refine ⟨((starRingEnd ℂ c) • ⟨star v, hv_star⟩ : TauCeti.HardySpace),
      ((starRingEnd ℂ c) • ⟨star v, hv_star⟩ : TauCeti.HardySpace).property,
      ((starRingEnd ℂ c) • u : TauCeti.HardySpace),
      ((starRingEnd ℂ c) • u : TauCeti.HardySpace).property, ?_⟩
    have hsmul_alg : ∀ x : L2T, (algebraMap ℂ LinfT c) • x = c • x := fun x ↦ by
      rw [← Lp.multiplicationOperator_apply, Lp.multiplicationOperator_algebraMap,
        smul_apply, ContinuousLinearMap.id_apply]
    have hterm1 : star ((algebraMap ℂ LinfT c) •
        (((starRingEnd ℂ c) • (⟨star v, hv_star⟩ : TauCeti.HardySpace) : TauCeti.HardySpace) :
          L2T)) = v := by
      change star ((algebraMap ℂ LinfT c) • ((starRingEnd ℂ c) • star v)) = v
      rw [hsmul_alg, smul_smul, mul_comm c (starRingEnd ℂ c), hc_mul, one_smul, star_star]
    have hterm2 : (algebraMap ℂ LinfT c) •
        (((starRingEnd ℂ c) • u : TauCeti.HardySpace) : L2T) =
        TauCeti.hardySubmodule.starProjection (AddCircle.lpInftyToLpTwo φ) := by
      change (algebraMap ℂ LinfT c) •
        ((starRingEnd ℂ c) • TauCeti.hardySubmodule.starProjection (AddCircle.lpInftyToLpTwo φ)) = _
      rw [hsmul_alg, smul_smul, mul_comm c (starRingEnd ℂ c), hc_mul, one_smul]
    rw [hterm1, hterm2, add_comm]
    exact hsplit.symm

/-! ### Concrete non-degenerate witnesses -/

/-- Concrete zero-symbol witness: $A_z^{z, z} = 0$ on $\mathcal{K}_z$. -/
theorem asymmetricTruncatedToeplitz_fourierLp_one_self_eq_zero :
    asymmetricTruncatedToeplitz (fourierLp (T := 1) ∞ 1) (fourierLp (T := 1) ∞ 1)
      (fourierLp (T := 1) ∞ 1) = 0 := by
  have hz : TauCeti.IsInnerMultiplier (fourierLp (T := 1) ∞ 1) := by
    simpa using TauCeti.isInnerMultiplier_fourierLp_natCast 1
  refine asymmetricTruncatedToeplitz_eq_zero_of_mem hz hz
    TauCeti.hardySubmodule.zero_mem (TauCeti.hardyBasis 0).property ?_
  rw [← Lp.multiplicationOperator_apply, map_zero, star_zero, zero_add,
    ← mul_one (fourierLp (T := 1) ∞ 1), ← smul_lpInftyToLpTwo, lpInftyToLpTwo_one, mul_one]

/-- Concrete nonzero-operator witness: $A_1^{z, z} \neq 0$ on $\mathcal{K}_z$. -/
theorem asymmetricTruncatedToeplitz_fourierLp_one_one_ne_zero :
    asymmetricTruncatedToeplitz (fourierLp (T := 1) ∞ 1) (fourierLp (T := 1) ∞ 1) 1 ≠ 0 := by
  intro h0
  rw [asymmetricTruncatedToeplitz_one] at h0
  apply innerModelSpace_fourierLp_one_ne_bot
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  have h1 := congrArg (fun T : TauCeti.innerModelSpace (fourierLp (T := 1) ∞ 1) →L[ℂ]
      TauCeti.innerModelSpace (fourierLp (T := 1) ∞ 1) ↦
        (T ⟨x, hx⟩ : TauCeti.HardySpace)) h0
  simpa only [ContinuousLinearMap.id_apply, zero_apply, Submodule.coe_zero] using h1

end HardySpace
