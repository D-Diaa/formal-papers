module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
public import PaperLib.Analysis.OperatorIdeal.OperatorPowers
public import PaperLib.Analysis.PositiveDefinite.ConditionalMeanEmbedding
public import PaperLib.Analysis.PositiveDefinite.KernelMeanEmbedding

/-!
# Mercer Interpolation Spaces, Canonical Embeddings, and Sobolev Operator Norms

This module develops abstract Mercer interpolation spaces `RKHS.MercerPowerSpace M α` associated
with a `RKHS.MercerExpansion H_K ν ι` on a real reproducing kernel Hilbert space `H_K`,
together with canonical embeddings, covariance operators, and Sobolev operator norms. All results
are proved under standard Lean axioms.

## Main declarations

* Section 1 (`RKHS.MercerExpansion`):
  `RKHS.MercerExpansion`, `RKHS.MercerExpansion.eigval_nonneg`,
  `RKHS.MercerExpansion.eigval_le_tsum`,
  `RKHS.MercerExpansion.eigvalLp`, `RKHS.MercerExpansion.eigvalLp_def`,
  `RKHS.MercerExpansion.eigvalLp_apply`, `RKHS.MercerExpansion.eigvalRpowLp`,
  `RKHS.MercerExpansion.eigvalRpowLp_def`, `RKHS.MercerExpansion.eigvalRpowLp_apply`,
  `RKHS.MercerExpansion.featureMap_repr`, `RKHS.MercerExpansion.hasSum_kernel_diag`,
  `RKHS.MercerExpansion.hasSum_kernel`, `RKHS.MercerExpansion.integral_eigfun_mul`,
  `RKHS.MercerExpansion.kernelCovOp_eq_diagCLM`, `RKHS.MercerExpansion.kernelCovOp_apply_basis`,
  `RKHS.MercerExpansion.effectiveDimension`, `RKHS.MercerExpansion.effectiveDimension_def`,
  `RKHS.MercerExpansion.effectiveDimension_eq_tsum`.
* Section 2 (`RKHS.MercerPowerSpace`):
  `RKHS.MercerPowerSpace`, `RKHS.MercerPowerSpace.toLp_zero`, `RKHS.MercerPowerSpace.toLp_add`,
  `RKHS.MercerPowerSpace.toLp_sub`, `RKHS.MercerPowerSpace.toLp_neg`,
  `RKHS.MercerPowerSpace.toLp_smul`, `RKHS.MercerPowerSpace.norm_eq_norm_toLp`,
  `RKHS.MercerPowerSpace.inner_eq_inner_toLp`, `RKHS.MercerExpansion.toLpEquiv`,
  `RKHS.MercerExpansion.toLpEquiv_def`, `RKHS.MercerExpansion.toLpEquiv_apply`,
  `RKHS.MercerExpansion.toLpEquiv_symm_apply`, `RKHS.MercerExpansion.powerBasis`,
  `RKHS.MercerExpansion.powerBasis_def`, `RKHS.MercerExpansion.powerBasis_repr_apply`,
  `RKHS.MercerExpansion.powerBasis_toLp_apply`, `RKHS.MercerExpansion.equivBase`,
  `RKHS.MercerExpansion.equivBase_def`, `RKHS.MercerExpansion.equivBase_powerBasis`,
  `RKHS.MercerExpansion.equivBase_symm_basis`, `RKHS.MercerExpansion.powerIso`,
  `RKHS.MercerExpansion.powerIso_def`, `RKHS.MercerExpansion.powerIso_toLp`,
  `RKHS.MercerExpansion.powerIso_powerBasis`.
* Section 3 (Canonical embeddings, adjoints, and covariance operators):
  `RKHS.MercerExpansion.embedOp`, `RKHS.MercerExpansion.embedOp_def`,
  `RKHS.MercerExpansion.embedOp_toLp_apply`, `RKHS.MercerExpansion.embedOp_apply_basis`,
  `RKHS.MercerExpansion.embedOp_adjoint_toLp_apply`,
  `RKHS.MercerExpansion.embedOp_adjoint_apply_basis`,
  `RKHS.MercerExpansion.embedOp_refl`, `RKHS.MercerExpansion.embedOp_comp`,
  `RKHS.MercerExpansion.embedOp_adjoint_comp`, `RKHS.MercerExpansion.embedCovOp`,
  `RKHS.MercerExpansion.embedCovOp_def`, `RKHS.MercerExpansion.embedCovOp_eq_diagCLM`,
  `RKHS.MercerExpansion.embedCovOp_apply_basis`, `RKHS.MercerExpansion.embedCovOp_isPositive`,
  `RKHS.MercerExpansion.embedCovOp_sqrt_apply_basis`,
  `RKHS.MercerExpansion.embedOp_adjoint_comp_powerIso`, `RKHS.MercerExpansion.embedFromBase`,
  `RKHS.MercerExpansion.embedFromBase_def`, `RKHS.MercerExpansion.embedFromBase_apply_basis`,
  `RKHS.MercerExpansion.embedFromBase_adjoint_apply_basis`,
  `RKHS.MercerExpansion.embedFromBase_adjoint_comp_embedFromBase_apply_basis`.
* Section 4 (Sobolev operator norms):
  `RKHS.sobolevOpNorm`, `RKHS.sobolevOpNorm_def`, `RKHS.sobolevOpNorm_nonneg`,
  `RKHS.sobolevOpNorm_eq_norm_comp_sqrt`, `RKHS.sobolevENorm`, `RKHS.sobolevENorm_def`,
  `RKHS.sobolevENorm_eq_comp_sqrt`, `RKHS.sobolevENorm_toLinearMap_eq_ofReal_sobolevOpNorm`,
  `RKHS.sobolevOpNormOne`, `RKHS.sobolevOpNormOne_def`,
  `RKHS.sobolevOpNormOne_eq_sobolevOpNorm`.
* Section 5 (Non-vacuity witness):
  `RKHS.exists_mercerExpansion_witness`.
-/

public section

noncomputable section

open MeasureTheory Filter
open scoped InnerProductSpace lp ENNReal

namespace RKHS

/-! ### Section 1: Mercer systems and kernel covariance diagonalization -/

section MercerExpansion

/-- A Mercer spectral system for a real RKHS `H_K` over `(X, ν)` indexed by `ι`. -/
structure MercerExpansion {X : Type*} [MeasurableSpace X]
    (H_K : Type*) [NormedAddCommGroup H_K] [InnerProductSpace ℝ H_K] [CompleteSpace H_K]
    [RKHS ℝ H_K X ℝ] (ν : Measure X) (ι : Type*) where
  /-- Strictly positive Mercer eigenvalues. -/
  eigval : ι → ℝ
  /-- Positivity of each Mercer eigenvalue. -/
  eigval_pos : ∀ i, 0 < eigval i
  /-- Summability of the Mercer eigenvalue family. -/
  eigval_summable : Summable eigval
  /-- Mercer eigenfunctions on `X`. -/
  eigfun : ι → X → ℝ
  /-- Square-integrability of each Mercer eigenfunction with respect to `ν`. -/
  eigfun_memLp : ∀ i, MeasureTheory.MemLp (eigfun i) 2 ν
  /-- `L²(ν)`-orthonormality of the Mercer eigenfunctions. -/
  eigfun_orthonormal : Orthonormal ℝ (fun i ↦ (eigfun_memLp i).toLp (eigfun i))
  /-- Hilbert basis of `H_K` formed by the scaled eigenfunctions. -/
  basis : HilbertBasis ι ℝ H_K
  /-- Pointwise identification `basis i x = √(eigval i) * eigfun i x`. -/
  basis_apply : ∀ i x, basis i x = Real.sqrt (eigval i) * eigfun i x

namespace MercerExpansion

variable {X ι : Type*} [MeasurableSpace X]
variable {H_K : Type*} [NormedAddCommGroup H_K] [InnerProductSpace ℝ H_K] [CompleteSpace H_K]
  [RKHS ℝ H_K X ℝ] {ν : Measure X}

/-- Nonnegativity of Mercer eigenvalues. -/
theorem eigval_nonneg (M : MercerExpansion H_K ν ι) (i : ι) : 0 ≤ M.eigval i :=
  (M.eigval_pos i).le

/-- Each Mercer eigenvalue is bounded above by the trace sum `∑' j, M.eigval j`. -/
theorem eigval_le_tsum (M : MercerExpansion H_K ν ι) (i : ι) :
    M.eigval i ≤ ∑' j, M.eigval j :=
  M.eigval_summable.le_tsum i fun j _ ↦ M.eigval_nonneg j

private lemma memℓp_eigval (M : MercerExpansion H_K ν ι) : Memℓp M.eigval ⊤ := by
  rw [memℓp_infty_iff]
  refine ⟨∑' j, M.eigval j, ?_⟩
  rintro _ ⟨i, rfl⟩
  change ‖M.eigval i‖ ≤ ∑' j, M.eigval j
  rw [Real.norm_of_nonneg (M.eigval_nonneg i)]
  exact M.eigval_le_tsum i

/-- The Mercer eigenvalue sequence as an element of `ℓ^∞(ι, ℝ)`. -/
def eigvalLp (M : MercerExpansion H_K ν ι) : lp (fun _ : ι ↦ ℝ) ⊤ :=
  ⟨M.eigval, memℓp_eigval M⟩

/-- Definitional unfolding of `MercerExpansion.eigvalLp`. -/
theorem eigvalLp_def (M : MercerExpansion H_K ν ι) :
    (M.eigvalLp : ι → ℝ) = M.eigval := by
  unfold eigvalLp
  rfl

/-- Coordinate evaluation of `MercerExpansion.eigvalLp`. -/
@[simp]
theorem eigvalLp_apply (M : MercerExpansion H_K ν ι) (i : ι) :
    M.eigvalLp i = M.eigval i :=
  congr_fun M.eigvalLp_def i

private lemma rpow_le_rpow_tsum (M : MercerExpansion H_K ν ι) {s : ℝ} (hs : 0 ≤ s) (i : ι) :
    M.eigval i ^ s ≤ (∑' j, M.eigval j) ^ s :=
  Real.rpow_le_rpow (M.eigval_nonneg i) (M.eigval_le_tsum i) hs

private lemma memℓp_eigvalRpow (M : MercerExpansion H_K ν ι) {s : ℝ} (hs : 0 ≤ s) :
    Memℓp (fun i ↦ M.eigval i ^ s) ⊤ := by
  rw [memℓp_infty_iff]
  refine ⟨(∑' j, M.eigval j) ^ s, ?_⟩
  rintro _ ⟨i, rfl⟩
  change ‖M.eigval i ^ s‖ ≤ (∑' j, M.eigval j) ^ s
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (M.eigval_nonneg i) s)]
  exact rpow_le_rpow_tsum M hs i

/-- Nonnegative real powers `(M.eigval i) ^ s` as an element of `ℓ^∞(ι, ℝ)`. -/
def eigvalRpowLp (M : MercerExpansion H_K ν ι) {s : ℝ} (hs : 0 ≤ s) : lp (fun _ : ι ↦ ℝ) ⊤ :=
  ⟨fun i ↦ M.eigval i ^ s, memℓp_eigvalRpow M hs⟩

/-- Definitional unfolding of `MercerExpansion.eigvalRpowLp`. -/
theorem eigvalRpowLp_def (M : MercerExpansion H_K ν ι) {s : ℝ} (hs : 0 ≤ s) :
    (M.eigvalRpowLp hs : ι → ℝ) = fun i ↦ M.eigval i ^ s := by
  unfold eigvalRpowLp
  rfl

/-- Coordinate evaluation of `MercerExpansion.eigvalRpowLp`. -/
@[simp]
theorem eigvalRpowLp_apply (M : MercerExpansion H_K ν ι) {s : ℝ} (hs : 0 ≤ s) (i : ι) :
    M.eigvalRpowLp hs i = M.eigval i ^ s :=
  congr_fun (M.eigvalRpowLp_def hs) i

/-- Coordinate representation of `featureMap H_K x` in the Mercer Hilbert basis `M.basis`. -/
theorem featureMap_repr (M : MercerExpansion H_K ν ι) (x : X) (i : ι) :
    M.basis.repr (featureMap H_K x) i = Real.sqrt (M.eigval i) * M.eigfun i x := by
  rw [M.basis.repr_apply_apply, inner_featureMap, M.basis_apply]

/-- Diagonal Mercer series expansion of `kernel H_K x x 1`. -/
theorem hasSum_kernel_diag (M : MercerExpansion H_K ν ι) (x : X) :
    HasSum (fun i ↦ M.eigval i * (M.eigfun i x) ^ 2) (RKHS.kernel H_K x x 1) := by
  have hsum := M.basis.hasSum_inner_mul_inner (featureMap H_K x) (featureMap H_K x)
  rw [featureMap_inner_featureMap] at hsum
  refine hsum.congr_fun fun i ↦ ?_
  rw [real_inner_comm (featureMap H_K x) (M.basis i), featureMap_inner, M.basis_apply]
  have hsq : Real.sqrt (M.eigval i) * Real.sqrt (M.eigval i) = M.eigval i :=
    Real.mul_self_sqrt (M.eigval_nonneg i)
  calc
    M.eigval i * M.eigfun i x ^ 2 =
        (Real.sqrt (M.eigval i) * Real.sqrt (M.eigval i)) * (M.eigfun i x) ^ 2 := by rw [hsq]
    _ = Real.sqrt (M.eigval i) * M.eigfun i x * (Real.sqrt (M.eigval i) * M.eigfun i x) := by
      ring

/-- Pointwise Mercer series expansion of `kernel H_K x y 1`. -/
theorem hasSum_kernel (M : MercerExpansion H_K ν ι) (x y : X) :
    HasSum (fun i ↦ M.eigval i * M.eigfun i x * M.eigfun i y) (RKHS.kernel H_K x y 1) := by
  have hsum := M.basis.hasSum_inner_mul_inner (featureMap H_K x) (featureMap H_K y)
  rw [featureMap_inner_featureMap] at hsum
  refine hsum.congr_fun fun i ↦ ?_
  rw [featureMap_inner, inner_featureMap, M.basis_apply, M.basis_apply]
  have hsq : Real.sqrt (M.eigval i) * Real.sqrt (M.eigval i) = M.eigval i :=
    Real.mul_self_sqrt (M.eigval_nonneg i)
  calc
    M.eigval i * M.eigfun i x * M.eigfun i y =
        (Real.sqrt (M.eigval i) * Real.sqrt (M.eigval i)) * M.eigfun i x * M.eigfun i y := by
      rw [hsq]
    _ = Real.sqrt (M.eigval i) * M.eigfun i x * (Real.sqrt (M.eigval i) * M.eigfun i y) := by
      ring

/-- `L²(ν)`-orthonormality integral identity for Mercer eigenfunctions. -/
theorem integral_eigfun_mul [DecidableEq ι] (M : MercerExpansion H_K ν ι) (i j : ι) :
    ∫ x, M.eigfun i x * M.eigfun j x ∂ν = if i = j then 1 else 0 := by
  have horth := (orthonormal_iff_ite.mp M.eigfun_orthonormal) i j
  rw [L2.inner_def] at horth
  have hcongr :
      (fun x ↦ ⟪(M.eigfun_memLp i).toLp (M.eigfun i) x,
        (M.eigfun_memLp j).toLp (M.eigfun j) x⟫_ℝ) =ᵐ[ν]
      (fun x ↦ M.eigfun i x * M.eigfun j x) := by
    filter_upwards [(M.eigfun_memLp i).coeFn_toLp,
      (M.eigfun_memLp j).coeFn_toLp] with x hxi hxj
    rw [hxi, hxj, RCLike.inner_apply, RCLike.conj_to_real, mul_comm]
  rw [integral_congr_ae hcongr] at horth
  exact horth

/-- Diagonalization of `kernelCovOp H_K ν` in the Mercer basis `M.basis`. -/
theorem kernelCovOp_eq_diagCLM (M : MercerExpansion H_K ν ι)
    (hInt : Integrable
      (fun x ↦ InnerProductSpace.rankOne ℝ (featureMap H_K x) (featureMap H_K x)) ν) :
    kernelCovOp H_K ν = M.basis.diagCLM M.eigvalLp := by
  classical
  refine ContinuousLinearMap.ext fun g ↦ ?_
  refine ext_inner_left ℝ fun f ↦ ?_
  have hbasis_inner (i j : ι) : ⟪M.basis i, kernelCovOp H_K ν (M.basis j)⟫_ℝ =
      ⟪M.basis i, M.basis.diagCLM M.eigvalLp (M.basis j)⟫_ℝ := by
    rw [inner_kernelCovOp_apply hInt (M.basis i) (M.basis j)]
    have hmul : (fun x ↦ M.basis i x * M.basis j x) =
        fun x ↦ (Real.sqrt (M.eigval i) * Real.sqrt (M.eigval j)) *
          (M.eigfun i x * M.eigfun j x) := by
      ext x
      rw [M.basis_apply, M.basis_apply]
      ring
    rw [hmul, integral_const_mul, M.integral_eigfun_mul i j,
      M.basis.diagCLM_apply_basis, inner_smul_right, M.eigvalLp_apply]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), mul_one,
        Real.mul_self_sqrt (M.eigval_nonneg i),
        real_inner_self_eq_norm_sq, M.basis.orthonormal.1 i, one_pow, mul_one]
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hij h).elim), mul_zero,
        M.basis.orthonormal.inner_eq_zero hij, mul_zero]
  have hf_sum : HasSum (fun i ↦ M.basis.repr f i • M.basis i) f := M.basis.hasSum_repr f
  have hright (x : H_K) (A : H_K →L[ℝ] H_K) :
      HasSum (fun j ↦ M.basis.repr g j * ⟪x, A (M.basis j)⟫_ℝ) ⟪x, A g⟫_ℝ := by
    have hg := ((innerSL ℝ x).comp A).hasSum (M.basis.hasSum_repr g)
    refine hg.congr_fun fun j ↦ ?_
    simp [smul_eq_mul]
  have hbasis_g (i : ι) :
      ⟪M.basis i, kernelCovOp H_K ν g⟫_ℝ = ⟪M.basis i, M.basis.diagCLM M.eigvalLp g⟫_ℝ := by
    have h1 := hright (M.basis i) (kernelCovOp H_K ν)
    have h2 := hright (M.basis i) (M.basis.diagCLM M.eigvalLp)
    exact h1.unique (by simpa only [hbasis_inner] using h2)
  have hleft (A : H_K →L[ℝ] H_K) :
      HasSum (fun i ↦ M.basis.repr f i * ⟪M.basis i, A g⟫_ℝ) ⟪f, A g⟫_ℝ := by
    have hf := (innerSL ℝ (A g)).hasSum hf_sum
    rw [innerSL_apply_apply, real_inner_comm] at hf
    refine hf.congr_fun fun i ↦ ?_
    rw [innerSL_apply_apply, inner_smul_right, real_inner_comm (A g) (M.basis i)]
  have h1 := hleft (kernelCovOp H_K ν)
  have h2 := hleft (M.basis.diagCLM M.eigvalLp)
  exact h1.unique (by simpa only [hbasis_g] using h2)

/-- Eigenvalue equation for `kernelCovOp H_K ν` on `M.basis i`. -/
theorem kernelCovOp_apply_basis (M : MercerExpansion H_K ν ι)
    (hInt : Integrable
      (fun x ↦ InnerProductSpace.rankOne ℝ (featureMap H_K x) (featureMap H_K x)) ν)
    (i : ι) :
    kernelCovOp H_K ν (M.basis i) = M.eigval i • M.basis i := by
  rw [M.kernelCovOp_eq_diagCLM hInt, M.basis.diagCLM_apply_basis, M.eigvalLp_apply]

/-- Effective dimension `tr(C_X (C_X + λ I)⁻¹)` associated with a Mercer system. -/
def effectiveDimension (_M : MercerExpansion H_K ν ι) (lam : ℝ) : ℝ :=
  (kernelCovOp H_K ν ∘L ContinuousLinearMap.posAddSmulInv (kernelCovOp H_K ν) lam).operatorTrace

/-- Definitional unfolding of `MercerExpansion.effectiveDimension`. -/
theorem effectiveDimension_def (M : MercerExpansion H_K ν ι) (lam : ℝ) :
    M.effectiveDimension lam =
      (kernelCovOp H_K ν ∘L
        ContinuousLinearMap.posAddSmulInv (kernelCovOp H_K ν) lam).operatorTrace := by
  unfold effectiveDimension
  rfl

/-- Series formula for the effective dimension: `∑' i, M.eigval i / (M.eigval i + lam)`. -/
theorem effectiveDimension_eq_tsum (M : MercerExpansion H_K ν ι)
    (hInt : Integrable
      (fun x ↦ InnerProductSpace.rankOne ℝ (featureMap H_K x) (featureMap H_K x)) ν)
    {lam : ℝ} (hlam : 0 < lam) :
    M.effectiveDimension lam = ∑' i, M.eigval i / (M.eigval i + lam) := by
  rw [effectiveDimension_def, M.kernelCovOp_eq_diagCLM hInt]
  have hd_mem : Memℓp (fun i ↦ M.eigval i / (M.eigval i + lam)) ⊤ := by
    rw [memℓp_infty_iff]
    refine ⟨1, ?_⟩
    rintro _ ⟨i, rfl⟩
    change ‖M.eigval i / (M.eigval i + lam)‖ ≤ 1
    have hden : 0 < M.eigval i + lam := add_pos (M.eigval_pos i) hlam
    rw [Real.norm_of_nonneg (div_nonneg (M.eigval_nonneg i) hden.le), div_le_one hden]
    linarith
  let d : lp (fun _ : ι ↦ ℝ) ⊤ := ⟨fun i ↦ M.eigval i / (M.eigval i + lam), hd_mem⟩
  have hcomp :
      M.basis.diagCLM M.eigvalLp ∘L
          ContinuousLinearMap.posAddSmulInv (M.basis.diagCLM M.eigvalLp) lam =
        M.basis.diagCLM d := by
    have hpos : (M.basis.diagCLM M.eigvalLp).IsPositive :=
      M.basis.isPositive_diagCLM fun i ↦ by rw [M.eigvalLp_apply]; exact M.eigval_nonneg i
    have hcomm :
        M.basis.diagCLM M.eigvalLp ∘L
            (M.basis.diagCLM M.eigvalLp + lam • ContinuousLinearMap.id ℝ H_K) =
          (M.basis.diagCLM M.eigvalLp + lam • ContinuousLinearMap.id ℝ H_K) ∘L
            M.basis.diagCLM M.eigvalLp := by
      refine ContinuousLinearMap.ext fun x ↦ ?_
      apply M.basis.repr.injective
      ext i
      simp [add_apply, smul_apply]
    have hmul :
        (M.basis.diagCLM M.eigvalLp + lam • ContinuousLinearMap.id ℝ H_K) ∘L
            M.basis.diagCLM d =
          M.basis.diagCLM M.eigvalLp := by
      refine ContinuousLinearMap.ext fun x ↦ ?_
      apply M.basis.repr.injective
      ext i
      simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply,
        ContinuousLinearMap.id_apply, map_add, map_smul, lp.coeFn_add, lp.coeFn_smul,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, HilbertBasis.diagCLM_repr_apply,
        M.eigvalLp_apply]
      change M.eigval i * (d i * M.basis.repr x i) + lam * (d i * M.basis.repr x i) =
        M.eigval i * M.basis.repr x i
      have hdi : d i = M.eigval i / (M.eigval i + lam) := rfl
      have hne : M.eigval i + lam ≠ 0 := (add_pos (M.eigval_pos i) hlam).ne'
      rw [hdi]
      field_simp [hne]
    have hstep :
        (M.basis.diagCLM M.eigvalLp + lam • ContinuousLinearMap.id ℝ H_K) ∘L
            (M.basis.diagCLM M.eigvalLp ∘L
              ContinuousLinearMap.posAddSmulInv (M.basis.diagCLM M.eigvalLp) lam) =
          (M.basis.diagCLM M.eigvalLp + lam • ContinuousLinearMap.id ℝ H_K) ∘L
            M.basis.diagCLM d := by
      calc
        (M.basis.diagCLM M.eigvalLp + lam • ContinuousLinearMap.id ℝ H_K) ∘L
            (M.basis.diagCLM M.eigvalLp ∘L
              ContinuousLinearMap.posAddSmulInv (M.basis.diagCLM M.eigvalLp) lam) =
            ((M.basis.diagCLM M.eigvalLp + lam • ContinuousLinearMap.id ℝ H_K) ∘L
              M.basis.diagCLM M.eigvalLp) ∘L
              ContinuousLinearMap.posAddSmulInv (M.basis.diagCLM M.eigvalLp) lam := by
          rw [ContinuousLinearMap.comp_assoc]
        _ = (M.basis.diagCLM M.eigvalLp ∘L
              (M.basis.diagCLM M.eigvalLp + lam • ContinuousLinearMap.id ℝ H_K)) ∘L
              ContinuousLinearMap.posAddSmulInv (M.basis.diagCLM M.eigvalLp) lam := by
          rw [hcomm]
        _ = M.basis.diagCLM M.eigvalLp ∘L
              ((M.basis.diagCLM M.eigvalLp + lam • ContinuousLinearMap.id ℝ H_K) ∘L
                ContinuousLinearMap.posAddSmulInv (M.basis.diagCLM M.eigvalLp) lam) := by
          rw [ContinuousLinearMap.comp_assoc]
        _ = M.basis.diagCLM M.eigvalLp := by
          rw [ContinuousLinearMap.self_comp_posAddSmulInv hpos hlam, ContinuousLinearMap.comp_id]
        _ = (M.basis.diagCLM M.eigvalLp + lam • ContinuousLinearMap.id ℝ H_K) ∘L
              M.basis.diagCLM d := hmul.symm
    have hcancel :=
      congr_arg (fun T ↦ ContinuousLinearMap.posAddSmulInv (M.basis.diagCLM M.eigvalLp) lam ∘L T)
        hstep
    simpa only [← ContinuousLinearMap.comp_assoc,
      ContinuousLinearMap.posAddSmulInv_comp_self hpos hlam,
      ContinuousLinearMap.id_comp] using hcancel
  have hd_nonneg : ∀ i : ι, 0 ≤ d i := fun i ↦
    div_nonneg (M.eigval_nonneg i) (add_pos (M.eigval_pos i) hlam).le
  have hd_summable : Summable (fun i ↦ d i) := by
    refine Summable.of_nonneg_of_le hd_nonneg (fun i ↦ ?_) (M.eigval_summable.mul_right lam⁻¹)
    change M.eigval i / (M.eigval i + lam) ≤ M.eigval i * lam⁻¹
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left
      (inv_anti₀ hlam (le_add_of_nonneg_left (M.eigval_nonneg i))) (M.eigval_nonneg i)
  exact (congr_arg ContinuousLinearMap.operatorTrace hcomp).trans
    (M.basis.operatorTrace_diagCLM_eq_tsum hd_nonneg hd_summable)

end MercerExpansion

end MercerExpansion

/-! ### Section 2: Mercer power spaces and canonical Hilbert-space identifications -/

section MercerPowerSpace

/-- The `α`-power Mercer interpolation Hilbert space `H_K^α` associated with a `MercerExpansion`,
realized via `ℓ²(ι, ℝ)` coordinates. -/
@[ext]
structure MercerPowerSpace {X ι : Type*} [MeasurableSpace X]
    {H_K : Type*} [NormedAddCommGroup H_K] [InnerProductSpace ℝ H_K] [CompleteSpace H_K]
    [RKHS ℝ H_K X ℝ] {ν : Measure X} (M : MercerExpansion H_K ν ι) (α : ℝ) where
  /-- Coordinate vector in `ℓ²(ι, ℝ)` with respect to the normalized power basis. -/
  toLp : lp (fun _ : ι ↦ ℝ) 2

namespace MercerPowerSpace

variable {X ι : Type*} [MeasurableSpace X]
variable {H_K : Type*} [NormedAddCommGroup H_K] [InnerProductSpace ℝ H_K] [CompleteSpace H_K]
  [RKHS ℝ H_K X ℝ] {ν : Measure X} {M : MercerExpansion H_K ν ι} {α : ℝ}

instance instZero : Zero (MercerPowerSpace M α) := ⟨⟨0⟩⟩

instance instAdd : Add (MercerPowerSpace M α) := ⟨fun f g ↦ ⟨f.toLp + g.toLp⟩⟩

instance instNeg : Neg (MercerPowerSpace M α) := ⟨fun f ↦ ⟨-f.toLp⟩⟩

instance instSub : Sub (MercerPowerSpace M α) := ⟨fun f g ↦ ⟨f.toLp - g.toLp⟩⟩

instance instSMul {R : Type*} [SMul R (lp (fun _ : ι ↦ ℝ) 2)] :
    SMul R (MercerPowerSpace M α) :=
  ⟨fun c f ↦ ⟨c • f.toLp⟩⟩

/-- Coordinate unfolding of `0` in `MercerPowerSpace`. -/
@[simp]
theorem toLp_zero : (0 : MercerPowerSpace M α).toLp = 0 := rfl

/-- Coordinate unfolding of addition in `MercerPowerSpace`. -/
@[simp]
theorem toLp_add (f g : MercerPowerSpace M α) : (f + g).toLp = f.toLp + g.toLp := rfl

/-- Coordinate unfolding of subtraction in `MercerPowerSpace`. -/
@[simp]
theorem toLp_sub (f g : MercerPowerSpace M α) : (f - g).toLp = f.toLp - g.toLp := rfl

/-- Coordinate unfolding of negation in `MercerPowerSpace`. -/
@[simp]
theorem toLp_neg (f : MercerPowerSpace M α) : (-f).toLp = -f.toLp := rfl

/-- Coordinate unfolding of scalar multiplication in `MercerPowerSpace`. -/
@[simp]
theorem toLp_smul {R : Type*} [SMul R (lp (fun _ : ι ↦ ℝ) 2)]
    (c : R) (f : MercerPowerSpace M α) :
    (c • f).toLp = c • f.toLp := rfl

instance instAddCommGroup : AddCommGroup (MercerPowerSpace M α) where
  add_assoc _ _ _ := MercerPowerSpace.ext (add_assoc _ _ _)
  zero_add _ := MercerPowerSpace.ext (zero_add _)
  add_zero _ := MercerPowerSpace.ext (add_zero _)
  neg_add_cancel _ := MercerPowerSpace.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := MercerPowerSpace.ext (sub_eq_add_neg _ _)
  add_comm _ _ := MercerPowerSpace.ext (add_comm _ _)
  nsmul n f := ⟨n • f.toLp⟩
  nsmul_zero _ := MercerPowerSpace.ext (zero_nsmul _)
  nsmul_succ _ _ := MercerPowerSpace.ext (succ_nsmul _ _)
  zsmul z f := ⟨z • f.toLp⟩
  zsmul_zero' _ := MercerPowerSpace.ext (zero_zsmul _)
  zsmul_succ' _ _ := MercerPowerSpace.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := MercerPowerSpace.ext (SubNegMonoid.zsmul_neg' _ _)

instance instModule : Module ℝ (MercerPowerSpace M α) where
  one_smul _ := MercerPowerSpace.ext (one_smul _ _)
  mul_smul _ _ _ := MercerPowerSpace.ext (mul_smul _ _ _)
  smul_zero _ := MercerPowerSpace.ext (smul_zero _)
  smul_add _ _ _ := MercerPowerSpace.ext (smul_add _ _ _)
  add_smul _ _ _ := MercerPowerSpace.ext (add_smul _ _ _)
  zero_smul _ := MercerPowerSpace.ext (zero_smul _ _)

instance instNormedAddCommGroup : NormedAddCommGroup (MercerPowerSpace M α) :=
  fast_instance% NormedAddCommGroup.induced (MercerPowerSpace M α) (lp (fun _ : ι ↦ ℝ) 2)
    ({ toFun := toLp, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      MercerPowerSpace M α →ₗ[ℝ] lp (fun _ : ι ↦ ℝ) 2)
    (fun _ _ h ↦ MercerPowerSpace.ext h)

instance instNormedSpace : NormedSpace ℝ (MercerPowerSpace M α) :=
  fast_instance% NormedSpace.induced ℝ (MercerPowerSpace M α) (lp (fun _ : ι ↦ ℝ) 2)
    ({ toFun := toLp, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      MercerPowerSpace M α →ₗ[ℝ] lp (fun _ : ι ↦ ℝ) 2)

instance instInnerProductSpace : InnerProductSpace ℝ (MercerPowerSpace M α) :=
  fast_instance% InnerProductSpace.induced
    ({ toFun := toLp, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      MercerPowerSpace M α →ₗ[ℝ] lp (fun _ : ι ↦ ℝ) 2)

/-- Norm equality between `f : MercerPowerSpace M α` and `f.toLp`. -/
@[simp]
theorem norm_eq_norm_toLp (f : MercerPowerSpace M α) : ‖f‖ = ‖f.toLp‖ := rfl

/-- Inner-product equality between elements of `MercerPowerSpace M α` and their `ℓ²` coordinates. -/
@[simp]
theorem inner_eq_inner_toLp (f g : MercerPowerSpace M α) : ⟪f, g⟫_ℝ = ⟪f.toLp, g.toLp⟫_ℝ := rfl

end MercerPowerSpace

end MercerPowerSpace

namespace MercerExpansion

variable {X ι : Type*} [MeasurableSpace X]
variable {H_K : Type*} [NormedAddCommGroup H_K] [InnerProductSpace ℝ H_K] [CompleteSpace H_K]
  [RKHS ℝ H_K X ℝ] {ν : Measure X}

/-- Canonical linear isometric equivalence `MercerPowerSpace M α ≃ₗᵢ[ℝ] ℓ²(ι, ℝ)`. -/
def toLpEquiv (M : MercerExpansion H_K ν ι) (α : ℝ) :
    MercerPowerSpace M α ≃ₗᵢ[ℝ] lp (fun _ : ι ↦ ℝ) 2 where
  toFun := MercerPowerSpace.toLp
  invFun := MercerPowerSpace.mk
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  norm_map' _ := rfl

/-- Definitional unfolding of `MercerExpansion.toLpEquiv`. -/
theorem toLpEquiv_def (M : MercerExpansion H_K ν ι) (α : ℝ) :
    (M.toLpEquiv α : MercerPowerSpace M α → lp (fun _ : ι ↦ ℝ) 2) = MercerPowerSpace.toLp := by
  unfold toLpEquiv
  rfl

/-- Application of `M.toLpEquiv α` returns `f.toLp`. -/
@[simp]
theorem toLpEquiv_apply (M : MercerExpansion H_K ν ι) (α : ℝ) (f : MercerPowerSpace M α) :
    M.toLpEquiv α f = f.toLp :=
  congr_fun (M.toLpEquiv_def α) f

/-- Inverse application of `M.toLpEquiv α` wraps an `ℓ²` vector into `MercerPowerSpace`. -/
@[simp]
theorem toLpEquiv_symm_apply (M : MercerExpansion H_K ν ι) (α : ℝ) (x : lp (fun _ : ι ↦ ℝ) 2) :
    (M.toLpEquiv α).symm x = ⟨x⟩ :=
  MercerPowerSpace.ext (by
    rw [← toLpEquiv_apply M α ((M.toLpEquiv α).symm x), LinearIsometryEquiv.apply_symm_apply])

end MercerExpansion

namespace MercerPowerSpace

/-- `MercerPowerSpace M α` is complete, inherited from `ℓ²(ι, ℝ)` via `toLpEquiv`. -/
instance instCompleteSpace {X ι : Type*} [MeasurableSpace X]
    {H_K : Type*} [NormedAddCommGroup H_K] [InnerProductSpace ℝ H_K] [CompleteSpace H_K]
    [RKHS ℝ H_K X ℝ] {ν : Measure X} (M : MercerExpansion H_K ν ι) (α : ℝ) :
    CompleteSpace (MercerPowerSpace M α) :=
  (M.toLpEquiv α).toIsometryEquiv.completeSpace

end MercerPowerSpace

namespace MercerExpansion

variable {X ι : Type*} [MeasurableSpace X]
variable {H_K : Type*} [NormedAddCommGroup H_K] [InnerProductSpace ℝ H_K] [CompleteSpace H_K]
  [RKHS ℝ H_K X ℝ] {ν : Measure X}

/-- Canonical orthonormal Hilbert basis of `MercerPowerSpace M α`. -/
def powerBasis (M : MercerExpansion H_K ν ι) (α : ℝ) : HilbertBasis ι ℝ (MercerPowerSpace M α) :=
  HilbertBasis.ofRepr (M.toLpEquiv α)

/-- Definitional unfolding of `MercerExpansion.powerBasis`. -/
theorem powerBasis_def (M : MercerExpansion H_K ν ι) (α : ℝ) :
    (M.powerBasis α).repr = M.toLpEquiv α := by
  unfold powerBasis
  rfl

/-- Coordinate representation in `M.powerBasis α` coincides with `f.toLp`. -/
@[simp]
theorem powerBasis_repr_apply (M : MercerExpansion H_K ν ι) (α : ℝ) (f : MercerPowerSpace M α) :
    (M.powerBasis α).repr f = f.toLp := by
  rw [powerBasis_def, toLpEquiv_apply]

/-- Coordinate form of the basis vector `(M.powerBasis α i).toLp`. -/
theorem powerBasis_toLp_apply [DecidableEq ι] (M : MercerExpansion H_K ν ι) (α : ℝ) (i j : ι) :
    (M.powerBasis α i).toLp j = if j = i then 1 else 0 := by
  rw [← powerBasis_repr_apply, HilbertBasis.repr_self, lp.single_apply]
  by_cases h : j = i
  · subst h
    simp
  · rw [ite_eq_right_iff.mpr (fun hji ↦ (h hji).elim)]
    exact Pi.single_eq_of_ne h _

/-- Canonical linear isometric equivalence between `MercerPowerSpace M 1` and `H_K`. -/
def equivBase (M : MercerExpansion H_K ν ι) : MercerPowerSpace M 1 ≃ₗᵢ[ℝ] H_K :=
  (M.toLpEquiv 1).trans M.basis.repr.symm

/-- Definitional unfolding of `MercerExpansion.equivBase`. -/
theorem equivBase_def (M : MercerExpansion H_K ν ι) :
    M.equivBase = (M.toLpEquiv 1).trans M.basis.repr.symm := by
  unfold equivBase
  rfl

/-- `M.equivBase` sends the power basis of `MercerPowerSpace M 1` to `M.basis`. -/
@[simp]
theorem equivBase_powerBasis (M : MercerExpansion H_K ν ι) (i : ι) :
    M.equivBase (M.powerBasis 1 i) = M.basis i := by
  classical
  apply M.basis.repr.injective
  rw [equivBase_def]
  change M.basis.repr (M.basis.repr.symm (M.toLpEquiv 1 (M.powerBasis 1 i))) =
    M.basis.repr (M.basis i)
  rw [LinearIsometryEquiv.apply_symm_apply, toLpEquiv_apply, ← powerBasis_repr_apply,
    HilbertBasis.repr_self, M.basis.repr_self]

/-- `M.equivBase.symm` sends `M.basis i` to `M.powerBasis 1 i`. -/
@[simp]
theorem equivBase_symm_basis (M : MercerExpansion H_K ν ι) (i : ι) :
    M.equivBase.symm (M.basis i) = M.powerBasis 1 i := by
  rw [← equivBase_powerBasis, LinearIsometryEquiv.symm_apply_apply]

/-- Canonical linear isometric equivalence `MercerPowerSpace M α ≃ₗᵢ[ℝ] MercerPowerSpace M β`. -/
def powerIso (M : MercerExpansion H_K ν ι) (α β : ℝ) :
    MercerPowerSpace M α ≃ₗᵢ[ℝ] MercerPowerSpace M β :=
  (M.toLpEquiv α).trans (M.toLpEquiv β).symm

/-- Definitional unfolding of `MercerExpansion.powerIso`. -/
theorem powerIso_def (M : MercerExpansion H_K ν ι) (α β : ℝ) :
    M.powerIso α β = (M.toLpEquiv α).trans (M.toLpEquiv β).symm := by
  unfold powerIso
  rfl

/-- Coordinate invariance under `M.powerIso α β`. -/
@[simp]
theorem powerIso_toLp (M : MercerExpansion H_K ν ι) (α β : ℝ) (f : MercerPowerSpace M α) :
    (M.powerIso α β f).toLp = f.toLp := by
  rw [powerIso_def]
  change ((M.toLpEquiv β).symm (M.toLpEquiv α f)).toLp = f.toLp
  rw [toLpEquiv_apply, toLpEquiv_symm_apply]

/-- `M.powerIso α β` identifies the canonical power bases across exponents. -/
@[simp]
theorem powerIso_powerBasis (M : MercerExpansion H_K ν ι) (α β : ℝ) (i : ι) :
    M.powerIso α β (M.powerBasis α i) = M.powerBasis β i := by
  classical
  apply MercerPowerSpace.ext
  rw [powerIso_toLp, ← powerBasis_repr_apply, ← powerBasis_repr_apply, HilbertBasis.repr_self,
    HilbertBasis.repr_self]

/-! ### Section 3: Canonical embeddings, adjoints, and covariance operators -/

/-- Canonical continuous embedding `MercerPowerSpace M β →L[ℝ] MercerPowerSpace M γ` for
`γ ≤ β`, acting diagonally on coordinates by `(M.eigval i) ^ ((β - γ) / 2)`. -/
def embedOp (M : MercerExpansion H_K ν ι) {β γ : ℝ} (hγβ : γ ≤ β) :
    MercerPowerSpace M β →L[ℝ] MercerPowerSpace M γ :=
  (M.toLpEquiv γ).symm.toLinearIsometry.toContinuousLinearMap ∘L
    lp.diagonalCLM (p := 2) (M.eigvalRpowLp (div_nonneg (sub_nonneg.mpr hγβ) zero_le_two)) ∘L
    (M.toLpEquiv β).toLinearIsometry.toContinuousLinearMap

/-- Definitional unfolding of `MercerExpansion.embedOp`. -/
theorem embedOp_def (M : MercerExpansion H_K ν ι) {β γ : ℝ} (hγβ : γ ≤ β) :
    M.embedOp hγβ =
      (M.toLpEquiv γ).symm.toLinearIsometry.toContinuousLinearMap ∘L
        lp.diagonalCLM (p := 2) (M.eigvalRpowLp (div_nonneg (sub_nonneg.mpr hγβ) zero_le_two)) ∘L
        (M.toLpEquiv β).toLinearIsometry.toContinuousLinearMap := by
  unfold embedOp
  rfl

/-- Coordinate formula for `M.embedOp hγβ`. -/
@[simp]
theorem embedOp_toLp_apply (M : MercerExpansion H_K ν ι) {β γ : ℝ} (hγβ : γ ≤ β)
    (f : MercerPowerSpace M β) (i : ι) :
    (M.embedOp hγβ f).toLp i = M.eigval i ^ ((β - γ) / 2) * f.toLp i := by
  rw [embedOp_def]
  change (((M.toLpEquiv γ).symm
    (lp.diagonalCLM (p := 2) (M.eigvalRpowLp (div_nonneg (sub_nonneg.mpr hγβ) zero_le_two))
      (M.toLpEquiv β f))).toLp i) = M.eigval i ^ ((β - γ) / 2) * f.toLp i
  rw [toLpEquiv_apply, toLpEquiv_symm_apply, lp.diagonalCLM_apply, eigvalRpowLp_apply]

/-- Action of `M.embedOp hγβ` on a power basis vector `M.powerBasis β i`. -/
theorem embedOp_apply_basis (M : MercerExpansion H_K ν ι) {β γ : ℝ} (hγβ : γ ≤ β) (i : ι) :
    M.embedOp hγβ (M.powerBasis β i) =
      M.eigval i ^ ((β - γ) / 2) • M.powerBasis γ i := by
  classical
  apply MercerPowerSpace.ext
  ext j
  rw [embedOp_toLp_apply, MercerPowerSpace.toLp_smul, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul, M.powerBasis_toLp_apply, M.powerBasis_toLp_apply]
  split_ifs with h
  · simp [h]
  · simp

/-- Coordinate formula for the Hilbert adjoint `(M.embedOp hγβ).adjoint`. -/
@[simp]
theorem embedOp_adjoint_toLp_apply (M : MercerExpansion H_K ν ι) {β γ : ℝ} (hγβ : γ ≤ β)
    (g : MercerPowerSpace M γ) (i : ι) :
    ((M.embedOp hγβ).adjoint g).toLp i = M.eigval i ^ ((β - γ) / 2) * g.toLp i := by
  classical
  have hbasis := ContinuousLinearMap.adjoint_inner_right (M.embedOp hγβ) (M.powerBasis β i) g
  have h1 : ⟪M.powerBasis β i, (M.embedOp hγβ).adjoint g⟫_ℝ =
      ((M.embedOp hγβ).adjoint g).toLp i := by
    rw [← powerBasis_repr_apply, HilbertBasis.repr_apply_apply]
  have h2 : ⟪M.embedOp hγβ (M.powerBasis β i), g⟫_ℝ =
      M.eigval i ^ ((β - γ) / 2) * g.toLp i := by
    rw [embedOp_apply_basis, inner_smul_left, starRingEnd_apply, star_trivial,
      MercerPowerSpace.inner_eq_inner_toLp, ← powerBasis_repr_apply,
      HilbertBasis.repr_self, lp.inner_single_left]
    simp
  rw [← h1, hbasis, h2]

/-- Action of `(M.embedOp hγβ).adjoint` on a power basis vector `M.powerBasis γ i`. -/
theorem embedOp_adjoint_apply_basis (M : MercerExpansion H_K ν ι) {β γ : ℝ} (hγβ : γ ≤ β) (i : ι) :
    (M.embedOp hγβ).adjoint (M.powerBasis γ i) =
      M.eigval i ^ ((β - γ) / 2) • M.powerBasis β i := by
  classical
  apply MercerPowerSpace.ext
  ext j
  rw [embedOp_adjoint_toLp_apply, MercerPowerSpace.toLp_smul, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul, M.powerBasis_toLp_apply, M.powerBasis_toLp_apply]
  split_ifs with h
  · simp [h]
  · simp

/-- Self-embedding `M.embedOp le_rfl` is the identity operator. -/
theorem embedOp_refl (M : MercerExpansion H_K ν ι) (α : ℝ) :
    M.embedOp (le_refl α) = ContinuousLinearMap.id ℝ (MercerPowerSpace M α) := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  apply MercerPowerSpace.ext
  ext i
  rw [embedOp_toLp_apply, sub_self, zero_div, Real.rpow_zero, one_mul,
    ContinuousLinearMap.id_apply]

/-- Functorial composition of canonical embeddings across nested exponents `δ ≤ γ ≤ β`. -/
theorem embedOp_comp (M : MercerExpansion H_K ν ι) {β γ δ : ℝ} (hδγ : δ ≤ γ) (hγβ : γ ≤ β) :
    M.embedOp hδγ ∘L M.embedOp hγβ = M.embedOp (hδγ.trans hγβ) := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  apply MercerPowerSpace.ext
  ext i
  rw [ContinuousLinearMap.comp_apply, embedOp_toLp_apply, embedOp_toLp_apply, embedOp_toLp_apply,
    ← mul_assoc, ← Real.rpow_add (M.eigval_pos i)]
  congr 2
  ring

/-- Functorial composition of adjoint embeddings across nested exponents `δ ≤ γ ≤ β`. -/
theorem embedOp_adjoint_comp (M : MercerExpansion H_K ν ι) {β γ δ : ℝ} (hδγ : δ ≤ γ) (hγβ : γ ≤ β) :
    (M.embedOp hγβ).adjoint ∘L (M.embedOp hδγ).adjoint = (M.embedOp (hδγ.trans hγβ)).adjoint := by
  rw [← ContinuousLinearMap.adjoint_comp, M.embedOp_comp hδγ hγβ]

/-- Covariance operator `embedOp.adjoint ∘L embedOp` on `MercerPowerSpace M β`. -/
def embedCovOp (M : MercerExpansion H_K ν ι) {β γ : ℝ} (hγβ : γ ≤ β) :
    MercerPowerSpace M β →L[ℝ] MercerPowerSpace M β :=
  (M.embedOp hγβ).adjoint ∘L M.embedOp hγβ

/-- Definitional unfolding of `MercerExpansion.embedCovOp`. -/
theorem embedCovOp_def (M : MercerExpansion H_K ν ι) {β γ : ℝ} (hγβ : γ ≤ β) :
    M.embedCovOp hγβ = (M.embedOp hγβ).adjoint ∘L M.embedOp hγβ := by
  unfold embedCovOp
  rfl

/-- Diagonalization of `M.embedCovOp hγβ` in `M.powerBasis β`. -/
theorem embedCovOp_eq_diagCLM (M : MercerExpansion H_K ν ι) {β γ : ℝ} (hγβ : γ ≤ β) :
    M.embedCovOp hγβ = (M.powerBasis β).diagCLM (M.eigvalRpowLp (sub_nonneg.mpr hγβ)) := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  apply MercerPowerSpace.ext
  ext i
  rw [embedCovOp_def, ContinuousLinearMap.comp_apply, embedOp_adjoint_toLp_apply,
    embedOp_toLp_apply, ← mul_assoc, ← Real.rpow_add (M.eigval_pos i)]
  have hexp : (β - γ) / 2 + (β - γ) / 2 = β - γ := by ring
  rw [hexp, ← M.powerBasis_repr_apply β ((M.powerBasis β).diagCLM _ f),
    HilbertBasis.diagCLM_repr_apply, M.eigvalRpowLp_apply, M.powerBasis_repr_apply]

/-- Eigenvalue equation for `M.embedCovOp hγβ` on `M.powerBasis β i`. -/
theorem embedCovOp_apply_basis (M : MercerExpansion H_K ν ι) {β γ : ℝ} (hγβ : γ ≤ β) (i : ι) :
    M.embedCovOp hγβ (M.powerBasis β i) = M.eigval i ^ (β - γ) • M.powerBasis β i := by
  rw [embedCovOp_eq_diagCLM, HilbertBasis.diagCLM_apply_basis, eigvalRpowLp_apply]

/-- Positivity of `M.embedCovOp hγβ`. -/
theorem embedCovOp_isPositive (M : MercerExpansion H_K ν ι) {β γ : ℝ} (hγβ : γ ≤ β) :
    (M.embedCovOp hγβ).IsPositive := by
  rw [embedCovOp_def]
  exact ContinuousLinearMap.isPositive_adjoint_comp_self (M.embedOp hγβ)

/-- Spectral action of `CFC.sqrt (M.embedCovOp hγβ)` on basis vectors. -/
theorem embedCovOp_sqrt_apply_basis (M : MercerExpansion H_K ν ι) {β γ : ℝ} (hγβ : γ ≤ β) (i : ι) :
    CFC.sqrt (M.embedCovOp hγβ) (M.powerBasis β i) =
      M.eigval i ^ ((β - γ) / 2) • M.powerBasis β i := by
  rw [embedCovOp_eq_diagCLM,
    HilbertBasis.cfc_sqrt_diagCLM_apply_basis _ (fun j ↦ by
      rw [eigvalRpowLp_apply]
      exact Real.rpow_nonneg (M.eigval_nonneg j) _),
    eigvalRpowLp_apply]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (M.eigval_nonneg i), mul_one_div]

/-- Identification of `(M.embedOp hγβ).adjoint ∘L M.powerIso β γ` with
`CFC.sqrt (M.embedCovOp hγβ)`. -/
theorem embedOp_adjoint_comp_powerIso (M : MercerExpansion H_K ν ι) {β γ : ℝ} (hγβ : γ ≤ β) :
    (M.embedOp hγβ).adjoint ∘L (M.powerIso β γ).toLinearIsometry.toContinuousLinearMap =
      CFC.sqrt (M.embedCovOp hγβ) := by
  have hsqrt_diag :
      CFC.sqrt (M.embedCovOp hγβ) =
        (M.powerBasis β).diagCLM
          (M.eigvalRpowLp (div_nonneg (sub_nonneg.mpr hγβ) zero_le_two)) := by
    have hpos_cov : (0 : MercerPowerSpace M β →L[ℝ] MercerPowerSpace M β) ≤ M.embedCovOp hγβ :=
      ContinuousLinearMap.nonneg_iff_isPositive.mpr (M.embedCovOp_isPositive hγβ)
    have hpos_diag :
        (0 : MercerPowerSpace M β →L[ℝ] MercerPowerSpace M β) ≤
          (M.powerBasis β).diagCLM
            (M.eigvalRpowLp (div_nonneg (sub_nonneg.mpr hγβ) zero_le_two)) := by
      rw [ContinuousLinearMap.nonneg_iff_isPositive]
      exact (M.powerBasis β).isPositive_diagCLM fun i ↦ by
        rw [eigvalRpowLp_apply]
        exact Real.rpow_nonneg (M.eigval_nonneg i) _
    refine (CFC.sqrt_eq_iff (M.embedCovOp hγβ)
      ((M.powerBasis β).diagCLM
        (M.eigvalRpowLp (div_nonneg (sub_nonneg.mpr hγβ) zero_le_two)))
      hpos_cov hpos_diag).mpr ?_
    rw [ContinuousLinearMap.mul_def, ← HilbertBasis.diagCLM_mul, M.embedCovOp_eq_diagCLM]
    congr 1
    ext i
    rw [lp.infty_coeFn_mul, Pi.mul_apply, eigvalRpowLp_apply, eigvalRpowLp_apply,
      ← Real.rpow_add (M.eigval_pos i)]
    congr 1
    ring
  rw [hsqrt_diag]
  refine ContinuousLinearMap.ext fun f ↦ ?_
  apply MercerPowerSpace.ext
  ext i
  rw [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry,
    embedOp_adjoint_toLp_apply, powerIso_toLp,
    ← M.powerBasis_repr_apply β ((M.powerBasis β).diagCLM _ f),
    HilbertBasis.diagCLM_repr_apply, eigvalRpowLp_apply, M.powerBasis_repr_apply]

/-- Canonical embedding `H_K →L[ℝ] MercerPowerSpace M γ` from the base RKHS `H_K` for `γ ≤ 1`. -/
def embedFromBase (M : MercerExpansion H_K ν ι) {γ : ℝ} (hγ1 : γ ≤ 1) :
    H_K →L[ℝ] MercerPowerSpace M γ :=
  M.embedOp hγ1 ∘L M.equivBase.symm.toLinearIsometry.toContinuousLinearMap

/-- Definitional unfolding of `MercerExpansion.embedFromBase`. -/
theorem embedFromBase_def (M : MercerExpansion H_K ν ι) {γ : ℝ} (hγ1 : γ ≤ 1) :
    M.embedFromBase hγ1 =
      M.embedOp hγ1 ∘L M.equivBase.symm.toLinearIsometry.toContinuousLinearMap := by
  unfold embedFromBase
  rfl

/-- Action of `M.embedFromBase hγ1` on a base Mercer vector `M.basis i`. -/
theorem embedFromBase_apply_basis (M : MercerExpansion H_K ν ι) {γ : ℝ} (hγ1 : γ ≤ 1) (i : ι) :
    M.embedFromBase hγ1 (M.basis i) = M.eigval i ^ ((1 - γ) / 2) • M.powerBasis γ i := by
  rw [embedFromBase_def, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    M.equivBase_symm_basis, M.embedOp_apply_basis]

/-- Action of `(M.embedFromBase hγ1).adjoint` on `M.powerBasis γ i`. -/
theorem embedFromBase_adjoint_apply_basis (M : MercerExpansion H_K ν ι) {γ : ℝ} (hγ1 : γ ≤ 1)
    (i : ι) :
    (M.embedFromBase hγ1).adjoint (M.powerBasis γ i) =
      M.eigval i ^ ((1 - γ) / 2) • M.basis i := by
  have hadj_iso :
      M.equivBase.symm.toLinearIsometry.toContinuousLinearMap.adjoint =
        M.equivBase.toLinearIsometry.toContinuousLinearMap := by
    refine ContinuousLinearMap.ext fun f ↦ ?_
    refine ext_inner_left ℝ fun g ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometryEquiv.coe_toLinearIsometry,
      ← M.equivBase.inner_map_map (M.equivBase.symm g) f, LinearIsometryEquiv.apply_symm_apply]
  rw [embedFromBase_def, ContinuousLinearMap.adjoint_comp, hadj_iso,
    ContinuousLinearMap.comp_apply, M.embedOp_adjoint_apply_basis,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    map_smul, M.equivBase_powerBasis]

/-- Action of `(M.embedFromBase hγ1).adjoint ∘L M.embedFromBase hγ1` on `M.basis i`. -/
theorem embedFromBase_adjoint_comp_embedFromBase_apply_basis (M : MercerExpansion H_K ν ι)
    {γ : ℝ} (hγ1 : γ ≤ 1) (i : ι) :
    ((M.embedFromBase hγ1).adjoint ∘L M.embedFromBase hγ1) (M.basis i) =
      M.eigval i ^ (1 - γ) • M.basis i := by
  rw [ContinuousLinearMap.comp_apply, M.embedFromBase_apply_basis, map_smul,
    M.embedFromBase_adjoint_apply_basis, smul_smul, ← Real.rpow_add (M.eigval_pos i)]
  congr 2
  ring

end MercerExpansion

/-! ### Section 4: Sobolev operator norms -/

section SobolevNorms

variable {X ι : Type*} [MeasurableSpace X]
variable {H_K : Type*} [NormedAddCommGroup H_K] [InnerProductSpace ℝ H_K] [CompleteSpace H_K]
  [RKHS ℝ H_K X ℝ] {ν : Measure X}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Real Sobolev operator norm `‖T ∘L (M.embedOp hγβ).adjoint‖` for `T : H_K^β →L[ℝ] E`. -/
def sobolevOpNorm (M : MercerExpansion H_K ν ι) {β γ : ℝ} (hγβ : γ ≤ β)
    (T : MercerPowerSpace M β →L[ℝ] E) : ℝ :=
  ‖T ∘L (M.embedOp hγβ).adjoint‖

/-- Definitional unfolding of `RKHS.sobolevOpNorm`. -/
theorem sobolevOpNorm_def (M : MercerExpansion H_K ν ι) {β γ : ℝ} (hγβ : γ ≤ β)
    (T : MercerPowerSpace M β →L[ℝ] E) :
    sobolevOpNorm M hγβ T = ‖T ∘L (M.embedOp hγβ).adjoint‖ := by
  unfold sobolevOpNorm
  rfl

/-- Nonnegativity of `RKHS.sobolevOpNorm`. -/
theorem sobolevOpNorm_nonneg (M : MercerExpansion H_K ν ι) {β γ : ℝ} (hγβ : γ ≤ β)
    (T : MercerPowerSpace M β →L[ℝ] E) :
    0 ≤ sobolevOpNorm M hγβ T := by
  rw [sobolevOpNorm_def]
  exact norm_nonneg _

/-- Spectral covariance expression `‖T ∘L CFC.sqrt (M.embedCovOp hγβ)‖` for `sobolevOpNorm`. -/
theorem sobolevOpNorm_eq_norm_comp_sqrt (M : MercerExpansion H_K ν ι) {β γ : ℝ} (hγβ : γ ≤ β)
    (T : MercerPowerSpace M β →L[ℝ] E) :
    sobolevOpNorm M hγβ T = ‖T ∘L CFC.sqrt (M.embedCovOp hγβ)‖ := by
  rw [sobolevOpNorm_def, ← M.embedOp_adjoint_comp_powerIso hγβ,
    ← ContinuousLinearMap.comp_assoc]
  exact (ContinuousLinearMap.opNorm_comp_linearIsometryEquiv
    (T ∘L (M.embedOp hγβ).adjoint) (M.powerIso β γ)).symm

/-- Extended nonnegative Sobolev operator norm on linear maps `T : H_K^β →ₗ[ℝ] E`. -/
def sobolevENorm (M : MercerExpansion H_K ν ι) {β γ : ℝ} (hγβ : γ ≤ β)
    (T : MercerPowerSpace M β →ₗ[ℝ] E) : ℝ≥0∞ :=
  ⨆ (f : MercerPowerSpace M γ) (_ : ‖f‖ ≤ 1), ‖T ((M.embedOp hγβ).adjoint f)‖ₑ

/-- Definitional unfolding of `RKHS.sobolevENorm`. -/
theorem sobolevENorm_def (M : MercerExpansion H_K ν ι) {β γ : ℝ} (hγβ : γ ≤ β)
    (T : MercerPowerSpace M β →ₗ[ℝ] E) :
    sobolevENorm M hγβ T =
      ⨆ (f : MercerPowerSpace M γ) (_ : ‖f‖ ≤ 1), ‖T ((M.embedOp hγβ).adjoint f)‖ₑ := by
  unfold sobolevENorm
  rfl

/-- Equivalent `H_K^β`-unit-ball supremum using `CFC.sqrt (M.embedCovOp hγβ)`. -/
theorem sobolevENorm_eq_comp_sqrt (M : MercerExpansion H_K ν ι) {β γ : ℝ} (hγβ : γ ≤ β)
    (T : MercerPowerSpace M β →ₗ[ℝ] E) :
    sobolevENorm M hγβ T =
      ⨆ (f : MercerPowerSpace M β) (_ : ‖f‖ ≤ 1), ‖T (CFC.sqrt (M.embedCovOp hγβ) f)‖ₑ := by
  rw [sobolevENorm_def]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun g hg ↦ ?_
    let f : MercerPowerSpace M β := (M.powerIso β γ).symm g
    have hf : ‖f‖ ≤ 1 := by simpa [f] using hg
    refine le_iSup₂_of_le f hf ?_
    have heq : CFC.sqrt (M.embedCovOp hγβ) f = (M.embedOp hγβ).adjoint g := by
      rw [← M.embedOp_adjoint_comp_powerIso hγβ, ContinuousLinearMap.comp_apply,
        LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
      simp [f]
    rw [heq]
  · refine iSup₂_le fun f hf ↦ ?_
    let g : MercerPowerSpace M γ := M.powerIso β γ f
    have hg : ‖g‖ ≤ 1 := by simpa [g] using hf
    refine le_iSup₂_of_le g hg ?_
    have heq : (M.embedOp hγβ).adjoint g = CFC.sqrt (M.embedCovOp hγβ) f := by
      rw [← M.embedOp_adjoint_comp_powerIso hγβ, ContinuousLinearMap.comp_apply,
        LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
    rw [heq]

/-- For a continuous linear map `T : H_K^β →L[ℝ] E`, `sobolevENorm M hγβ T.toLinearMap` equals
`ENNReal.ofReal (sobolevOpNorm M hγβ T)`. -/
theorem sobolevENorm_toLinearMap_eq_ofReal_sobolevOpNorm (M : MercerExpansion H_K ν ι)
    {β γ : ℝ} (hγβ : γ ≤ β) (T : MercerPowerSpace M β →L[ℝ] E) :
    sobolevENorm M hγβ T.toLinearMap = ENNReal.ofReal (sobolevOpNorm M hγβ T) := by
  rw [sobolevENorm_def, sobolevOpNorm_def]
  let S : MercerPowerSpace M γ →L[ℝ] E := T ∘L (M.embedOp hγβ).adjoint
  have hS_apply (f : MercerPowerSpace M γ) :
      T.toLinearMap ((M.embedOp hγβ).adjoint f) = S f := rfl
  simp_rw [hS_apply]
  have hle_sup : (⨆ (f : MercerPowerSpace M γ) (_ : ‖f‖ ≤ 1), ‖S f‖ₑ) ≤ ENNReal.ofReal ‖S‖ := by
    refine iSup₂_le fun f hf ↦ ?_
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal
      ((ContinuousLinearMap.le_opNorm S f).trans (mul_le_of_le_one_right (norm_nonneg S) hf))
  have hne_top : (⨆ (f : MercerPowerSpace M γ) (_ : ‖f‖ ≤ 1), ‖S f‖ₑ) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle_sup
  refine le_antisymm hle_sup ?_
  rw [ENNReal.ofReal_le_iff_le_toReal hne_top]
  refine ContinuousLinearMap.opNorm_le_bound S ENNReal.toReal_nonneg fun f ↦ ?_
  by_cases hf0 : f = 0
  · simp [hf0]
  · have hfn : 0 < ‖f‖ := norm_pos_iff.mpr hf0
    have hunit : ‖‖f‖⁻¹ • f‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hfn.le), inv_mul_cancel₀ hfn.ne']
    have hle : ‖S (‖f‖⁻¹ • f)‖ₑ ≤
        ⨆ (g : MercerPowerSpace M γ) (_ : ‖g‖ ≤ 1), ‖S g‖ₑ :=
      le_iSup₂_of_le (‖f‖⁻¹ • f) hunit le_rfl
    have hreal : ‖S (‖f‖⁻¹ • f)‖ ≤
        (⨆ (g : MercerPowerSpace M γ) (_ : ‖g‖ ≤ 1), ‖S g‖ₑ).toReal := by
      rw [← ENNReal.toReal_ofReal (norm_nonneg (S (‖f‖⁻¹ • f))), ofReal_norm]
      exact ENNReal.toReal_mono hne_top hle
    rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hfn.le),
      inv_mul_le_iff₀ hfn] at hreal
    simpa only [mul_comm] using hreal

/-- Real Sobolev operator norm for `T : H_K →L[ℝ] E` relative to the base embedding `H_K → H_K^γ`
(`γ ≤ 1`). -/
def sobolevOpNormOne (M : MercerExpansion H_K ν ι) {γ : ℝ} (hγ1 : γ ≤ 1) (T : H_K →L[ℝ] E) : ℝ :=
  ‖T ∘L (M.embedFromBase hγ1).adjoint‖

/-- Definitional unfolding of `RKHS.sobolevOpNormOne`. -/
theorem sobolevOpNormOne_def (M : MercerExpansion H_K ν ι) {γ : ℝ} (hγ1 : γ ≤ 1) (T : H_K →L[ℝ] E) :
    sobolevOpNormOne M hγ1 T = ‖T ∘L (M.embedFromBase hγ1).adjoint‖ := by
  unfold sobolevOpNormOne
  rfl

/-- Reduction of `RKHS.sobolevOpNormOne` to `RKHS.sobolevOpNorm` via `M.equivBase`. -/
theorem sobolevOpNormOne_eq_sobolevOpNorm (M : MercerExpansion H_K ν ι) {γ : ℝ} (hγ1 : γ ≤ 1)
    (T : H_K →L[ℝ] E) :
    sobolevOpNormOne M hγ1 T =
      sobolevOpNorm M hγ1 (T ∘L M.equivBase.toLinearIsometry.toContinuousLinearMap) := by
  have hadj_iso :
      M.equivBase.symm.toLinearIsometry.toContinuousLinearMap.adjoint =
        M.equivBase.toLinearIsometry.toContinuousLinearMap := by
    refine ContinuousLinearMap.ext fun f ↦ ?_
    refine ext_inner_left ℝ fun g ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometryEquiv.coe_toLinearIsometry,
      ← M.equivBase.inner_map_map (M.equivBase.symm g) f, LinearIsometryEquiv.apply_symm_apply]
  rw [sobolevOpNormOne_def, sobolevOpNorm_def, M.embedFromBase_def,
    ContinuousLinearMap.adjoint_comp, hadj_iso, ContinuousLinearMap.comp_assoc]

end SobolevNorms

/-! ### Section 5: Non-vacuity witness -/

section NonVacuity

private lemma finTwoEquiv_apply_single (j i : Fin 2) :
    (EuclideanSpace.equiv (Fin 2) ℝ (EuclideanSpace.single j (1 : ℝ))) i =
      if i = j then (1 : ℝ) else 0 := by
  fin_cases j <;> fin_cases i <;> rfl

/-- Concrete non-vacuity witness for `RKHS.MercerExpansion`, `RKHS.MercerPowerSpace`,
`RKHS.sobolevOpNorm`, and `RKHS.MercerExpansion.effectiveDimension` on `EuclideanSpace ℝ (Fin 2)`
equipped with a weighted atomic measure on `Fin 2`. -/
theorem exists_mercerExpansion_witness :
    ∃ (_ : RKHS ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2) ℝ) (ν : Measure (Fin 2))
      (M : MercerExpansion (EuclideanSpace ℝ (Fin 2)) ν (Fin 2)),
      M.eigval 0 = 1 ∧
      M.eigval 1 = (1 / 2 : ℝ) ∧
      M.effectiveDimension 1 = (5 / 6 : ℝ) ∧
      ∀ {β γ : ℝ} (hγβ : γ ≤ β),
        sobolevOpNorm M hγβ (ContinuousLinearMap.id ℝ (MercerPowerSpace M β)) =
          1 := by
  let e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] (Fin 2 → ℝ) := EuclideanSpace.equiv (Fin 2) ℝ
  let inst : RKHS ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2) ℝ :=
    { coeCLM := e.toContinuousLinearMap
      coeCLM_injective := e.injective }
  let ν : Measure (Fin 2) := Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1
  have hfin : IsFiniteMeasure ν := ⟨by
    simp only [ν, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
    norm_num⟩
  let lam : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else (1 / 2 : ℝ)
  have hlam_pos : ∀ i : Fin 2, 0 < lam i := fun i ↦ by
    fin_cases i <;> norm_num [lam]
  let ψ : Fin 2 → Fin 2 → ℝ := fun i j ↦ if j = i then (Real.sqrt (lam i))⁻¹ else 0
  have hψ_memLp : ∀ i : Fin 2, MeasureTheory.MemLp (ψ i) 2 ν :=
    fun i ↦ MeasureTheory.MemLp.of_discrete
  have hψ_orth : Orthonormal ℝ (fun i : Fin 2 ↦ (hψ_memLp i).toLp (ψ i)) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [L2.inner_def]
    have hcongr :
        (fun x : Fin 2 ↦ ⟪(hψ_memLp i).toLp (ψ i) x,
          (hψ_memLp j).toLp (ψ j) x⟫_ℝ) =ᵐ[ν]
        (fun x : Fin 2 ↦ ψ i x * ψ j x) := by
      filter_upwards [(hψ_memLp i).coeFn_toLp,
        (hψ_memLp j).coeFn_toLp] with x hxi hxj
      rw [hxi, hxj, RCLike.inner_apply, RCLike.conj_to_real, mul_comm]
    have hfin1 : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : Fin 2)) := ⟨by
      simp only [smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _),
        mul_one]
      norm_num⟩
    have hi1 : Integrable (fun x : Fin 2 ↦ ψ i x * ψ j x) (Measure.dirac 0) :=
      .of_finite
    have hi2 : Integrable (fun x : Fin 2 ↦ ψ i x * ψ j x)
        ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : Fin 2)) :=
      .of_finite
    rw [integral_congr_ae hcongr, integral_add_measure hi1 hi2]
    simp only [integral_smul_measure, integral_dirac, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp [lam, ψ]
  let b : HilbertBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toHilbertBasis
  have hb_apply : ∀ i j : Fin 2, b i j = Real.sqrt (lam i) * ψ i j := by
    intro i j
    change (e (b i)) j = Real.sqrt (lam i) * ψ i j
    have hb_coe : ∀ k : Fin 2, b k = EuclideanSpace.single k (1 : ℝ) := fun k ↦ by
      rw [OrthonormalBasis.coe_toHilbertBasis, EuclideanSpace.basisFun_apply]
    rw [hb_coe]
    fin_cases i <;> fin_cases j
    · change (EuclideanSpace.equiv (Fin 2) ℝ (EuclideanSpace.single 0 (1 : ℝ))) 0 =
        Real.sqrt (lam 0) * ψ 0 0
      rw [finTwoEquiv_apply_single]
      simp [lam, ψ]
    · change (EuclideanSpace.equiv (Fin 2) ℝ (EuclideanSpace.single 0 (1 : ℝ))) 1 =
        Real.sqrt (lam 0) * ψ 0 1
      rw [finTwoEquiv_apply_single]
      simp [ψ]
    · change (EuclideanSpace.equiv (Fin 2) ℝ (EuclideanSpace.single 1 (1 : ℝ))) 0 =
        Real.sqrt (lam 1) * ψ 1 0
      rw [finTwoEquiv_apply_single]
      simp [ψ]
    · change (EuclideanSpace.equiv (Fin 2) ℝ (EuclideanSpace.single 1 (1 : ℝ))) 1 =
        Real.sqrt (lam 1) * ψ 1 1
      rw [finTwoEquiv_apply_single]
      simp only [↓reduceIte, ψ]
      exact (mul_inv_cancel₀ (Real.sqrt_pos.mpr (hlam_pos 1)).ne').symm
  let M : MercerExpansion (EuclideanSpace ℝ (Fin 2)) ν (Fin 2) :=
    { eigval := lam
      eigval_pos := hlam_pos
      eigval_summable := Summable.of_finite
      eigfun := ψ
      eigfun_memLp := hψ_memLp
      eigfun_orthonormal := hψ_orth
      basis := b
      basis_apply := hb_apply }
  refine ⟨inst, ν, M, rfl, rfl, ?_, ?_⟩
  · have hInt : Integrable (fun x : Fin 2 ↦
        InnerProductSpace.rankOne ℝ (featureMap (EuclideanSpace ℝ (Fin 2)) x)
          (featureMap (EuclideanSpace ℝ (Fin 2)) x)) ν :=
      .of_finite
    rw [M.effectiveDimension_eq_tsum hInt zero_lt_one, tsum_fintype, Fin.sum_univ_two]
    change lam 0 / (lam 0 + 1) + lam 1 / (lam 1 + 1) = 5 / 6
    norm_num [lam]
  · intro β γ hγβ
    rw [sobolevOpNorm_def, ContinuousLinearMap.id_comp]
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun g ↦ ?_
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
      have hsq1 : ‖(M.embedOp hγβ).adjoint g‖ ^ 2 =
          ∑ i : Fin 2, ‖((M.embedOp hγβ).adjoint g).toLp i‖ ^ 2 := by
        have hs := ((M.powerBasis β).hasSum_inner_mul_inner
          ((M.embedOp hγβ).adjoint g) ((M.embedOp hγβ).adjoint g)).tsum_eq.symm
        rw [real_inner_self_eq_norm_sq, tsum_fintype] at hs
        refine hs.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
        have hi : ⟪(M.powerBasis β) i, (M.embedOp hγβ).adjoint g⟫_ℝ =
            ((M.embedOp hγβ).adjoint g).toLp i := by
          rw [← HilbertBasis.repr_apply_apply, MercerExpansion.powerBasis_repr_apply]
        rw [← hi, real_inner_comm ((M.embedOp hγβ).adjoint g) ((M.powerBasis β) i),
          Real.norm_eq_abs, sq_abs, sq]
      have hsq2 : ‖g‖ ^ 2 = ∑ i : Fin 2, ‖g.toLp i‖ ^ 2 := by
        have hs := ((M.powerBasis γ).hasSum_inner_mul_inner g g).tsum_eq.symm
        rw [real_inner_self_eq_norm_sq, tsum_fintype] at hs
        refine hs.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
        have hi : ⟪(M.powerBasis γ) i, g⟫_ℝ = g.toLp i := by
          rw [← HilbertBasis.repr_apply_apply, MercerExpansion.powerBasis_repr_apply]
        rw [← hi, real_inner_comm g ((M.powerBasis γ) i), Real.norm_eq_abs, sq_abs, sq]
      rw [hsq1, hsq2]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [MercerExpansion.embedOp_adjoint_toLp_apply, norm_mul,
        Real.norm_of_nonneg (Real.rpow_nonneg (M.eigval_nonneg i) _), mul_pow]
      have hle1 : M.eigval i ≤ 1 := by
        fin_cases i <;> norm_num [M, lam]
      have hrpow : M.eigval i ^ ((β - γ) / 2) ≤ 1 :=
        Real.rpow_le_one (M.eigval_nonneg i) hle1 (div_nonneg (sub_nonneg.mpr hγβ) zero_le_two)
      have hrpow_sq : (M.eigval i ^ ((β - γ) / 2)) ^ 2 ≤ 1 := by
        nlinarith [Real.rpow_nonneg (M.eigval_nonneg i) ((β - γ) / 2)]
      exact mul_le_of_le_one_left (sq_nonneg _) hrpow_sq
    · have hunit : ‖M.powerBasis γ 0‖ = 1 := (M.powerBasis γ).orthonormal.1 0
      have hle := ContinuousLinearMap.unit_le_opNorm (M.embedOp hγβ).adjoint
        (M.powerBasis γ 0) hunit.le
      rw [M.embedOp_adjoint_apply_basis, norm_smul, (M.powerBasis β).orthonormal.1 0, mul_one]
        at hle
      have hlam0 : M.eigval 0 = 1 := rfl
      rw [hlam0, Real.one_rpow, norm_one] at hle
      exact hle

end NonVacuity

end RKHS
