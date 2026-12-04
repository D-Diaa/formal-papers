module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic

import Mathlib.Analysis.PSeries
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Isometry
import TauCeti.Analysis.InnerProductSpace.Projection.Completeness
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.MeasureTheory.Function.Lp.Multiplication

/-!
# Two-Subspace Orthogonal-Projection Slepian Concentration Operators

For subspaces $U, V \le H$ of a complex inner-product space admitting orthogonal projections
$P_U, P_V \in \mathcal{B}(H)$, this module develops the operator algebra, spectral decomposition,
Hilbert–Schmidt trace formula, and hypothesis-sharpness counterexamples for the Slepian
concentration sandwich operators $A = P_U P_V P_U$ and $B = P_V P_U P_V$:

1. Positivity $0 \le A \le 1$, contraction $\|A\| \le 1$, self-adjointness, $(P_V P_U)^*(P_V P_U)
   = A$, intertwining, $\ker(A|_U) = U \cap V^\perp$, the $\mu > 0$ eigenspace isometry
   $u \mapsto \mu^{-1/2} P_V u$, and the finite orthogonal residual identity.
2. Under compactness of $P_V P_U$: paired singular Hilbert bases on $(U \cap V^\perp)^\perp \cap U$
   and $(V \cap U^\perp)^\perp \cap V$, the sharp `iff` criterion for $\mathbb{N}$-indexed paired
   orthonormal eigenbases of $U$ and $V$ sharing $(\lambda_n)_{n \in \mathbb{N}}$, and the trace
   formula $\sum_i \lambda_i = \|P_V P_U\|_{\mathrm{HS}}^2$.
3. standard Lean axioms sharpness counterexamples on $L^2([0, 1]) \oplus_2 L^2([0, 1])$ (empty point
   spectrum
   without compactness) and $\ell^2(\mathbb{N}, \mathbb{C})$ (mismatched defect kernels).

## Main declarations

- `Submodule.slepianOp`, `Submodule.slepianRestrict`, `Submodule.slepianEigenspace`,
  `Submodule.slepianEigenspaceEquiv`.
- `Submodule.isPositive_slepianOp`, `Submodule.slepianOp_nonneg`, `Submodule.slepianOp_le_one`,
  `Submodule.norm_slepianOp_le_one`, `Submodule.isSelfAdjoint_slepianOp`,
  `Submodule.adjoint_starProjection_comp_self_eq_slepianOp`,
  `Submodule.starProjection_comp_slepianOp_eq`, `Submodule.slepianOp_eq_zero_iff_of_mem`,
  `Submodule.map_subtype_ker_slepianRestrict`.
- `InnerProductSpace.norm_sub_sum_smul_sq_eq_of_pairwise_inner_eq_zero`,
  `InnerProductSpace.le_norm_sub_sum_smul_sq_of_pairwise_inner_eq_zero`,
  `InnerProductSpace.norm_sub_sum_proj_smul_sq_eq_of_pairwise_inner_eq_zero`.
- `Submodule.exists_hilbertBasis_singularPair_of_isCompactOperator`,
  `Submodule.exists_nat_hilbertBasis_slepianOp_iff`,
  `Submodule.hilbertSchmidtEnergy_starProjection_comp_eq_tsum`,
  `Submodule.summable_and_tsum_eq_sq_hilbertSchmidtNorm_of_slepianOp`,
  `Submodule.summable_and_tsum_eq_sq_hilbertSchmidtNorm_of_subtypeL`.
- `Submodule.exists_unitIcc_prod_slepianOp_no_eigenvector`,
  `Submodule.exists_lp_compact_slepianOp_mismatched_ker_no_nat_basis`.
-/

public section
noncomputable section

open scoped ENNReal InnerProductSpace ComplexConjugate

namespace Submodule

/-! ### Definition and basic operator algebra of `slepianOp` -/

section Helpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem inner_starProjection_right_self (V : Submodule ℂ H) [V.HasOrthogonalProjection]
    (u : H) : ⟪u, V.starProjection u⟫_ℂ = ⟪V.starProjection u, V.starProjection u⟫_ℂ := by
  have h := inner_starProjection_left_eq_right V u (V.starProjection u)
  rwa [starProjection_eq_self_iff.2 (V.starProjection_apply_mem u), eq_comm] at h

private theorem re_inner_ofReal_smul_self (μ : ℝ) (x : H) :
    (⟪x, (μ : ℂ) • x⟫_ℂ).re = μ * ‖x‖ ^ 2 := by
  rw [inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]

end Helpers

section BasicAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (U V : Submodule ℂ H) [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]

/-- The Slepian concentration sandwich operator $A_{U,V} = P_U P_V P_U$. -/
def slepianOp : H →L[ℂ] H := U.starProjection.comp (V.starProjection.comp U.starProjection)

/-- Definitional unfolding of `Submodule.slepianOp`. -/
theorem slepianOp_def :
    U.slepianOp V = U.starProjection.comp (V.starProjection.comp U.starProjection) := (rfl)

@[simp, grind =]
theorem slepianOp_apply (x : H) :
    U.slepianOp V x = U.starProjection (V.starProjection (U.starProjection x)) := (rfl)

/-- Every value of `U.slepianOp V` belongs to `U`. -/
theorem slepianOp_apply_mem (x : H) : U.slepianOp V x ∈ U := U.starProjection_apply_mem _

/-- The linear range of `U.slepianOp V` is contained in `U`. -/
theorem range_slepianOp_le : LinearMap.range (U.slepianOp V : H →ₗ[ℂ] H) ≤ U := by
  rintro _ ⟨x, rfl⟩; exact U.slepianOp_apply_mem V x

/-- On vectors in `U`, `U.slepianOp V` simplifies to $P_U P_V u$. -/
theorem slepianOp_apply_of_mem {u : H} (hu : u ∈ U) :
    U.slepianOp V u = U.starProjection (V.starProjection u) := by
  rw [slepianOp_apply, starProjection_eq_self_iff.2 hu]

/-- `U.slepianOp V` annihilates every vector in `Uᗮ`. -/
theorem slepianOp_eq_zero_of_mem_orthogonal {x : H} (hx : x ∈ Uᗮ) : U.slepianOp V x = 0 := by
  rw [slepianOp_apply, U.starProjection_apply_eq_zero_iff.2 hx, map_zero, map_zero]

@[simp, grind =]
theorem slepianOp_comp_starProjection : (U.slepianOp V).comp U.starProjection = U.slepianOp V := by
  ext x; simp [starProjection_eq_self_iff.2 (U.starProjection_apply_mem x)]

@[simp, grind =]
theorem starProjection_comp_slepianOp : U.starProjection.comp (U.slepianOp V) = U.slepianOp V := by
  ext x; simp [starProjection_eq_self_iff.2 (U.starProjection_apply_mem _)]

/-- Quadratic-form identity $\langle x, A x \rangle = \|P_V P_U x\|^2$ in $\mathbb{C}$. -/
theorem inner_slepianOp_self (x : H) :
    ⟪x, U.slepianOp V x⟫_ℂ = ((‖V.starProjection (U.starProjection x)‖ ^ 2 : ℝ) : ℂ) := by
  rw [slepianOp_apply, ← inner_starProjection_left_eq_right U,
    inner_starProjection_right_self V, inner_self_eq_norm_sq_to_K]; norm_cast

/-- Real-part quadratic-form identity $\mathrm{Re}\langle x, A x \rangle = \|P_V P_U x\|^2$. -/
theorem re_inner_slepianOp_self (x : H) :
    (⟪x, U.slepianOp V x⟫_ℂ).re = ‖V.starProjection (U.starProjection x)‖ ^ 2 := by
  rw [inner_slepianOp_self, Complex.ofReal_re]

/-- `U.slepianOp V` is symmetric as a linear endomorphism. -/
theorem isSymmetric_slepianOp : (U.slepianOp V).IsSymmetric := fun x y ↦
  (inner_starProjection_left_eq_right U _ y).trans <|
    (inner_starProjection_left_eq_right V _ _).trans (inner_starProjection_left_eq_right U x _)

/-- `U.slepianOp V` is a positive continuous linear operator. -/
theorem isPositive_slepianOp : (U.slepianOp V).IsPositive := by
  refine ContinuousLinearMap.isPositive_def.2 ⟨U.isSymmetric_slepianOp V, fun x ↦ ?_⟩
  have hsymm : ⟪U.slepianOp V x, x⟫_ℂ = ⟪x, U.slepianOp V x⟫_ℂ := U.isSymmetric_slepianOp V x x
  rw [ContinuousLinearMap.reApplyInnerSelf_apply]
  change 0 ≤ RCLike.re ⟪U.slepianOp V x, x⟫_ℂ
  rw [hsymm, RCLike.re_eq_complex_re, re_inner_slepianOp_self]; positivity

/-- Loewner nonnegativity $0 \le P_U P_V P_U$. -/
theorem slepianOp_nonneg : 0 ≤ U.slepianOp V :=
  ContinuousLinearMap.nonneg_iff_isPositive.2 (U.isPositive_slepianOp V)

/-- Quadratic upper bound $\mathrm{Re}\langle x, A x \rangle \le \|x\|^2$. -/
theorem re_inner_slepianOp_le_sq_norm (x : H) : (⟪x, U.slepianOp V x⟫_ℂ).re ≤ ‖x‖ ^ 2 := by
  rw [re_inner_slepianOp_self]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((V.norm_starProjection_apply_le _).trans (U.norm_starProjection_apply_le x)) 2

/-- Loewner upper bound $P_U P_V P_U \le 1$. -/
theorem slepianOp_le_one : U.slepianOp V ≤ 1 := by
  rw [ContinuousLinearMap.le_def]
  refine ContinuousLinearMap.isPositive_def.2 ⟨LinearMap.IsSymmetric.sub .id
    (U.isSymmetric_slepianOp V), fun x ↦ ?_⟩
  have hsymm : ⟪U.slepianOp V x, x⟫_ℂ = ⟪x, U.slepianOp V x⟫_ℂ := U.isSymmetric_slepianOp V x x
  rw [ContinuousLinearMap.reApplyInnerSelf_apply]
  change 0 ≤ RCLike.re ⟪x - U.slepianOp V x, x⟫_ℂ
  rw [inner_sub_left, hsymm, map_sub, inner_self_eq_norm_sq, RCLike.re_eq_complex_re]
  exact sub_nonneg.2 (U.re_inner_slepianOp_le_sq_norm V x)

/-- Operator-norm contraction bound $\|P_U P_V P_U\| \le 1$. -/
theorem norm_slepianOp_le_one : ‖U.slepianOp V‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul, slepianOp_apply]
    exact (U.norm_starProjection_apply_le _).trans
      ((V.norm_starProjection_apply_le _).trans (U.norm_starProjection_apply_le x))

/-- Ambient intertwining identity $P_V A_{U,V} = A_{V,U} P_V P_U$. -/
theorem starProjection_comp_slepianOp_eq :
    V.starProjection.comp (U.slepianOp V) =
      (V.slepianOp U).comp (V.starProjection.comp U.starProjection) := by
  ext x; simp [slepianOp_apply, starProjection_eq_self_iff.2 (V.starProjection_apply_mem _)]

/-- On vectors $u \in U$, $P_V(A_{U,V} u) = A_{V,U}(P_V u)$. -/
theorem starProjection_slepianOp_apply_of_mem {u : H} (hu : u ∈ U) :
    V.starProjection (U.slepianOp V u) = V.slepianOp U (V.starProjection u) := by
  simpa [ContinuousLinearMap.comp_apply, starProjection_eq_self_iff.2 hu] using
    DFunLike.congr_fun (U.starProjection_comp_slepianOp_eq V) u

/-- Restricted intertwining $(P_V \circ A_{U,V})|_U = (A_{V,U} \circ P_V)|_U$. -/
theorem starProjection_comp_slepianOp_comp_subtypeL :
    (V.starProjection.comp (U.slepianOp V)).comp U.subtypeL =
      ((V.slepianOp U).comp V.starProjection).comp U.subtypeL := by
  ext u; exact U.starProjection_slepianOp_apply_of_mem V u.2

/-- Ambient kernel characterization: $A_{U,V} x = 0 \iff P_U x \in V^\perp$. -/
theorem slepianOp_eq_zero_iff {x : H} : U.slepianOp V x = 0 ↔ U.starProjection x ∈ Vᗮ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by
    rw [slepianOp_apply, V.starProjection_apply_eq_zero_iff.2 h, map_zero]⟩
  have hre := (U.re_inner_slepianOp_self V x).symm
  rw [h, inner_zero_right, Complex.zero_re, sq_eq_zero_iff, norm_eq_zero] at hre
  exact V.starProjection_apply_eq_zero_iff.1 hre

/-- Kernel characterization on $U$: for $u \in U$, $A_{U,V} u = 0 \iff u \in V^\perp$. -/
theorem slepianOp_eq_zero_iff_of_mem {u : H} (hu : u ∈ U) : U.slepianOp V u = 0 ↔ u ∈ Vᗮ := by
  rw [slepianOp_eq_zero_iff, starProjection_eq_self_iff.2 hu]

/-- The Slepian concentration operator restricted to a bounded endomorphism of $U$. -/
def slepianRestrict : U →L[ℂ] U :=
  (U.slepianOp V).restrict (fun x _ ↦ U.slepianOp_apply_mem V x)

/-- Definitional unfolding of `Submodule.slepianRestrict`. -/
theorem slepianRestrict_def :
    U.slepianRestrict V = (U.slepianOp V).restrict (fun x _ ↦ U.slepianOp_apply_mem V x) := (rfl)

@[simp, grind =]
theorem coe_slepianRestrict_apply (u : U) :
    ((U.slepianRestrict V u : U) : H) = U.slepianOp V (u : H) := (rfl)

/-- The kernel of `U.slepianRestrict V`, mapped into $H$, is $U \cap V^\perp$. -/
theorem map_subtype_ker_slepianRestrict :
    (LinearMap.ker (U.slepianRestrict V : U →ₗ[ℂ] U)).map U.subtype = U ⊓ Vᗮ := by
  ext x; refine ⟨?_, fun ⟨hxU, hxV⟩ ↦ ⟨⟨x, hxU⟩, LinearMap.mem_ker.2 (Subtype.ext
    ((U.slepianOp_eq_zero_iff_of_mem V hxU).2 hxV)), rfl⟩⟩
  rintro ⟨u, hu_ker, rfl⟩
  exact ⟨u.2, (U.slepianOp_eq_zero_iff_of_mem V u.2).1
    (congrArg Subtype.val (LinearMap.mem_ker.1 hu_ker))⟩

end BasicAlgebra

section CompleteAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (U V : Submodule ℂ H) [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]

/-- `U.slepianOp V` is self-adjoint on a complete complex Hilbert space. -/
theorem isSelfAdjoint_slepianOp : IsSelfAdjoint (U.slepianOp V) :=
  (U.isPositive_slepianOp V).isSelfAdjoint

/-- Adjoint-square factorization $(P_V P_U)^* (P_V P_U) = P_U P_V P_U$. -/
theorem adjoint_starProjection_comp_self_eq_slepianOp :
    (V.starProjection.comp U.starProjection).adjoint.comp
      (V.starProjection.comp U.starProjection) = U.slepianOp V := by
  rw [ContinuousLinearMap.adjoint_comp, (isSelfAdjoint_starProjection U).adjoint_eq,
    (isSelfAdjoint_starProjection V).adjoint_eq]
  ext x; simp [slepianOp_apply, starProjection_eq_self_iff.2 (V.starProjection_apply_mem _)]

end CompleteAlgebra

/-! ### Positive-eigenvalue eigenspace linear isometry -/

section EigenspaceIsometry

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (U V : Submodule ℂ H) [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]

/-- The $\mu$-eigenspace of $A_{U,V}$ inside $U$: $\{u \in U \mid A_{U,V} u = \mu u\}$. -/
def slepianEigenspace (μ : ℝ) : Submodule ℂ U where
  carrier := {u : U | U.slepianOp V (u : H) = (μ : ℂ) • (u : H)}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change U.slepianOp V ((x : H) + (y : H)) = (μ : ℂ) • ((x : H) + (y : H))
    rw [map_add, hx, hy, smul_add]
  smul_mem' c {x} hx := by
    change U.slepianOp V (c • (x : H)) = (μ : ℂ) • (c • (x : H))
    rw [map_smul, hx, smul_comm]

/-- Definitional unfolding of `Submodule.slepianEigenspace`. -/
theorem slepianEigenspace_def (μ : ℝ) :
    (U.slepianEigenspace V μ : Set U) = {u : U | U.slepianOp V (u : H) = (μ : ℂ) • (u : H)} :=
  (rfl)

@[simp, grind =]
theorem mem_slepianEigenspace {μ : ℝ} {u : U} :
    u ∈ U.slepianEigenspace V μ ↔ U.slepianOp V (u : H) = (μ : ℂ) • (u : H) := Iff.rfl

variable {U V} in
/-- Every real eigenvalue $\mu$ of $A_{U,V}$ with a nonzero eigenvector in $U$ lies in $[0, 1]$. -/
theorem eigenvalue_mem_Icc_of_slepianOp_eq_smul {u : H} (hu : u ∈ U) (hu0 : u ≠ 0) {μ : ℝ}
    (heig : U.slepianOp V u = (μ : ℂ) • u) : 0 ≤ μ ∧ μ ≤ 1 := by
  have hpos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hu0)
  have hquad : μ * ‖u‖ ^ 2 = ‖V.starProjection u‖ ^ 2 := by
    have h := U.re_inner_slepianOp_self V u
    rwa [heig, re_inner_ofReal_smul_self, starProjection_eq_self_iff.2 hu] at h
  have hle := pow_le_pow_left₀ (norm_nonneg _) (V.norm_starProjection_apply_le u) 2
  exact ⟨nonneg_of_mul_nonneg_left (hquad ▸ sq_nonneg _) hpos,
    le_of_mul_le_mul_right (by linarith) hpos⟩

/-- Whenever `U.slepianEigenspace V μ` is nontrivial, $0 \le \mu \le 1$. -/
theorem le_one_of_nontrivial_slepianEigenspace {μ : ℝ} [Nontrivial (U.slepianEigenspace V μ)] :
    0 ≤ μ ∧ μ ≤ 1 := by
  obtain ⟨u, hu0⟩ := exists_ne (0 : U.slepianEigenspace V μ)
  exact eigenvalue_mem_Icc_of_slepianOp_eq_smul u.1.2
    (fun h ↦ hu0 (Subtype.ext (Subtype.ext h))) u.2

private theorem real_smul_starProjection_mem (r : ℝ) (x : H) : r • V.starProjection x ∈ V :=
  V.smul_mem ((r : ℝ) : ℂ) (V.starProjection_apply_mem x)

private theorem slepianEigenspace_forward_mem {μ : ℝ} (u : U.slepianEigenspace V μ) :
    (⟨(Real.sqrt μ)⁻¹ • V.starProjection (u.1 : H),
      real_smul_starProjection_mem V _ _⟩ : V) ∈ V.slepianEigenspace U μ := by
  rw [mem_slepianEigenspace]
  change V.slepianOp U ((((Real.sqrt μ)⁻¹ : ℝ) : ℂ) • V.starProjection (u.1 : H)) =
    (μ : ℂ) • ((((Real.sqrt μ)⁻¹ : ℝ) : ℂ) • V.starProjection (u.1 : H))
  rw [map_smul, ← U.starProjection_slepianOp_apply_of_mem V u.1.2, u.2, map_smul, smul_comm]

private theorem slepianEigenspace_left_inv {μ : ℝ} (hμ : 0 < μ) (u : U.slepianEigenspace V μ) :
    (Real.sqrt μ)⁻¹ • U.starProjection ((Real.sqrt μ)⁻¹ • V.starProjection (u.1 : H)) =
      (u.1 : H) := by
  change (((Real.sqrt μ)⁻¹ : ℝ) : ℂ) • U.starProjection
    ((((Real.sqrt μ)⁻¹ : ℝ) : ℂ) • V.starProjection (u.1 : H)) = (u.1 : H)
  rw [map_smul, ← U.slepianOp_apply_of_mem V u.1.2, u.2, smul_smul, smul_smul]
  have hmul : (((Real.sqrt μ)⁻¹ : ℝ) : ℂ) * (((Real.sqrt μ)⁻¹ : ℝ) : ℂ) * (μ : ℂ) = 1 := by
    norm_cast; rw [← mul_inv_rev, Real.mul_self_sqrt hμ.le, inv_mul_cancel₀ hμ.ne']
  rw [hmul, one_smul]

/-- For $\mu > 0$, the surjective linear isometry $u \mapsto \mu^{-1/2} P_V u$ between
`U.slepianEigenspace V μ` and `V.slepianEigenspace U μ`, with inverse
$v \mapsto \mu^{-1/2} P_U v$. -/
def slepianEigenspaceEquiv {μ : ℝ} (hμ : 0 < μ) :
    ↥(U.slepianEigenspace V μ) ≃ₗᵢ[ℂ] ↥(V.slepianEigenspace U μ) where
  toFun u := ⟨⟨(Real.sqrt μ)⁻¹ • V.starProjection (u.1 : H),
    real_smul_starProjection_mem V _ _⟩, slepianEigenspace_forward_mem U V u⟩
  map_add' x y := by ext; simp [map_add, smul_add]
  map_smul' c x := by
    ext; change (Real.sqrt μ)⁻¹ • V.starProjection (c • (x.1 : H)) =
      c • ((Real.sqrt μ)⁻¹ • V.starProjection (x.1 : H))
    rw [map_smul, smul_comm]
  invFun v := ⟨⟨(Real.sqrt μ)⁻¹ • U.starProjection (v.1 : H),
    real_smul_starProjection_mem U _ _⟩, slepianEigenspace_forward_mem V U v⟩
  left_inv u := Subtype.ext (Subtype.ext (slepianEigenspace_left_inv U V hμ u))
  right_inv v := Subtype.ext (Subtype.ext (slepianEigenspace_left_inv V U hμ v))
  norm_map' u := by
    change ‖(Real.sqrt μ)⁻¹ • V.starProjection (u.1 : H)‖ = ‖(u.1 : H)‖
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (Real.sqrt_pos.2 hμ)]
    refine (sq_eq_sq₀ (by positivity) (norm_nonneg _)).1 ?_
    have hquad : ‖V.starProjection (u.1 : H)‖ ^ 2 = μ * ‖(u.1 : H)‖ ^ 2 := by
      have h := (U.re_inner_slepianOp_self V (u.1 : H)).symm
      rwa [starProjection_eq_self_iff.2 u.1.2, u.2, re_inner_ofReal_smul_self] at h
    rw [mul_pow, inv_pow, Real.sq_sqrt hμ.le, hquad, inv_mul_cancel_left₀ hμ.ne']

/-- Evaluation formula for `Submodule.slepianEigenspaceEquiv`. -/
theorem slepianEigenspaceEquiv_def {μ : ℝ} (hμ : 0 < μ) (u : U.slepianEigenspace V μ) :
    ((U.slepianEigenspaceEquiv V hμ u : V) : H) = (Real.sqrt μ)⁻¹ • V.starProjection (u.1 : H) := by
  rw [slepianEigenspaceEquiv]; rfl

@[simp, grind =]
theorem coe_slepianEigenspaceEquiv_apply {μ : ℝ} (hμ : 0 < μ) (u : U.slepianEigenspace V μ) :
    ((U.slepianEigenspaceEquiv V hμ u : V) : H) = (Real.sqrt μ)⁻¹ • V.starProjection (u.1 : H) :=
  U.slepianEigenspaceEquiv_def V hμ u

@[simp, grind =]
theorem coe_slepianEigenspaceEquiv_symm_apply {μ : ℝ} (hμ : 0 < μ)
    (v : V.slepianEigenspace U μ) :
    (((U.slepianEigenspaceEquiv V hμ).symm v : U) : H) =
      (Real.sqrt μ)⁻¹ • U.starProjection (v.1 : H) := by
  rw [slepianEigenspaceEquiv]; rfl

end EigenspaceIsometry

end Submodule

/-! ### Finite orthogonal expansion square-completion residual identity -/

namespace InnerProductSpace

section OrthogonalResidual

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem norm_sum_sq_of_pairwise_inner_eq_zero {v : ι → E}
    (hv : Pairwise fun i j ↦ ⟪v i, v j⟫_ℂ = 0) : ‖∑ i, v i‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  classical
  refine (show ∀ s : Finset ι, ‖∑ i ∈ s, v i‖ ^ 2 = ∑ i ∈ s, ‖v i‖ ^ 2 from fun s ↦ ?_) Finset.univ
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]; simp_rw [sq]
    exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) (E := E) _ _
      (by rw [inner_sum (𝕜 := ℂ)]; exact Finset.sum_eq_zero fun j hj ↦
        hv (ne_of_mem_of_not_mem hj hi).symm)

private theorem norm_sub_sum_smul_sq_expand (f : E) {g : ι → E}
    (hg : Pairwise fun i j ↦ ⟪g i, g j⟫_ℂ = 0) (a : ι → ℂ) :
    ‖f - ∑ i, a i • g i‖ ^ 2 =
      ‖f‖ ^ 2 + ∑ i, (‖a i‖ ^ 2 * ‖g i‖ ^ 2 - 2 * (a i * conj ⟪g i, f⟫_ℂ).re) := by
  have hpair : Pairwise fun i j ↦ ⟪a i • g i, a j • g j⟫_ℂ = 0 := fun i j hij ↦ by
    simp [inner_smul_left, inner_smul_right, hg hij]
  have hsub := norm_sub_sq (𝕜 := ℂ) f (∑ i, a i • g i)
  rw [RCLike.re_eq_complex_re, norm_sum_sq_of_pairwise_inner_eq_zero hpair, inner_sum (𝕜 := ℂ),
    Complex.re_sum] at hsub
  have hterm : ∀ i : ι, ‖a i • g i‖ ^ 2 = ‖a i‖ ^ 2 * ‖g i‖ ^ 2 := fun i ↦ by
    rw [norm_smul, mul_pow]
  have hinner : ∀ i : ι, (⟪f, a i • g i⟫_ℂ).re = (a i * conj ⟪g i, f⟫_ℂ).re := fun i ↦ by
    rw [inner_smul_right, inner_conj_symm]
  simp_rw [hterm, hinner] at hsub
  rw [hsub, Finset.mul_sum, sub_eq_add_neg (‖f‖ ^ 2), add_assoc, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib]
  exact congrArg (‖f‖ ^ 2 + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)

private theorem single_term_complete_sq {r : ℝ} (hr : r ≠ 0) (c w : ℂ) :
    ‖c‖ ^ 2 * r ^ 2 - 2 * (c * conj w).re =
      ‖c * (r : ℂ) - w / (r : ℂ)‖ ^ 2 - ‖w‖ ^ 2 / r ^ 2 := by
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr
  have hsub := norm_sub_sq (𝕜 := ℂ) (c * (r : ℂ)) (w / (r : ℂ))
  rw [RCLike.re_eq_complex_re] at hsub
  have h1 : ‖c * (r : ℂ)‖ ^ 2 = ‖c‖ ^ 2 * r ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have h2 : ‖w / (r : ℂ)‖ ^ 2 = ‖w‖ ^ 2 / r ^ 2 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs]
  have h3 : ⟪c * (r : ℂ), w / (r : ℂ)⟫_ℂ = conj c * w := by
    rw [RCLike.inner_apply, map_mul, Complex.conj_ofReal]; field_simp [hrc]
  have h4 : (conj c * w).re = (c * conj w).re := by
    rw [← show conj (c * conj w) = conj c * w by simp, Complex.conj_re]
  rw [hsub, h1, h2, h3, h4]; ring

/-- **Exact finite orthogonal expansion residual identity**: for pairwise orthogonal nonzero
$g_i \in E$, $\|f - \sum_i a_i g_i\|^2 = \|f\|^2 + \sum_i \|a_i \|g_i\| - \langle g_i, f \rangle /
\|g_i\|\|^2 - \sum_i \|\langle g_i, f \rangle\|^2 / \|g_i\|^2$. -/
theorem norm_sub_sum_smul_sq_eq_of_pairwise_inner_eq_zero (f : E) {g : ι → E}
    (hg : Pairwise fun i j ↦ ⟪g i, g j⟫_ℂ = 0) (hg0 : ∀ i, g i ≠ 0) (a : ι → ℂ) :
    ‖f - ∑ i, a i • g i‖ ^ 2 =
      ‖f‖ ^ 2 + ∑ i, ‖a i * (‖g i‖ : ℂ) - ⟪g i, f⟫_ℂ / (‖g i‖ : ℂ)‖ ^ 2 -
        ∑ i, ‖⟪g i, f⟫_ℂ‖ ^ 2 / ‖g i‖ ^ 2 := by
  rw [norm_sub_sum_smul_sq_expand f hg a]
  simp_rw [fun i ↦ single_term_complete_sq (norm_ne_zero_iff.2 (hg0 i)) (a i) ⟪g i, f⟫_ℂ,
    Finset.sum_sub_distrib]; ring

/-- **Unconditional orthogonal-projection residual lower bound** for pairwise orthogonal $g_i$. -/
theorem le_norm_sub_sum_smul_sq_of_pairwise_inner_eq_zero (f : E) {g : ι → E}
    (hg : Pairwise fun i j ↦ ⟪g i, g j⟫_ℂ = 0) (a : ι → ℂ) :
    ‖f‖ ^ 2 - ∑ i, ‖⟪g i, f⟫_ℂ‖ ^ 2 / ‖g i‖ ^ 2 ≤ ‖f - ∑ i, a i • g i‖ ^ 2 := by
  rw [norm_sub_sum_smul_sq_expand f hg a, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  gcongr with i
  rcases eq_or_ne (g i) 0 with h0 | h0
  · simp [h0]
  · rw [single_term_complete_sq (norm_ne_zero_iff.2 h0) (a i) ⟪g i, f⟫_ℂ]
    linarith [sq_nonneg ‖a i * (‖g i‖ : ℂ) - ⟪g i, f⟫_ℂ / (‖g i‖ : ℂ)‖]

/-- **Attainment of minimum orthogonal-expansion residual** at
$a_i = \langle g_i, f \rangle / \|g_i\|^2$. -/
theorem norm_sub_sum_proj_smul_sq_eq_of_pairwise_inner_eq_zero (f : E) {g : ι → E}
    (hg : Pairwise fun i j ↦ ⟪g i, g j⟫_ℂ = 0) :
    ‖f - ∑ i, (⟪g i, f⟫_ℂ / ((‖g i‖ : ℂ) ^ 2)) • g i‖ ^ 2 =
      ‖f‖ ^ 2 - ∑ i, ‖⟪g i, f⟫_ℂ‖ ^ 2 / ‖g i‖ ^ 2 := by
  rw [norm_sub_sum_smul_sq_expand f hg, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  refine congrArg (‖f‖ ^ 2 + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rcases eq_or_ne (g i) 0 with h0 | h0
  · simp [h0]
  · have hrc : (‖g i‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0)
    rw [single_term_complete_sq (norm_ne_zero_iff.2 h0)]
    have hzero : ⟪g i, f⟫_ℂ / (‖g i‖ : ℂ) ^ 2 * (‖g i‖ : ℂ) - ⟪g i, f⟫_ℂ / (‖g i‖ : ℂ) = 0 := by
      field_simp [hrc]; ring
    simp [hzero]

end OrthogonalResidual

end InnerProductSpace

/-! ### Compact singular-pair decomposition, sharp `ℕ`-basis criterion, and trace identity -/

namespace Submodule

section ReducedHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem isClosed_inf_orthogonal_self (U V : Submodule ℂ H) [U.HasOrthogonalProjection] :
    IsClosed (((U ⊓ Vᗮ) : Submodule ℂ H) : Set H) :=
  U.isClosed_of_hasOrthogonalProjection.inter (Submodule.isClosed_orthogonal V)

private theorem isClosed_reduced (U V : Submodule ℂ H) [U.HasOrthogonalProjection] :
    IsClosed ((((U ⊓ Vᗮ)ᗮ ⊓ U) : Submodule ℂ H) : Set H) :=
  (Submodule.isClosed_orthogonal _).inter U.isClosed_of_hasOrthogonalProjection

private theorem slepianOp_apply_mem_reduced (U V : Submodule ℂ H)
    [U.HasOrthogonalProjection] [V.HasOrthogonalProjection] (x : H) :
    U.slepianOp V x ∈ (U ⊓ Vᗮ)ᗮ ⊓ U := by
  refine ⟨(Submodule.mem_orthogonal' _ _).2 fun k hk ↦ ?_, U.slepianOp_apply_mem V x⟩
  have hk0 : U.slepianOp V k = 0 := (U.slepianOp_eq_zero_iff_of_mem V hk.1).2 hk.2
  have hsymm : ⟪U.slepianOp V x, k⟫_ℂ = ⟪x, U.slepianOp V k⟫_ℂ := U.isSymmetric_slepianOp V x k
  rw [hsymm, hk0, inner_zero_right]

private theorem starProjection_mem_reduced_of_mem (U V : Submodule ℂ H)
    [U.HasOrthogonalProjection] {v : H} (hv : v ∈ V) :
    U.starProjection v ∈ (U ⊓ Vᗮ)ᗮ ⊓ U := by
  refine ⟨(Submodule.mem_orthogonal' _ _).2 fun k hk ↦ ?_, U.starProjection_apply_mem v⟩
  rw [inner_starProjection_left_eq_right U, starProjection_eq_self_iff.2 hk.1]
  exact inner_eq_zero_symm.1 ((Submodule.mem_orthogonal' V k).1 hk.2 v hv)

private theorem sq_norm_starProjection_eq_eigenvalue {ι : Type*} (U V : Submodule ℂ H)
    [U.HasOrthogonalProjection] [V.HasOrthogonalProjection] (φ : HilbertBasis ι ℂ U)
    {lam : ι → ℝ} (hφ : ∀ i, U.slepianOp V (φ i : H) = (lam i : ℂ) • (φ i : H)) (i : ι) :
    ‖(V.starProjection.comp U.starProjection) (φ i : H)‖ ^ 2 = lam i := by
  have hre := U.re_inner_slepianOp_self V (φ i : H)
  have h1 : ‖(φ i : H)‖ = 1 := φ.orthonormal.1 i
  rw [hφ i, re_inner_ofReal_smul_self, h1, one_pow, mul_one] at hre
  simpa [ContinuousLinearMap.comp_apply] using hre.symm

variable [CompleteSpace H]

private def sumSubspaceHilbertBasis {ι₁ ι₀ : Type*} (U V : Submodule ℂ H)
    [U.HasOrthogonalProjection] (φ₁ : HilbertBasis ι₁ ℂ ↥((U ⊓ Vᗮ)ᗮ ⊓ U))
    (φ₀ : HilbertBasis ι₀ ℂ ↥(U ⊓ Vᗮ)) : HilbertBasis (ι₁ ⊕ ι₀) ℂ U := by
  have : CompleteSpace U := U.completeSpace_coe_of_hasOrthogonalProjection
  have : (U ⊓ Vᗮ).HasOrthogonalProjection :=
    have : CompleteSpace ↥(U ⊓ Vᗮ) :=
      (U.isClosed_inf_orthogonal_self V).isComplete.completeSpace_coe
    .ofCompleteSpace _
  let Φ : ι₁ ⊕ ι₀ → U := Sum.elim (fun i ↦ ⟨(φ₁ i : H), (φ₁ i).2.2⟩)
    (fun k ↦ ⟨(φ₀ k : H), (φ₀ k).2.1⟩)
  have hΦ_ortho : Orthonormal ℂ Φ := by
    classical
    rw [orthonormal_iff_ite]; rintro (i | k) (j | l)
    · simpa [Φ] using orthonormal_iff_ite.1 φ₁.orthonormal i j
    · simp only [Φ, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte]
      exact (Submodule.mem_orthogonal' _ _).1 (φ₁ i).2.1 _ (φ₀ l).2
    · simp only [Φ, Sum.elim_inr, Sum.elim_inl, reduceCtorEq, ↓reduceIte]
      exact inner_eq_zero_symm.1 ((Submodule.mem_orthogonal' _ _).1 (φ₁ j).2.1 _ (φ₀ k).2)
    · simpa [Φ] using orthonormal_iff_ite.1 φ₀.orthonormal k l
  have hΦ_span : (Submodule.span ℂ (Set.range Φ))ᗮ = ⊥ :=
    (Submodule.eq_bot_iff _).2 fun u hu_orth ↦ by
      set p : H := (U ⊓ Vᗮ).starProjection (u : H)
      have hp_mem : p ∈ U ⊓ Vᗮ := (U ⊓ Vᗮ).starProjection_apply_mem (u : H)
      have hq_mem : (u : H) - p ∈ (U ⊓ Vᗮ)ᗮ ⊓ U :=
        ⟨(U ⊓ Vᗮ).sub_starProjection_mem_orthogonal (u : H), U.sub_mem u.2 hp_mem.1⟩
      have hp0 : (⟨p, hp_mem⟩ : ↥(U ⊓ Vᗮ)) = 0 := φ₀.repr.injective (lp.ext (funext fun k ↦ by
        rw [HilbertBasis.repr_apply_apply, map_zero, lp.coeFn_zero, Pi.zero_apply]
        change ⟪(φ₀ k : H), (U ⊓ Vᗮ).starProjection (u : H)⟫_ℂ = 0
        rw [← inner_starProjection_left_eq_right (U ⊓ Vᗮ), starProjection_eq_self_iff.2 (φ₀ k).2]
        exact inner_eq_zero_symm.1 ((Submodule.mem_orthogonal' _ u).1 hu_orth (Φ (Sum.inr k))
          (Submodule.subset_span ⟨Sum.inr k, rfl⟩))))
      have hq0 : (⟨(u : H) - p, hq_mem⟩ : ↥((U ⊓ Vᗮ)ᗮ ⊓ U)) = 0 :=
        φ₁.repr.injective (lp.ext (funext fun i ↦ by
          rw [HilbertBasis.repr_apply_apply, map_zero, lp.coeFn_zero, Pi.zero_apply]
          change ⟪(φ₁ i : H), (u : H) - p⟫_ℂ = 0
          have horth_p : ⟪(φ₁ i : H), p⟫_ℂ = 0 :=
            (Submodule.mem_orthogonal' _ _).1 (φ₁ i).2.1 _ hp_mem
          rw [inner_sub_right, horth_p, sub_zero]
          exact inner_eq_zero_symm.1 ((Submodule.mem_orthogonal' _ u).1 hu_orth (Φ (Sum.inl i))
            (Submodule.subset_span ⟨Sum.inl i, rfl⟩))))
      have hp_eq : p = 0 := congrArg Subtype.val hp0
      have hq_eq : (u : H) - p = 0 := congrArg Subtype.val hq0
      have hu_eq : (u : H) = 0 := by rw [← sub_add_cancel (u : H) p, hq_eq, hp_eq, add_zero]
      exact Subtype.ext hu_eq
  exact HilbertBasis.mkOfOrthogonalEqBot hΦ_ortho hΦ_span

private theorem sumSubspaceHilbertBasis_inl {ι₁ ι₀ : Type*} (U V : Submodule ℂ H)
    [U.HasOrthogonalProjection] (φ₁ : HilbertBasis ι₁ ℂ ↥((U ⊓ Vᗮ)ᗮ ⊓ U))
    (φ₀ : HilbertBasis ι₀ ℂ ↥(U ⊓ Vᗮ)) (i : ι₁) :
    ((sumSubspaceHilbertBasis U V φ₁ φ₀ (Sum.inl i) : U) : H) = (φ₁ i : H) := by
  have : CompleteSpace U := U.completeSpace_coe_of_hasOrthogonalProjection
  rw [sumSubspaceHilbertBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]; rfl

private theorem sumSubspaceHilbertBasis_inr {ι₁ ι₀ : Type*} (U V : Submodule ℂ H)
    [U.HasOrthogonalProjection] (φ₁ : HilbertBasis ι₁ ℂ ↥((U ⊓ Vᗮ)ᗮ ⊓ U))
    (φ₀ : HilbertBasis ι₀ ℂ ↥(U ⊓ Vᗮ)) (k : ι₀) :
    ((sumSubspaceHilbertBasis U V φ₁ φ₀ (Sum.inr k) : U) : H) = (φ₀ k : H) := by
  have : CompleteSpace U := U.completeSpace_coe_of_hasOrthogonalProjection
  rw [sumSubspaceHilbertBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]; rfl

end ReducedHelpers

section CompactSingularDecomp

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (U V : Submodule ℂ H) [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]

private theorem inv_sqrt_mul_self {r : ℝ} (hr : 0 < r) : (Real.sqrt r)⁻¹ * r = Real.sqrt r :=
  calc (Real.sqrt r)⁻¹ * r
      = (Real.sqrt r)⁻¹ * (Real.sqrt r * Real.sqrt r) := by rw [Real.mul_self_sqrt hr.le]
    _ = Real.sqrt r := inv_mul_cancel_left₀ (Real.sqrt_pos.2 hr).ne' _

/-- **Paired singular-vector Hilbert bases under compactness of $P_V P_U$** on the reduced
subspaces $(U \cap V^\perp)^\perp \cap U$ and $(V \cap U^\perp)^\perp \cap V$. -/
theorem exists_hilbertBasis_singularPair_of_isCompactOperator
    (hK : IsCompactOperator (V.starProjection.comp U.starProjection)) :
    ∃ (ι : Type u) (_hdec : DecidableEq ι) (φ : HilbertBasis ι ℂ ↥((U ⊓ Vᗮ)ᗮ ⊓ U))
      (ψ : HilbertBasis ι ℂ ↥((V ⊓ Uᗮ)ᗮ ⊓ V)) (lam : ι → ℝ),
      (∀ i, 0 < lam i ∧ lam i ≤ 1) ∧
      (∀ i, U.slepianOp V (φ i : H) = (lam i : ℂ) • (φ i : H)) ∧
      (∀ i, V.slepianOp U (ψ i : H) = (lam i : ℂ) • (ψ i : H)) ∧
      (∀ i, V.starProjection (φ i : H) = (Real.sqrt (lam i) : ℂ) • (ψ i : H)) ∧
      (∀ i, U.starProjection (ψ i : H) = (Real.sqrt (lam i) : ℂ) • (φ i : H)) ∧
      (∀ i j, ⟪(φ i : H), (ψ j : H)⟫_ℂ = if i = j then (Real.sqrt (lam j) : ℂ) else 0) := by
  classical
  set U₁ : Submodule ℂ H := (U ⊓ Vᗮ)ᗮ ⊓ U; set V₁ : Submodule ℂ H := (V ⊓ Uᗮ)ᗮ ⊓ V
  have : CompleteSpace U₁ := (U.isClosed_reduced V).isComplete.completeSpace_coe
  have : CompleteSpace V₁ := (V.isClosed_reduced U).isComplete.completeSpace_coe
  have hA_inv : ∀ x ∈ U₁, U.slepianOp V x ∈ U₁ := fun x _ ↦ U.slepianOp_apply_mem_reduced V x
  let A₁ : U₁ →L[ℂ] U₁ := (U.slepianOp V).restrict hA_inv
  have hA₁_symm : (A₁ : U₁ →ₗ[ℂ] U₁).IsSymmetric := fun x y ↦ U.isSymmetric_slepianOp V x.1 y.1
  have hA₁_ker : LinearMap.ker (A₁ : U₁ →ₗ[ℂ] U₁) = ⊥ := (Submodule.eq_bot_iff _).2 fun x hx ↦ by
    have hxV : (x : H) ∈ U ⊓ Vᗮ := ⟨x.2.2, (U.slepianOp_eq_zero_iff_of_mem V x.2.2).1
      (congrArg Subtype.val (LinearMap.mem_ker.1 hx))⟩
    exact Subtype.ext (inner_self_eq_zero.1 ((Submodule.mem_orthogonal' _ _).1 x.2.1 _ hxV))
  obtain ⟨s, φ, nu, hφ_coe, hnu_ne, hev⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector_ne_zero
      ((hK.clm_comp U.starProjection).restrict' hA_inv) hA₁_symm hA₁_ker
  let lam : s → ℝ := fun i ↦ (nu i).re
  have hnu_eq : ∀ i : s, nu i = (lam i : ℂ) := fun i ↦
    (RCLike.conj_eq_iff_re.1 (hA₁_symm.conj_eigenvalue_eq_self
      (Module.End.hasEigenvalue_of_hasEigenvector (hev i)))).symm
  have hφ_eig : ∀ i : s, U.slepianOp V (φ i : H) = (lam i : ℂ) • (φ i : H) := fun i ↦ by
    have hi := congrArg Subtype.val (hev i).apply_eq_smul
    rwa [show (i : U₁) = φ i from (congrFun hφ_coe i).symm, hnu_eq i] at hi
  have hlam_bounds : ∀ i : s, 0 < lam i ∧ lam i ≤ 1 := fun i ↦ by
    have hIcc := eigenvalue_mem_Icc_of_slepianOp_eq_smul (φ i).2.2
      (fun h0 ↦ φ.orthonormal.ne_zero i (Subtype.ext h0)) (hφ_eig i)
    have hne : lam i ≠ 0 := fun h0 ↦ hnu_ne i (by rw [hnu_eq i, h0, Complex.ofReal_zero])
    exact ⟨lt_of_le_of_ne hIcc.1 hne.symm, hIcc.2⟩
  let ψ_vec : s → V₁ := fun i ↦
    ⟨((Real.sqrt (lam i))⁻¹ : ℂ) • V.starProjection (φ i : H), by
      have hB : V.slepianOp U (V.starProjection (φ i : H)) =
          (lam i : ℂ) • V.starProjection (φ i : H) := by
        rw [← U.starProjection_slepianOp_apply_of_mem V (φ i).2.2, hφ_eig i, map_smul]
      have hPV_mem : V.starProjection (φ i : H) ∈ V₁ := by
        have hred := V.slepianOp_apply_mem_reduced U (V.starProjection (φ i : H))
        have := V₁.smul_mem (lam i : ℂ)⁻¹ hred
        rwa [hB, inv_smul_smul₀ (Complex.ofReal_ne_zero.2 (hlam_bounds i).1.ne')] at this
      exact V₁.smul_mem _ hPV_mem⟩
  have hψ_eig : ∀ i : s, V.slepianOp U (ψ_vec i : H) = (lam i : ℂ) • (ψ_vec i : H) := fun i ↦ by
    change V.slepianOp U (((Real.sqrt (lam i))⁻¹ : ℂ) • V.starProjection (φ i : H)) = _
    rw [map_smul, ← U.starProjection_slepianOp_apply_of_mem V (φ i).2.2, hφ_eig i, map_smul,
      smul_comm]
  have hPV_φ : ∀ i : s, V.starProjection (φ i : H) =
      (Real.sqrt (lam i) : ℂ) • (ψ_vec i : H) := fun i ↦
    (smul_inv_smul₀ (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (hlam_bounds i).1).ne') _).symm
  have hPU_ψ : ∀ i : s, U.starProjection (ψ_vec i : H) =
      (Real.sqrt (lam i) : ℂ) • (φ i : H) := fun i ↦ by
    change U.starProjection (((Real.sqrt (lam i))⁻¹ : ℂ) • V.starProjection (φ i : H)) = _
    rw [map_smul, ← U.slepianOp_apply_of_mem V (φ i).2.2, hφ_eig i, smul_smul]
    exact congrArg (· • (φ i : H)) (by exact_mod_cast inv_sqrt_mul_self (hlam_bounds i).1)
  have hψ_ortho : Orthonormal ℂ ψ_vec := by
    rw [orthonormal_iff_ite]; intro i j
    change ⟪((Real.sqrt (lam i))⁻¹ : ℂ) • V.starProjection (φ i : H),
      ((Real.sqrt (lam j))⁻¹ : ℂ) • V.starProjection (φ j : H)⟫_ℂ = _
    have hinner : ⟪V.starProjection (φ i : H), V.starProjection (φ j : H)⟫_ℂ =
        (lam j : ℂ) * ⟪(φ i : H), (φ j : H)⟫_ℂ := by
      rw [inner_starProjection_left_eq_right V,
        starProjection_eq_self_iff.2 (V.starProjection_apply_mem _),
        ← starProjection_eq_self_iff.2 (φ i).2.2, inner_starProjection_left_eq_right U,
        starProjection_eq_self_iff.2 (φ i).2.2, ← U.slepianOp_apply_of_mem V (φ j).2.2,
        hφ_eig j, inner_smul_right]
    have hφ_ij : ⟪(φ i : H), (φ j : H)⟫_ℂ = if i = j then 1 else 0 :=
      orthonormal_iff_ite.1 φ.orthonormal i j
    rw [inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal, hinner, hφ_ij]
    split_ifs with hij
    · subst hij; norm_cast
      rw [mul_one, ← mul_assoc, ← mul_inv_rev, Real.mul_self_sqrt (hlam_bounds i).1.le,
        inv_mul_cancel₀ (hlam_bounds i).1.ne']
    · simp
  have hψ_span : (Submodule.span ℂ (Set.range ψ_vec))ᗮ = ⊥ :=
    (Submodule.eq_bot_iff _).2 fun v hv ↦ by
      let u_proj : U₁ := ⟨U.starProjection (v : H), U.starProjection_mem_reduced_of_mem V v.2.2⟩
      have hu_zero : u_proj = 0 := φ.repr.injective (lp.ext (funext fun i ↦ by
        rw [HilbertBasis.repr_apply_apply, map_zero, lp.coeFn_zero, Pi.zero_apply]
        have h0 : ⟪ψ_vec i, v⟫_ℂ = 0 := inner_eq_zero_symm.1
          ((Submodule.mem_orthogonal' _ v).1 hv (ψ_vec i) (Submodule.subset_span ⟨i, rfl⟩))
        change ⟪(φ i : H), U.starProjection (v : H)⟫_ℂ = 0
        calc ⟪(φ i : H), U.starProjection (v : H)⟫_ℂ
            = ⟪(φ i : H), (v : H)⟫_ℂ := by
              rw [← inner_starProjection_left_eq_right U, starProjection_eq_self_iff.2 (φ i).2.2]
          _ = ⟪V.starProjection (φ i : H), (v : H)⟫_ℂ := by
              rw [inner_starProjection_left_eq_right V, starProjection_eq_self_iff.2 v.2.2]
          _ = (Real.sqrt (lam i) : ℂ) * ⟪ψ_vec i, v⟫_ℂ := by
              rw [hPV_φ i, inner_smul_left, Complex.conj_ofReal]; rfl
          _ = 0 := by rw [h0, mul_zero]))
      have hv_ker : (v : H) ∈ V ⊓ Uᗮ :=
        ⟨v.2.2, U.starProjection_apply_eq_zero_iff.1 (congrArg Subtype.val hu_zero)⟩
      exact Subtype.ext (inner_self_eq_zero.1 ((Submodule.mem_orthogonal' _ _).1 v.2.1 _ hv_ker))
  let ψ : HilbertBasis s ℂ V₁ := HilbertBasis.mkOfOrthogonalEqBot hψ_ortho hψ_span
  have hψ_coe : ⇑ψ = ψ_vec := HilbertBasis.coe_mkOfOrthogonalEqBot hψ_ortho hψ_span
  refine ⟨s, inferInstance, φ, ψ, lam, hlam_bounds, hφ_eig,
    fun i ↦ by rw [hψ_coe]; exact hψ_eig i, fun i ↦ by rw [hψ_coe]; exact hPV_φ i,
    fun i ↦ by rw [hψ_coe]; exact hPU_ψ i, fun i j ↦ ?_⟩
  have hφ_ij : ⟪(φ i : H), (φ j : H)⟫_ℂ = if i = j then 1 else 0 :=
    orthonormal_iff_ite.1 φ.orthonormal i j
  calc ⟪(φ i : H), (ψ j : H)⟫_ℂ
      = ⟪(φ i : H), U.starProjection (ψ_vec j : H)⟫_ℂ := by
        rw [hψ_coe, ← inner_starProjection_left_eq_right U, starProjection_eq_self_iff.2 (φ i).2.2]
    _ = if i = j then (Real.sqrt (lam j) : ℂ) else 0 := by
        rw [hPU_ψ j, inner_smul_right, hφ_ij]; split_ifs <;> simp

private theorem hilbertBasis_zero_eigenspace_of_eigenbasis {ι : Type*}
    (φ : HilbertBasis ι ℂ U) {lam : ι → ℝ}
    (hφ : ∀ i, U.slepianOp V (φ i : H) = (lam i : ℂ) • (φ i : H)) :
    Nonempty (HilbertBasis {i : ι // lam i = 0} ℂ ↥(U ⊓ Vᗮ)) := by
  have : CompleteSpace ↥(U ⊓ Vᗮ) :=
    (U.isClosed_inf_orthogonal_self V).isComplete.completeSpace_coe
  let v : {i : ι // lam i = 0} → ↥(U ⊓ Vᗮ) := fun k ↦
    ⟨(φ k.1 : H), (φ k.1).2, (U.slepianOp_eq_zero_iff_of_mem V (φ k.1).2).1
      (by rw [hφ k.1, k.2, Complex.ofReal_zero, zero_smul])⟩
  have hv_ortho : Orthonormal ℂ v := by
    classical
    rw [orthonormal_iff_ite]; intro i j
    simpa [v, Subtype.ext_iff] using orthonormal_iff_ite.1 φ.orthonormal i.1 j.1
  have hv_span : (Submodule.span ℂ (Set.range v))ᗮ = ⊥ :=
    (Submodule.eq_bot_iff _).2 fun u hu_orth ↦ by
      have huU : (⟨u.1, u.2.1⟩ : U) = 0 := φ.repr.injective (lp.ext (funext fun i ↦ by
        rw [HilbertBasis.repr_apply_apply, map_zero, lp.coeFn_zero, Pi.zero_apply]
        by_cases hi : lam i = 0
        · exact inner_eq_zero_symm.1 ((Submodule.mem_orthogonal' _ u).1 hu_orth (v ⟨i, hi⟩)
            (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩))
        · have hu0 : U.slepianOp V u.1 = 0 := (U.slepianOp_eq_zero_iff_of_mem V u.2.1).2 u.2.2
          have hsymm : ⟪U.slepianOp V (φ i : H), u.1⟫_ℂ = ⟪(φ i : H), U.slepianOp V u.1⟫_ℂ :=
            U.isSymmetric_slepianOp V (φ i : H) u.1
          rw [hφ i, hu0, inner_smul_left, Complex.conj_ofReal, inner_zero_right] at hsymm
          exact (mul_eq_zero.1 hsymm).resolve_left (Complex.ofReal_ne_zero.2 hi)))
      have hu_val : (u : H) = 0 := congrArg Subtype.val huU
      exact Subtype.ext hu_val
  exact ⟨HilbertBasis.mkOfOrthogonalEqBot hv_ortho hv_span⟩

private theorem nonempty_nat_equiv_of_hilbertBasis {E κ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (b₁ : HilbertBasis ℕ ℂ E) (b₂ : HilbertBasis κ ℂ E) : Nonempty (ℕ ≃ κ) := by
  have hcount : Countable κ := by
    have huniv : (Set.univ : Set κ) =
        ⋃ n : ℕ, Function.support (fun k : κ ↦ ‖⟪b₂ k, b₁ n⟫_ℂ‖ ^ 2) := by
      ext k
      simp only [Set.mem_univ, Set.mem_iUnion, Function.mem_support, ne_eq, sq_eq_zero_iff,
        norm_eq_zero, true_iff]
      by_contra! hall
      exact b₂.orthonormal.ne_zero k (b₁.repr.injective (lp.ext (funext fun n ↦ by
        rw [HilbertBasis.repr_apply_apply, map_zero, lp.coeFn_zero, Pi.zero_apply]
        exact inner_eq_zero_symm.1 (hall n))))
    exact Set.countable_univ_iff.1 (huniv ▸ Set.countable_iUnion fun n ↦
      (b₂.hasSum_norm_sq_inner (b₁ n)).summable.countable_support)
  have hinf : Infinite κ := by
    by_contra hfin; rw [not_infinite_iff_finite] at hfin
    have : Fintype κ := Fintype.ofFinite κ
    let ob : OrthonormalBasis κ ℂ E := b₂.toOrthonormalBasis
    have : FiniteDimensional ℂ E := ob.toBasis.finiteDimensional_of_finite
    have hle := ((b₁.orthonormal.comp (Fin.val : Fin (Fintype.card κ + 1) → ℕ)
      Fin.val_injective).linearIndependent).fintype_card_le_finrank
    rw [Fintype.card_fin, Module.finrank_eq_card_basis ob.toBasis] at hle; omega
  exact ⟨(nonempty_equiv_of_countable (α := ℕ) (β := κ)).some⟩

private def reindexHilbertBasis {α κ E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (b : HilbertBasis κ ℂ E) (σ : α ≃ κ) : HilbertBasis α ℂ E :=
  HilbertBasis.mk (b.orthonormal.comp _ σ.injective) <| by
    have hrng : (Set.range fun a : α ↦ b (σ a)) = Set.range ⇑b := by
      ext x; simp only [Set.mem_range]
      exact ⟨fun ⟨a, ha⟩ ↦ ⟨σ a, ha⟩, fun ⟨k, hk⟩ ↦ ⟨σ.symm k, by simpa using hk⟩⟩
    change ⊤ ≤ (Submodule.span ℂ (Set.range fun a : α ↦ b (σ a))).topologicalClosure
    rw [hrng, b.dense_span]

private theorem reindexHilbertBasis_apply {α κ E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (b : HilbertBasis κ ℂ E) (σ : α ≃ κ) (a : α) :
    reindexHilbertBasis b σ a = b (σ a) := congrFun (HilbertBasis.coe_mk _ _) a

/-- **Sharp $\mathbb{N}$-indexed paired orthonormal eigenbasis theorem**: when $P_V P_U$ is
compact, complete $\mathbb{N}$-indexed Hilbert bases of $U$ and $V$ sharing $(\lambda_n)_{n \in
\mathbb{N}}$ with $\langle \varphi_m, \psi_n \rangle = \sqrt{\lambda_n}\,\delta_{mn}$ exist iff $U$
and $V$ admit $\mathbb{N}$-indexed Hilbert bases and
$U \cap V^\perp \simeq_{\mathrm{li}} V \cap U^\perp$. -/
theorem exists_nat_hilbertBasis_slepianOp_iff
    (hK : IsCompactOperator (V.starProjection.comp U.starProjection)) :
    (∃ (φ : HilbertBasis ℕ ℂ U) (ψ : HilbertBasis ℕ ℂ V) (lam : ℕ → ℝ),
      (∀ n, 0 ≤ lam n ∧ lam n ≤ 1) ∧
      (∀ n, U.slepianOp V (φ n : H) = (lam n : ℂ) • (φ n : H)) ∧
      (∀ n, V.slepianOp U (ψ n : H) = (lam n : ℂ) • (ψ n : H)) ∧
      (∀ m n, ⟪(φ m : H), (ψ n : H)⟫_ℂ = if m = n then (Real.sqrt (lam n) : ℂ) else 0)) ↔
    (Nonempty (HilbertBasis ℕ ℂ U) ∧ Nonempty (HilbertBasis ℕ ℂ V) ∧
      Nonempty (↥(U ⊓ Vᗮ) ≃ₗᵢ[ℂ] ↥(V ⊓ Uᗮ))) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨φ, ψ, lam, -, hφ, hψ, -⟩
    obtain ⟨bU₀⟩ := U.hilbertBasis_zero_eigenspace_of_eigenbasis V φ hφ
    obtain ⟨bV₀⟩ := V.hilbertBasis_zero_eigenspace_of_eigenbasis U ψ hψ
    exact ⟨⟨φ⟩, ⟨ψ⟩, ⟨bU₀.repr.trans bV₀.repr.symm⟩⟩
  · rintro ⟨⟨bU⟩, -, ⟨e₀⟩⟩
    have : CompleteSpace U := U.completeSpace_coe_of_hasOrthogonalProjection
    have : CompleteSpace V := V.completeSpace_coe_of_hasOrthogonalProjection
    have : CompleteSpace ↥(U ⊓ Vᗮ) :=
      (U.isClosed_inf_orthogonal_self V).isComplete.completeSpace_coe
    obtain ⟨ι₁, hdec₁, φ₁, ψ₁, lam₁, hlam₁, hφ₁, hψ₁, -, -, hcross₁⟩ :=
      U.exists_hilbertBasis_singularPair_of_isCompactOperator V hK
    obtain ⟨ι₀, φ₀, -⟩ := exists_hilbertBasis ℂ ↥(U ⊓ Vᗮ)
    let ψ₀ : HilbertBasis ι₀ ℂ ↥(V ⊓ Uᗮ) := φ₀.mapₗᵢ e₀
    let Φ_sum : HilbertBasis (ι₁ ⊕ ι₀) ℂ U := sumSubspaceHilbertBasis U V φ₁ φ₀
    let Ψ_sum : HilbertBasis (ι₁ ⊕ ι₀) ℂ V := sumSubspaceHilbertBasis V U ψ₁ ψ₀
    let Λ : ι₁ ⊕ ι₀ → ℝ := Sum.elim lam₁ (fun _ ↦ 0)
    obtain ⟨σ⟩ := nonempty_nat_equiv_of_hilbertBasis bU Φ_sum
    refine ⟨reindexHilbertBasis Φ_sum σ, reindexHilbertBasis Ψ_sum σ, fun n ↦ Λ (σ n),
      fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_, fun m n ↦ ?_⟩
    · dsimp only; rcases hσ : σ n with i | k
      · exact ⟨(hlam₁ i).1.le, (hlam₁ i).2⟩
      · exact ⟨le_rfl, zero_le_one⟩
    · dsimp only; rw [reindexHilbertBasis_apply]; rcases hσ : σ n with i | k
      · rw [sumSubspaceHilbertBasis_inl]; exact hφ₁ i
      · rw [sumSubspaceHilbertBasis_inr]
        simp [(U.slepianOp_eq_zero_iff_of_mem V (φ₀ k).2.1).2 (φ₀ k).2.2, Λ]
    · dsimp only; rw [reindexHilbertBasis_apply]; rcases hσ : σ n with i | k
      · rw [sumSubspaceHilbertBasis_inl]; exact hψ₁ i
      · rw [sumSubspaceHilbertBasis_inr]
        simp [(V.slepianOp_eq_zero_iff_of_mem U (ψ₀ k).2.1).2 (ψ₀ k).2.2, Λ]
    · dsimp only; rw [reindexHilbertBasis_apply, reindexHilbertBasis_apply]
      by_cases hmn : m = n
      · subst hmn; simp only [↓reduceIte]; rcases hσ : σ m with i | k
        · rw [sumSubspaceHilbertBasis_inl, sumSubspaceHilbertBasis_inl, hcross₁ i i]; simp [Λ]
        · rw [sumSubspaceHilbertBasis_inr, sumSubspaceHilbertBasis_inr]
          simp [inner_right_of_mem_orthogonal (φ₀ k).2.1 (ψ₀ k).2.2, Λ]
      · simp only [hmn, ↓reduceIte]
        have hne : σ m ≠ σ n := σ.injective.ne hmn
        rcases hσm : σ m with i | k <;> rcases hσn : σ n with j | l
        · rw [hσm, hσn] at hne
          rw [sumSubspaceHilbertBasis_inl, sumSubspaceHilbertBasis_inl, hcross₁ i j]
          simp [show i ≠ j from fun h ↦ hne (congrArg Sum.inl h)]
        · rw [sumSubspaceHilbertBasis_inl, sumSubspaceHilbertBasis_inr]
          exact inner_right_of_mem_orthogonal (φ₁ i).2.2 (ψ₀ l).2.2
        · rw [sumSubspaceHilbertBasis_inr, sumSubspaceHilbertBasis_inl]
          exact inner_left_of_mem_orthogonal (ψ₁ j).2.2 (φ₀ k).2.2
        · rw [sumSubspaceHilbertBasis_inr, sumSubspaceHilbertBasis_inr]
          exact inner_right_of_mem_orthogonal (φ₀ k).2.1 (ψ₀ l).2.2

end CompactSingularDecomp

/-! ### Hilbert–Schmidt trace formula for Slepian eigenbases -/

section HilbertSchmidtTrace

variable {H ι κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (U V : Submodule ℂ H) [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]

private theorem hilbertSchmidtEnergy_subtypeL_eq_tsum (φ : HilbertBasis ι ℂ U) {lam : ι → ℝ}
    (hφ : ∀ i, U.slepianOp V (φ i : H) = (lam i : ℂ) • (φ i : H)) :
    ((V.starProjection.comp U.starProjection).comp U.subtypeL).hilbertSchmidtEnergy φ =
      ∑' i, ENNReal.ofReal (lam i) := by
  rw [ContinuousLinearMap.hilbertSchmidtEnergy_def]
  refine tsum_congr fun i ↦ ?_
  rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, ← ofReal_norm,
    ← ENNReal.ofReal_pow (norm_nonneg _), U.sq_norm_starProjection_eq_eigenvalue V φ hφ i]

variable [CompleteSpace H]

/-- **Hilbert–Schmidt energy trace identity in $\mathbb{R}_{\ge 0}^\infty$**:
$E_b(P_V P_U) = \sum_i \mathrm{ofReal}(\lambda_i)$. -/
theorem hilbertSchmidtEnergy_starProjection_comp_eq_tsum (φ : HilbertBasis ι ℂ U) {lam : ι → ℝ}
    (hφ : ∀ i, U.slepianOp V (φ i : H) = (lam i : ℂ) • (φ i : H)) (b : HilbertBasis κ ℂ H) :
    (V.starProjection.comp U.starProjection).hilbertSchmidtEnergy b =
      ∑' i, ENNReal.ofReal (lam i) := by
  have : CompleteSpace U := U.completeSpace_coe_of_hasOrthogonalProjection
  have hadj : U.orthogonalProjectionOnto.adjoint = U.subtypeL :=
    ((ContinuousLinearMap.eq_adjoint_iff U.subtypeL U.orthogonalProjectionOnto).2 fun u x ↦ by
      change ⟪(u : H), x⟫_ℂ = ⟪(u : H), U.starProjection x⟫_ℂ
      rw [← U.inner_starProjection_left_eq_right, starProjection_eq_self_iff.2 u.2]).symm
  have hfact : V.starProjection.comp U.starProjection =
      ((V.starProjection.comp U.starProjection).comp U.subtypeL).comp
        U.orthogonalProjectionOnto := by
    ext x; simp [starProjection_eq_self_iff.2 (U.starProjection_apply_mem x)]
  rw [hfact, ContinuousLinearMap.hilbertSchmidtEnergy_comp_coisometry _ _
    (fun u ↦ by rw [hadj]; rfl) b φ, U.hilbertSchmidtEnergy_subtypeL_eq_tsum V φ hφ]

/-- **Hilbert–Schmidt trace formula (ambient energy form)**: when $E_b(P_V P_U) < \infty$,
$(\lambda_i)$ is summable and $\sum_i \lambda_i = \|P_V P_U\|_{\mathrm{HS}}^2$. -/
theorem summable_and_tsum_eq_sq_hilbertSchmidtNorm_of_slepianOp (φ : HilbertBasis ι ℂ U)
    {lam : ι → ℝ} (hφ : ∀ i, U.slepianOp V (φ i : H) = (lam i : ℂ) • (φ i : H))
    {b : HilbertBasis κ ℂ H}
    (hfin : (V.starProjection.comp U.starProjection).hilbertSchmidtEnergy b ≠ ⊤) :
    Summable lam ∧
      ∑' i, lam i = (V.starProjection.comp U.starProjection).hilbertSchmidtNorm ^ 2 := by
  have hcol : ∀ i : ι,
      ‖((V.starProjection.comp U.starProjection).comp U.subtypeL) (φ i)‖ ^ 2 = lam i :=
    fun i ↦ U.sq_norm_starProjection_eq_eigenvalue V φ hφ i
  have hnn : ∀ i : ι, 0 ≤ lam i := fun i ↦ hcol i ▸ sq_nonneg _
  have hfin_sub :
      ((V.starProjection.comp U.starProjection).comp U.subtypeL).hilbertSchmidtEnergy φ ≠ ⊤ := by
    rwa [U.hilbertSchmidtEnergy_subtypeL_eq_tsum V φ hφ,
      ← U.hilbertSchmidtEnergy_starProjection_comp_eq_tsum V φ hφ b]
  have hsum : Summable lam := by
    simpa only [hcol] using (((V.starProjection.comp U.starProjection).comp
      U.subtypeL).hilbertSchmidtEnergy_ne_top_iff_summable φ).1 hfin_sub
  exact ⟨hsum, by rw [(V.starProjection.comp U.starProjection).sq_hilbertSchmidtNorm b,
    U.hilbertSchmidtEnergy_starProjection_comp_eq_tsum V φ hφ b,
    ← ENNReal.ofReal_tsum_of_nonneg hnn hsum, ENNReal.toReal_ofReal (tsum_nonneg hnn)]⟩

/-- **Hilbert–Schmidt trace formula (restricted energy form)** when
$E_\varphi((P_V P_U)|_U) < \infty$. -/
theorem summable_and_tsum_eq_sq_hilbertSchmidtNorm_of_subtypeL (φ : HilbertBasis ι ℂ U)
    {lam : ι → ℝ} (hφ : ∀ i, U.slepianOp V (φ i : H) = (lam i : ℂ) • (φ i : H))
    (hfin :
      ((V.starProjection.comp U.starProjection).comp U.subtypeL).hilbertSchmidtEnergy φ ≠ ⊤) :
    Summable lam ∧
      ∑' i, lam i = (V.starProjection.comp U.starProjection).hilbertSchmidtNorm ^ 2 := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℂ H
  refine U.summable_and_tsum_eq_sq_hilbertSchmidtNorm_of_slepianOp V φ hφ (b := b) ?_
  rwa [U.hilbertSchmidtEnergy_starProjection_comp_eq_tsum V φ hφ b,
    ← U.hilbertSchmidtEnergy_subtypeL_eq_tsum V φ hφ]

end HilbertSchmidtTrace

/-! ### standard Lean axioms sharpness counterexamples -/

section SharpnessCounterexamples

open MeasureTheory

private theorem starProjection_range_linearIsometry {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (J : E →ₗᵢ[ℂ] F) [(LinearMap.range J.toLinearMap).HasOrthogonalProjection] (y : F) :
    (LinearMap.range J.toLinearMap).starProjection y =
      J (J.toContinuousLinearMap.adjoint y) := by
  refine eq_starProjection_of_mem_orthogonal ⟨J.toContinuousLinearMap.adjoint y, rfl⟩ ?_
  rw [Submodule.mem_orthogonal']; rintro _ ⟨x, rfl⟩
  change ⟪y - J (J.toContinuousLinearMap.adjoint y), J.toContinuousLinearMap x⟫_ℂ = 0
  rw [inner_sub_left, ← ContinuousLinearMap.adjoint_inner_left,
    LinearIsometry.coe_toContinuousLinearMap, J.inner_map_map, sub_self]

private theorem withLp_two_norm_sq {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (a : E) (b : F) :
    ‖WithLp.toLp 2 (a, b)‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  simpa only [inner_self_eq_norm_sq, map_add, WithLp.ofLp_toLp] using
    congrArg RCLike.re (WithLp.prod_inner_apply (𝕜 := ℂ)
      (WithLp.toLp 2 (a, b)) (WithLp.toLp 2 (a, b)))

private theorem ae_restrict_Icc_ne (r : ℝ) :
    ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)), x ≠ r := by
  rw [ae_iff]; rw [show {x : ℝ | ¬x ≠ r} = {r} by ext x; simp]
  exact le_antisymm ((Measure.restrict_apply_le _ _).trans_eq Real.volume_singleton) zero_le

private theorem memLp_top_unitIcc_ofReal {g : ℝ → ℝ} (hg : Continuous g)
    (hb : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g x ∧ g x ≤ 1) :
    MemLp (fun x : ℝ ↦ (g x : ℂ)) ∞ (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  memLp_top_of_bound (Complex.continuous_ofReal.comp hg).aestronglyMeasurable 1
    ((ae_restrict_mem measurableSet_Icc).mono fun x hx ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hb x hx).1]; exact (hb x hx).2)

private theorem adjoint_mulOp_ofReal {μ : Measure ℝ} {g : ℝ → ℝ}
    (hg : MemLp (fun x ↦ (g x : ℂ)) ∞ μ) :
    (Lp.multiplicationOperator (E := ℂ) (hg.toLp _)).adjoint =
      Lp.multiplicationOperator (E := ℂ) (hg.toLp _) := by
  rw [Lp.adjoint_multiplicationOperator]; congr 1; apply Lp.ext
  filter_upwards [Lp.coeFn_star (hg.toLp _), hg.coeFn_toLp] with x hst hx
  rw [hst, Pi.star_apply, hx, RCLike.star_def, Complex.conj_ofReal]

/-- **Sharpness of compactness**: on $L^2([0, 1], \mathbb{C}) \oplus_2 L^2([0, 1], \mathbb{C})$,
there exist closed nontrivial subspaces $U, V$ with $U \cap V^\perp = \bot = V \cap U^\perp$ such
that $P_V P_U$ is not compact, $A_{U,V}$ has no nonzero eigenvectors in $U$, and $U$ admits no
$\mathbb{N}$-indexed Hilbert basis of eigenvectors of $A_{U,V}$. -/
theorem exists_unitIcc_prod_slepianOp_no_eigenvector :
    let μ := MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)
    let L := Lp ℂ 2 μ
    let H := WithLp 2 (L × L)
    ∃ (U V : Submodule ℂ H) (_hU : U.HasOrthogonalProjection) (_hV : V.HasOrthogonalProjection),
      Nontrivial U ∧ Nontrivial V ∧ U ⊓ Vᗮ = ⊥ ∧ V ⊓ Uᗮ = ⊥ ∧
      ¬ IsCompactOperator (V.starProjection.comp U.starProjection) ∧
      (∀ u ∈ U, ∀ c : ℂ, U.slepianOp V u = c • u → u = 0) ∧
      ¬ ∃ (φ : HilbertBasis ℕ ℂ U) (lam : ℕ → ℝ),
          ∀ n, U.slepianOp V (φ n : H) = (lam n : ℂ) • (φ n : H) := by
  intro μ L H
  have hIcc : ∀ᵐ x ∂μ, x ∈ Set.Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
  have hs₁ := memLp_top_unitIcc_ofReal Real.continuous_sqrt
    fun x hx ↦ ⟨Real.sqrt_nonneg x, Real.sqrt_le_one.2 hx.2⟩
  have hs₂ := memLp_top_unitIcc_ofReal (g := fun x : ℝ ↦ Real.sqrt (1 - x))
    (Real.continuous_sqrt.comp (continuous_const.sub continuous_id))
    fun x hx ↦ ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.2 (by linarith [hx.1])⟩
  have hs₀ := memLp_top_unitIcc_ofReal continuous_id fun _ hx ↦ hx
  let M₁ : L →L[ℂ] L := Lp.multiplicationOperator (E := ℂ) (hs₁.toLp _)
  let M₂ : L →L[ℂ] L := Lp.multiplicationOperator (E := ℂ) (hs₂.toLp _)
  let M₀ : L →L[ℂ] L := Lp.multiplicationOperator (E := ℂ) (hs₀.toLp _)
  have hM₁_adj : M₁.adjoint = M₁ := adjoint_mulOp_ofReal hs₁
  have hM₂_adj : M₂.adjoint = M₂ := adjoint_mulOp_ofReal hs₂
  have hM₁_sq : M₁ ∘L M₁ = M₀ := by
    rw [Lp.multiplicationOperator_comp_multiplicationOperator]; congr 1; apply Lp.ext
    filter_upwards [Lp.coeFn_mul (hs₁.toLp _) (hs₁.toLp _), hs₁.coeFn_toLp, hs₀.coeFn_toLp, hIcc]
      with x hm hx₁ hx₀ hx
    rw [hm, Pi.mul_apply, hx₁, hx₀]; exact_mod_cast Real.mul_self_sqrt hx.1
  have hsum_id : M₁ ∘L M₁ + M₂ ∘L M₂ = ContinuousLinearMap.id ℂ L := by
    rw [Lp.multiplicationOperator_comp_multiplicationOperator,
      Lp.multiplicationOperator_comp_multiplicationOperator, ← Lp.multiplicationOperator_add]
    have hae_one : hs₁.toLp _ * hs₁.toLp _ + hs₂.toLp _ * hs₂.toLp _ =ᵐ[μ] fun _ ↦ (1 : ℂ) := by
      filter_upwards [Lp.coeFn_add (hs₁.toLp _ * hs₁.toLp _) (hs₂.toLp _ * hs₂.toLp _),
        Lp.coeFn_mul (hs₁.toLp _) (hs₁.toLp _), Lp.coeFn_mul (hs₂.toLp _) (hs₂.toLp _),
        hs₁.coeFn_toLp, hs₂.coeFn_toLp, hIcc] with x hadd hm1 hm2 hx1 hx2 hx
      rw [hadd, Pi.add_apply, hm1, hm2, Pi.mul_apply, Pi.mul_apply, hx1, hx2]
      exact_mod_cast (show Real.sqrt x * Real.sqrt x + Real.sqrt (1 - x) * Real.sqrt (1 - x) = 1
        by rw [Real.mul_self_sqrt hx.1, Real.mul_self_sqrt (by linarith [hx.2])]; ring)
    rw [Lp.multiplicationOperator_of_ae_eq_const hae_one, one_smul]
  let J_U : L →ₗᵢ[ℂ] H :=
    { toFun f := WithLp.toLp 2 (f, 0)
      map_add' f g := (WithLp.equiv 2 (L × L)).injective (Prod.ext rfl (add_zero (0 : L)).symm)
      map_smul' c f := (WithLp.equiv 2 (L × L)).injective (Prod.ext rfl (smul_zero c).symm)
      norm_map' f := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <| by
        change ‖WithLp.toLp 2 (f, (0 : L))‖ ^ 2 = ‖f‖ ^ 2
        rw [withLp_two_norm_sq, norm_zero, zero_pow two_ne_zero, add_zero] }
  let J_V : L →ₗᵢ[ℂ] H :=
    { toFun f := WithLp.toLp 2 (M₁ f, M₂ f)
      map_add' f g :=
        (WithLp.equiv 2 (L × L)).injective (Prod.ext (map_add M₁ f g) (map_add M₂ f g))
      map_smul' c f :=
        (WithLp.equiv 2 (L × L)).injective (Prod.ext (map_smul M₁ c f) (map_smul M₂ c f))
      norm_map' f := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <| by
        change ‖WithLp.toLp 2 (M₁ f, M₂ f)‖ ^ 2 = ‖f‖ ^ 2; rw [withLp_two_norm_sq]
        have hinner : ⟪M₁ f, M₁ f⟫_ℂ + ⟪M₂ f, M₂ f⟫_ℂ = ⟪f, f⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_right,
            ← ContinuousLinearMap.adjoint_inner_right, hM₁_adj, hM₂_adj, ← inner_add_right]
          exact congrArg (⟪f, ·⟫_ℂ) (DFunLike.congr_fun hsum_id f)
        simpa only [map_add, inner_self_eq_norm_sq] using congrArg RCLike.re hinner }
  have hJU_adj : ∀ z : H, J_U.toContinuousLinearMap.adjoint z = z.ofLp.1 := fun z ↦
    ext_inner_left ℂ fun f ↦ by
      rw [ContinuousLinearMap.adjoint_inner_right]
      change ⟪WithLp.toLp 2 (f, (0 : L)), z⟫_ℂ = ⟪f, z.ofLp.1⟫_ℂ
      rw [WithLp.prod_inner_apply]; simp
  have hJV_adj : ∀ z : H, J_V.toContinuousLinearMap.adjoint z = M₁ z.ofLp.1 + M₂ z.ofLp.2 :=
    fun z ↦ ext_inner_left ℂ fun f ↦ by
      rw [ContinuousLinearMap.adjoint_inner_right]
      change ⟪WithLp.toLp 2 (M₁ f, M₂ f), z⟫_ℂ = ⟪f, M₁ z.ofLp.1 + M₂ z.ofLp.2⟫_ℂ
      rw [WithLp.prod_inner_apply, WithLp.ofLp_toLp, inner_add_right, ← hM₁_adj, ← hM₂_adj,
        ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
        hM₁_adj, hM₂_adj]
  let U : Submodule ℂ H := LinearMap.range J_U.toLinearMap
  let V : Submodule ℂ H := LinearMap.range J_V.toLinearMap
  have : CompleteSpace U := J_U.isometry.isUniformInducing.isComplete_range.completeSpace_coe
  have : CompleteSpace V := J_V.isometry.isUniformInducing.isComplete_range.completeSpace_coe
  let hU : U.HasOrthogonalProjection := .ofCompleteSpace U
  let hV : V.HasOrthogonalProjection := .ofCompleteSpace V
  have hslep_JU : ∀ f : L, U.slepianOp V (J_U f) = J_U (M₀ f) := fun f ↦ by
    have hPU : U.starProjection (J_U f) = J_U f :=
      starProjection_eq_self_iff.2 (show J_U f ∈ U from ⟨f, rfl⟩)
    have hPV : V.starProjection (J_U f) = WithLp.toLp 2 (M₀ f, M₂ (M₁ f)) := by
      rw [starProjection_range_linearIsometry J_V, hJV_adj]
      change WithLp.toLp 2 (M₁ (M₁ f + M₂ 0), M₂ (M₁ f + M₂ 0)) = _
      have hM₁2 : M₁ (M₁ f) = M₀ f := DFunLike.congr_fun hM₁_sq f
      rw [map_zero, add_zero, hM₁2]
    rw [slepianOp_apply, hPU, hPV, starProjection_range_linearIsometry J_U, hJU_adj]
  have hno_eig : ∀ u ∈ U, ∀ c : ℂ, U.slepianOp V u = c • u → u = 0 := by
    rintro _ ⟨f, rfl⟩ c hc
    change J_U f = 0; change U.slepianOp V (J_U f) = c • J_U f at hc
    rw [hslep_JU f, ← map_smul] at hc
    have hMf : M₀ f = c • f := J_U.injective hc
    have hf0 : f = 0 := Lp.ext <| by
      filter_upwards [Lp.multiplicationOperator_ae (hs₀.toLp _) f, hs₀.coeFn_toLp,
        Lp.coeFn_smul c f, Lp.coeFn_zero ℂ 2 μ, ae_restrict_Icc_ne c.re] with x hmul hx0 hsm hz hne
      have heq : (x : ℂ) * f x = c * f x := by
        have h : (M₀ f) x = (c • f) x := by rw [hMf]
        rwa [hmul, hx0, hsm, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at h
      have hne_c : (x : ℂ) - c ≠ 0 := fun h0 ↦ hne (by
        simpa using sub_eq_zero.1 (congrArg Complex.re h0))
      rw [hz, Pi.zero_apply]
      exact (mul_eq_zero.1 (by linear_combination heq : ((x : ℂ) - c) * f x = 0)).resolve_left hne_c
    rw [hf0, map_zero]
  have hkerU : U ⊓ Vᗮ = ⊥ := (Submodule.eq_bot_iff _).2 fun u hu ↦
    hno_eig u hu.1 0 (by rw [(U.slepianOp_eq_zero_iff_of_mem V hu.1).2 hu.2, zero_smul])
  have hkerV : V ⊓ Uᗮ = ⊥ := (Submodule.eq_bot_iff _).2 fun v hv ↦ by
    rcases hv with ⟨⟨f, rfl⟩, hvU⟩; change J_V f = 0
    have hPU0 : U.starProjection (J_V f) = 0 := U.starProjection_apply_eq_zero_iff.2 hvU
    rw [starProjection_range_linearIsometry J_U, hJU_adj, ← map_zero J_U] at hPU0
    have hM₁f : M₁ f = 0 := J_U.injective hPU0
    have hf0 : f = 0 := Lp.ext <| by
      filter_upwards [Lp.multiplicationOperator_ae (hs₁.toLp _) f, hs₁.coeFn_toLp,
        Lp.coeFn_zero ℂ 2 μ, hIcc, ae_restrict_Icc_ne 0] with x hmul hx1 hz hx hne0
      have h0x : (M₁ f) x = 0 := by rw [hM₁f]; exact hz
      rw [hmul, hx1, smul_eq_mul] at h0x
      have hsq_ne : (Real.sqrt x : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (lt_of_le_of_ne hx.1 hne0.symm)).ne'
      rw [hz, Pi.zero_apply]; exact (mul_eq_zero.1 h0x).resolve_left hsq_ne
    rw [hf0, map_zero]
  have hμ_univ : μ Set.univ = 1 := by simp [μ, Real.volume_Icc]
  let oneL : L := indicatorConstLp 2 MeasurableSet.univ (by rw [hμ_univ]; simp) (1 : ℂ)
  have hone_ne : oneL ≠ 0 := fun h0 ↦ by
    have hn : ‖oneL‖ = 1 := by
      rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top]; simp [Measure.real, hμ_univ]
    simp [h0] at hn
  have hU_nontriv : Nontrivial U := ⟨⟨0, ⟨J_U oneL, ⟨oneL, rfl⟩⟩, fun h ↦ hone_ne
    (J_U.injective (by simpa using (congrArg Subtype.val h).symm))⟩⟩
  have hV_nontriv : Nontrivial V := ⟨⟨0, ⟨J_V oneL, ⟨oneL, rfl⟩⟩, fun h ↦ hone_ne
    (J_V.injective (by simpa using (congrArg Subtype.val h).symm))⟩⟩
  have hnot_comp : ¬ IsCompactOperator (V.starProjection.comp U.starProjection) := fun hK ↦ by
    obtain ⟨ι, _, φ, _, lam, _, hφ, -⟩ :=
      U.exists_hilbertBasis_singularPair_of_isCompactOperator V hK
    have hU₁_eq : (U ⊓ Vᗮ)ᗮ ⊓ U = U := le_antisymm inf_le_right <| le_inf
      (fun u _ ↦ (Submodule.mem_orthogonal' _ u).2 fun y hy ↦ by
        rw [hkerU] at hy; rw [(Submodule.mem_bot ℂ).1 hy, inner_zero_right]) le_rfl
    have hne_ι : Nonempty ι := by
      by_contra hempty; rw [not_nonempty_iff] at hempty
      have hsub : Subsingleton ↥((U ⊓ Vᗮ)ᗮ ⊓ U) := φ.repr.toEquiv.subsingleton
      rw [hU₁_eq] at hsub; exact not_subsingleton U hsub
    obtain ⟨i₀⟩ := hne_ι
    exact φ.orthonormal.ne_zero i₀
      (Subtype.ext (hno_eig (φ i₀ : H) (φ i₀).2.2 (lam i₀ : ℂ) (hφ i₀)))
  exact ⟨U, V, hU, hV, hU_nontriv, hV_nontriv, hkerU, hkerV, hnot_comp, hno_eig,
    fun ⟨φ, lam, hφ⟩ ↦ φ.orthonormal.ne_zero 0
      (Subtype.ext (hno_eig (φ 0 : H) (φ 0).2 (lam 0 : ℂ) (hφ 0)))⟩

private theorem orthonormal_tilted_family {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {e : ℕ → H} (he : Orthonormal ℂ e) {a b : ℕ → ℝ} (hab : ∀ n, a n ^ 2 + b n ^ 2 = 1) :
    Orthonormal ℂ ((fun k ↦ Nat.casesOn k (e 0)
      fun n ↦ (a n : ℂ) • e (2 * n + 1) + (b n : ℂ) • e (2 * n + 2)) : ℕ → H) := by
  have he_ite := orthonormal_iff_ite.1 he
  rw [orthonormal_iff_ite]; intro i j
  rcases i with _ | m <;> rcases j with _ | n
  · simpa using he_ite 0 0
  · change ⟪e 0, (a n : ℂ) • e (2 * n + 1) + (b n : ℂ) • e (2 * n + 2)⟫_ℂ = 0
    rw [inner_add_right, inner_smul_right, inner_smul_right, he_ite, he_ite]; simp
  · change ⟪(a m : ℂ) • e (2 * m + 1) + (b m : ℂ) • e (2 * m + 2), e 0⟫_ℂ = 0
    rw [inner_add_left, inner_smul_left, inner_smul_left, he_ite, he_ite]; simp
  · change ⟪(a m : ℂ) • e (2 * m + 1) + (b m : ℂ) • e (2 * m + 2),
      (a n : ℂ) • e (2 * n + 1) + (b n : ℂ) • e (2 * n + 2)⟫_ℂ = if m + 1 = n + 1 then 1 else 0
    rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_left,
      inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right, inner_smul_right,
      inner_smul_right, Complex.conj_ofReal, Complex.conj_ofReal, he_ite, he_ite, he_ite, he_ite]
    by_cases hmn : m = n
    · subst hmn
      have h1 : 2 * m + 1 ≠ 2 * m + 2 := by omega
      have h2 : 2 * m + 2 ≠ 2 * m + 1 := by omega
      simp only [↓reduceIte, h1, h2, mul_one, mul_zero, add_zero, zero_add]
      norm_cast; linear_combination hab m
    · have h1 : 2 * m + 1 ≠ 2 * n + 1 := by omega
      have h2 : 2 * m + 1 ≠ 2 * n + 2 := by omega
      have h3 : 2 * m + 2 ≠ 2 * n + 1 := by omega
      have h4 : 2 * m + 2 ≠ 2 * n + 2 := by omega
      have h5 : m + 1 ≠ n + 1 := by omega
      simp only [h1, h2, h3, h4, h5, ↓reduceIte, mul_zero, add_zero]

/-- **Sharpness of defect-kernel unitary equivalence**: on $\ell^2(\mathbb{N}, \mathbb{C})$, there
exist closed subspaces $U, V$ each admitting an $\mathbb{N}$-indexed Hilbert basis such that
$P_V P_U$ is compact, $U \cap V^\perp = \bot$, and $V \cap U^\perp \ne \bot$, with no shared
$\mathbb{N}$-indexed eigenvalue sequence $(\lambda_n)_{n \in \mathbb{N}}$. -/
theorem exists_lp_compact_slepianOp_mismatched_ker_no_nat_basis :
    let H := lp (fun _ : ℕ ↦ ℂ) 2
    ∃ (U V : Submodule ℂ H) (_hU : U.HasOrthogonalProjection) (_hV : V.HasOrthogonalProjection),
      Nonempty (HilbertBasis ℕ ℂ U) ∧ Nonempty (HilbertBasis ℕ ℂ V) ∧
      IsCompactOperator (V.starProjection.comp U.starProjection) ∧
      U ⊓ Vᗮ = ⊥ ∧ V ⊓ Uᗮ ≠ ⊥ ∧
      ¬ ∃ (φ : HilbertBasis ℕ ℂ U) (ψ : HilbertBasis ℕ ℂ V) (lam : ℕ → ℝ),
          (∀ n, U.slepianOp V (φ n : H) = (lam n : ℂ) • (φ n : H)) ∧
          (∀ n, V.slepianOp U (ψ n : H) = (lam n : ℂ) • (ψ n : H)) := by
  intro H
  let b₀ : HilbertBasis ℕ ℂ H := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ H)
  let e : ℕ → H := ⇑b₀; have he : Orthonormal ℂ e := b₀.orthonormal
  have he_ite := orthonormal_iff_ite.1 he
  let a : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2); let b : ℕ → ℝ := fun n ↦ Real.sqrt (1 - a n ^ 2)
  have ha_pos : ∀ n : ℕ, 0 < a n := fun n ↦ by dsimp [a]; positivity
  have hb_sq : ∀ n : ℕ, a n ^ 2 + b n ^ 2 = 1 := fun n ↦ by
    have ha_half : a n ≤ 1 / 2 := one_div_le_one_div_of_le (by positivity) (by linarith)
    dsimp [b]; rw [Real.sq_sqrt (by nlinarith [ha_pos n, ha_half])]; ring
  let u : ℕ → H := fun n ↦ e (2 * n + 1)
  have hu : Orthonormal ℂ u := he.comp _ fun _ _ h ↦ by omega
  let v : ℕ → H := fun k ↦
    Nat.casesOn k (e 0) fun n ↦ (a n : ℂ) • e (2 * n + 1) + (b n : ℂ) • e (2 * n + 2)
  have hv : Orthonormal ℂ v := orthonormal_tilted_family he hb_sq
  let J_U : H →ₗᵢ[ℂ] H := hu.orthogonalFamily.linearIsometry
  let J_V : H →ₗᵢ[ℂ] H := hv.orthogonalFamily.linearIsometry
  let U : Submodule ℂ H := LinearMap.range J_U.toLinearMap
  let V : Submodule ℂ H := LinearMap.range J_V.toLinearMap
  have : CompleteSpace U := J_U.isometry.isUniformInducing.isComplete_range.completeSpace_coe
  have : CompleteSpace V := J_V.isometry.isUniformInducing.isComplete_range.completeSpace_coe
  let hU : U.HasOrthogonalProjection := .ofCompleteSpace U
  let hV : V.HasOrthogonalProjection := .ofCompleteSpace V
  let bU : HilbertBasis ℕ ℂ U := b₀.mapₗᵢ J_U.equivRange
  let bV : HilbertBasis ℕ ℂ V := b₀.mapₗᵢ J_V.equivRange
  have hb0_eq : ∀ k : ℕ, b₀ k = lp.single 2 k (1 : ℂ) := fun k ↦ by
    rw [← b₀.repr_symm_single k]; rfl
  have hbU_val : ∀ n : ℕ, (bU n : H) = u n := fun n ↦ by
    rw [HilbertBasis.mapₗᵢ_apply, LinearIsometry.equivRange_apply_coe, hb0_eq n,
      OrthogonalFamily.linearIsometry_apply_single, LinearIsometry.toSpanSingleton_apply, one_smul]
  have hbV_val : ∀ k : ℕ, (bV k : H) = v k := fun k ↦ by
    rw [HilbertBasis.mapₗᵢ_apply, LinearIsometry.equivRange_apply_coe, hb0_eq k,
      OrthogonalFamily.linearIsometry_apply_single, LinearIsometry.toSpanSingleton_apply, one_smul]
  have hPV_un : ∀ n : ℕ, V.starProjection (u n) = (a n : ℂ) • v (n + 1) := fun n ↦ by
    have hv_mem : (a n : ℂ) • v (n + 1) ∈ V := by
      rw [← hbV_val (n + 1)]; exact V.smul_mem _ (bV (n + 1)).2
    refine eq_starProjection_of_mem_orthogonal hv_mem ((Submodule.mem_orthogonal' _ _).2 fun y hy ↦
      bV.inner_eq_zero_of_forall_inner_eq_zero (fun k ↦ ?_) hy)
    rw [hbV_val, inner_sub_left, inner_smul_left, Complex.conj_ofReal]
    rcases k with _ | m
    · change ⟪e (2 * n + 1), e 0⟫_ℂ - (a n : ℂ) * ⟪v (n + 1), v 0⟫_ℂ = 0
      rw [he_ite, orthonormal_iff_ite.1 hv (n + 1) 0]; simp
    · by_cases hmn : m = n
      · subst hmn
        have hv_norm : ⟪v (m + 1), v (m + 1)⟫_ℂ = 1 := by
          simpa using orthonormal_iff_ite.1 hv (m + 1) (m + 1)
        have h12 : 2 * m + 1 ≠ 2 * m + 2 := by omega
        have huv : ⟪u m, v (m + 1)⟫_ℂ = (a m : ℂ) := by
          change ⟪e (2 * m + 1), (a m : ℂ) • e (2 * m + 1) + (b m : ℂ) • e (2 * m + 2)⟫_ℂ = _
          rw [inner_add_right, inner_smul_right, inner_smul_right, he_ite, he_ite,
            ite_eq_left rfl, ite_eq_right h12, mul_one, mul_zero, add_zero]
        rw [huv, hv_norm, mul_one, sub_self]
      · have hnm : n ≠ m := Ne.symm hmn
        have h1 : 2 * n + 1 ≠ 2 * m + 1 := by omega
        have h2 : 2 * n + 1 ≠ 2 * m + 2 := by omega
        have hv_orth : ⟪v (n + 1), v (m + 1)⟫_ℂ = 0 := by
          simpa [hnm] using orthonormal_iff_ite.1 hv (n + 1) (m + 1)
        rw [hv_orth, mul_zero, sub_zero]
        change ⟪e (2 * n + 1), (a m : ℂ) • e (2 * m + 1) + (b m : ℂ) • e (2 * m + 2)⟫_ℂ = 0
        rw [inner_add_right, inner_smul_right, inner_smul_right, he_ite, he_ite,
          ite_eq_right h1, ite_eq_right h2, mul_zero, mul_zero, add_zero]
  have hcomp : IsCompactOperator (V.starProjection.comp U.starProjection) := by
    let S : U →L[ℂ] H := V.starProjection.comp U.subtypeL
    have hsum_sq : Summable fun n : ℕ ↦ ‖S (bU n)‖ ^ 2 := by
      have hcol : ∀ n : ℕ, ‖S (bU n)‖ ^ 2 = (1 / ((n : ℝ) + 2)) ^ 2 := fun n ↦ by
        change ‖V.starProjection (bU n : H)‖ ^ 2 = _
        rw [hbU_val, hPV_un, norm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (ha_pos n), hv.1 (n + 1), mul_one]
      simp_rw [hcol]
      refine ((summable_nat_add_iff 2).2 (Real.summable_one_div_nat_pow.2 one_lt_two)).congr
        fun n ↦ ?_
      push_cast; have : (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp
    have hS_comp : IsCompactOperator S := S.isCompactOperator_of_hilbertSchmidtEnergy_ne_top
      ((S.hilbertSchmidtEnergy_ne_top_iff_summable bU).2 hsum_sq)
    have hfact : V.starProjection.comp U.starProjection = S.comp U.orthogonalProjectionOnto := by
      ext x; rfl
    rw [hfact]; exact hS_comp.comp_clm U.orthogonalProjectionOnto
  have he_even_orth : ∀ k : ℕ, e (2 * k) ∈ Uᗮ := fun k ↦
    (Submodule.mem_orthogonal' _ _).2 fun y hy ↦
      bU.inner_eq_zero_of_forall_inner_eq_zero (fun m ↦ by
        have hne : 2 * k ≠ 2 * m + 1 := by omega
        rw [hbU_val]; simpa [u, hne] using he_ite (2 * k) (2 * m + 1)) hy
  have hkerU : U ⊓ Vᗮ = ⊥ := (Submodule.eq_bot_iff _).2 fun w ⟨hwU, hwV⟩ ↦ by
    have hw_sub : (⟨w, hwU⟩ : U) = 0 := bU.repr.injective (lp.ext (funext fun n ↦ by
      rw [HilbertBasis.repr_apply_apply, map_zero, lp.coeFn_zero, Pi.zero_apply]
      change ⟪(bU n : H), w⟫_ℂ = 0; rw [hbU_val]
      have hv_w : ⟪v (n + 1), w⟫_ℂ = 0 := inner_eq_zero_symm.1
        ((Submodule.mem_orthogonal' _ w).1 hwV _ (by rw [← hbV_val (n + 1)]; exact (bV (n + 1)).2))
      have he_w : ⟪e (2 * (n + 1)), w⟫_ℂ = 0 :=
        inner_left_of_mem_orthogonal hwU (he_even_orth (n + 1))
      change ⟪(a n : ℂ) • u n + (b n : ℂ) • e (2 * (n + 1)), w⟫_ℂ = 0 at hv_w
      rw [inner_add_left, inner_smul_left, inner_smul_left, Complex.conj_ofReal,
        Complex.conj_ofReal, he_w, mul_zero, add_zero] at hv_w
      exact (mul_eq_zero.1 hv_w).resolve_left (Complex.ofReal_ne_zero.2 (ha_pos n).ne')))
    exact congrArg Subtype.val hw_sub
  have he0_V : e 0 ∈ V := by rw [show e 0 = v 0 from rfl, ← hbV_val 0]; exact (bV 0).2
  have he0_Uorth : e 0 ∈ Uᗮ := by simpa using he_even_orth 0
  have hkerV_ne : V ⊓ Uᗮ ≠ ⊥ := fun hbot ↦ he.ne_zero 0 <| by
    have hmem : e 0 ∈ V ⊓ Uᗮ := ⟨he0_V, he0_Uorth⟩
    rwa [hbot, Submodule.mem_bot] at hmem
  refine ⟨U, V, hU, hV, ⟨bU⟩, ⟨bV⟩, hcomp, hkerU, hkerV_ne, fun ⟨φ, ψ, lam, hφ, hψ⟩ ↦ ?_⟩
  obtain ⟨bU₀⟩ := U.hilbertBasis_zero_eigenspace_of_eigenbasis V φ hφ
  obtain ⟨bV₀⟩ := V.hilbertBasis_zero_eigenspace_of_eigenbasis U ψ hψ
  let e₀ : ↥(U ⊓ Vᗮ) ≃ₗᵢ[ℂ] ↥(V ⊓ Uᗮ) := bU₀.repr.trans bV₀.repr.symm
  have : Subsingleton ↥(U ⊓ Vᗮ) := by rw [hkerU]; infer_instance
  have : Subsingleton ↥(V ⊓ Uᗮ) := e₀.symm.toEquiv.subsingleton
  exact he.ne_zero 0 (congrArg Subtype.val
    (Subsingleton.elim (⟨e 0, he0_V, he0_Uorth⟩ : ↥(V ⊓ Uᗮ)) 0))

end SharpnessCounterexamples

end Submodule
