module

public import PaperLib.NumericalAnalysis.DomainDecomposition.XuZikatanovSchwarz
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Defs

import PaperLib.Analysis.InnerProductSpace.BlockOperator
import PaperLib.Analysis.InnerProductSpace.PositivePerturbation
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.RingTheory.Polynomial.Chebyshev
import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
import TauCeti.Analysis.InnerProductSpace.LaxMilgram
import TauCeti.Analysis.InnerProductSpace.QuadraticForm.Bounds

/-!
# Lions–Xu–Zikatanov Schwarz Subspace Correction for SPD Operators

Abstract Hilbert-space theory of additive and multiplicative Schwarz subspace correction for an
SPD bounded linear operator `A : V →L[ℝ] V` on a real Hilbert space `V` decomposed by closed
subspaces `S.subspace : ι → Submodule ℝ V` with `⨆ i, S.subspace i = ⊤`.

## Main declarations

* `PaperLib.NumericalAnalysis.DomainDecomposition.SubspaceSplittingSPD`: SPD operator with closed
  spanning subspaces, `energyInner`, `energyNorm`, `sqrtEquiv`, `congr`, and `localProj`.
* `PaperLib.NumericalAnalysis.DomainDecomposition.additiveSchwarz_eigenvalue_sandwich`: Lions's
  variational identity, lower Rayleigh bound `C₀⁻¹ ≤ minEnergyRayleigh additiveSchwarzOp`,
  SCS/coloring upper bounds, and `κ_A(P_ad) ≤ C₀ * ρ(E)` (reusing `symmMatrixRayleighBound` from
  `XuZikatanovSchwarz`).
* `PaperLib.NumericalAnalysis.DomainDecomposition.xuZikatanov_multiplicativeSchwarz_contraction`:
  `A`-energy Pythagorean identity, `HasUpperInteractionBound`, row-sum SCS bound, and
  Xu–Zikatanov contraction.
* Block-SPD Schur complement lemma, Chebyshev PCG bound, and `EuclideanSpace ℝ (Fin 2)` witnesses.
-/

public section

open scoped InnerProductSpace Topology Submodule

universe u v w

namespace PaperLib.NumericalAnalysis.DomainDecomposition

/-! ### 1. SPD Subspace Splitting Carrier and A-Energy Geometry -/

/-- A symmetric positive definite (SPD) bounded operator `op : V →L[ℝ] V` on a complete real
Hilbert space `V` together with a closed spanning family `subspace : ι → Submodule ℝ V`. -/
@[ext]
structure SubspaceSplittingSPD (ι : Type v) (V : Type u)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] where
  /-- The symmetric positive definite bounded linear operator `A : V →L[ℝ] V`. -/
  op : V →L[ℝ] V
  /-- Self-adjointness of the operator `op`. -/
  isSelfAdjoint : IsSelfAdjoint op
  /-- The coercivity lower bound constant `α > 0` in `α ‖u‖² ≤ ⟪A u, u⟫`. -/
  coercivity : ℝ
  /-- Positivity of the coercivity constant `coercivity`. -/
  coercivity_pos : 0 < coercivity
  /-- Coercivity estimate `coercivity * ‖u‖² ≤ ⟪op u, u⟫`. -/
  coercivity_le : ∀ u : V, coercivity * ‖u‖ ^ 2 ≤ ⟪op u, u⟫_ℝ
  /-- Family of closed linear subspaces `(V_i)_{i ∈ ι}` decomposing `V`. -/
  subspace : ι → Submodule ℝ V
  /-- Topological closedness of each component subspace `subspace i`. -/
  isClosed : ∀ i : ι, IsClosed (subspace i : Set V)
  /-- Spanning property that the submodule join `⨆ i, subspace i` equals `⊤`. -/
  iSup_eq_top : ⨆ i : ι, subspace i = ⊤

namespace SubspaceSplittingSPD
variable {ι : Type v} {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

section EnergyGeometry
variable (S : SubspaceSplittingSPD ι V)
/-- The `A`-energy inner product `⟪S.op u, v⟫_ℝ`. -/
noncomputable def energyInner (u v : V) : ℝ := ⟪S.op u, v⟫_ℝ

theorem energyInner_def (u v : V) : S.energyInner u v = ⟪S.op u, v⟫_ℝ := by rfl

theorem energyInner_symm (u v : V) : S.energyInner u v = S.energyInner v u := by
  rw [energyInner_def, energyInner_def]; nth_rw 1 [← S.isSelfAdjoint.adjoint_eq]
  rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm]

@[simp] theorem energyInner_zero_left (v : V) : S.energyInner 0 v = 0 := by simp [energyInner_def]

@[simp] theorem energyInner_zero_right (u : V) : S.energyInner u 0 = 0 := by simp [energyInner_def]

@[simp] theorem energyInner_neg_left (u v : V) :
    S.energyInner (-u) v = -S.energyInner u v := by simp [energyInner_def]

@[simp] theorem energyInner_neg_right (u v : V) :
    S.energyInner u (-v) = -S.energyInner u v := by simp [energyInner_def]

theorem energyInner_add_left (u₁ u₂ v : V) : S.energyInner (u₁ + u₂) v =
    S.energyInner u₁ v + S.energyInner u₂ v := by simp [energyInner_def, inner_add_left]

theorem energyInner_add_right (u v₁ v₂ : V) : S.energyInner u (v₁ + v₂) =
    S.energyInner u v₁ + S.energyInner u v₂ := by simp [energyInner_def, inner_add_right]

theorem energyInner_sub_left (u₁ u₂ v : V) : S.energyInner (u₁ - u₂) v =
    S.energyInner u₁ v - S.energyInner u₂ v := by simp [energyInner_def, inner_sub_left]

theorem energyInner_sub_right (u v₁ v₂ : V) : S.energyInner u (v₁ - v₂) =
    S.energyInner u v₁ - S.energyInner u v₂ := by simp [energyInner_def, inner_sub_right]

theorem energyInner_smul_left (c : ℝ) (u v : V) :
    S.energyInner (c • u) v = c * S.energyInner u v := by
  simp [energyInner_def, real_inner_smul_left]

theorem energyInner_smul_right (c : ℝ) (u v : V) :
    S.energyInner u (c • v) = c * S.energyInner u v := by
  simp [energyInner_def, real_inner_smul_right]

theorem energyInner_sum_left {κ : Type*} (s : Finset κ) (f : κ → V) (v : V) :
    S.energyInner (∑ k ∈ s, f k) v = ∑ k ∈ s, S.energyInner (f k) v := by
  simp [energyInner_def, sum_inner]

theorem energyInner_sum_right {κ : Type*} (s : Finset κ) (u : V) (f : κ → V) :
    S.energyInner u (∑ k ∈ s, f k) = ∑ k ∈ s, S.energyInner u (f k) := by
  simp [energyInner_def, inner_sum]

theorem coercivity_mul_norm_sq_le_energyInner (u : V) :
    S.coercivity * ‖u‖ ^ 2 ≤ S.energyInner u u := S.energyInner_def u u ▸ S.coercivity_le u

theorem energyInner_self_nonneg (u : V) : 0 ≤ S.energyInner u u :=
  (mul_nonneg S.coercivity_pos.le (sq_nonneg ‖u‖)).trans (S.coercivity_mul_norm_sq_le_energyInner u)

theorem energyInner_self_le_opNorm_mul_norm_sq (u : V) : S.energyInner u u ≤ ‖S.op‖ * ‖u‖ ^ 2 :=
  S.energyInner_def u u ▸ (real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_right (S.op.le_opNorm u) (norm_nonneg u)).trans_eq (by ring))

@[simp] theorem energyInner_self_eq_zero_iff (u : V) : S.energyInner u u = 0 ↔ u = 0 :=
  ⟨fun h ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right
    (h ▸ S.coercivity_mul_norm_sq_le_energyInner u) S.coercivity_pos) (sq_nonneg _))),
   fun h ↦ by simp [h]⟩

/-- The `A`-energy norm `‖u‖_A = √⟪S.op u, u⟫_ℝ`. -/
noncomputable def energyNorm (u : V) : ℝ := Real.sqrt (S.energyInner u u)

theorem energyNorm_def (u : V) : S.energyNorm u = Real.sqrt (S.energyInner u u) := by rfl

theorem energyNorm_nonneg (u : V) : 0 ≤ S.energyNorm u := Real.sqrt_nonneg _

@[simp] theorem energyNorm_sq (u : V) : S.energyNorm u ^ 2 = S.energyInner u u :=
  S.energyNorm_def u ▸ Real.sq_sqrt (S.energyInner_self_nonneg u)

@[simp] theorem energyNorm_zero : S.energyNorm 0 = 0 := by simp [energyNorm_def]

@[simp] theorem energyNorm_neg (u : V) : S.energyNorm (-u) = S.energyNorm u := by
  simp [energyNorm_def]

@[simp] theorem energyNorm_smul (c : ℝ) (u : V) : S.energyNorm (c • u) = |c| * S.energyNorm u := by
  rw [energyNorm_def, energyInner_smul_left, energyInner_smul_right, ← mul_assoc, ← sq,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, ← energyNorm_def]

@[simp] theorem energyNorm_eq_zero_iff (u : V) : S.energyNorm u = 0 ↔ u = 0 := by
  rw [energyNorm_def, Real.sqrt_eq_zero (S.energyInner_self_nonneg u),
    S.energyInner_self_eq_zero_iff]

theorem energyNorm_add_sq (u v : V) : S.energyNorm (u + v) ^ 2 =
    S.energyNorm u ^ 2 + 2 * S.energyInner u v + S.energyNorm v ^ 2 := by
  rw [energyNorm_sq, energyNorm_sq, energyNorm_sq, energyInner_add_left,
    energyInner_add_right, energyInner_add_right, S.energyInner_symm v u]; ring

theorem energyNorm_sub_sq (u v : V) : S.energyNorm (u - v) ^ 2 =
    S.energyNorm u ^ 2 - 2 * S.energyInner u v + S.energyNorm v ^ 2 := by
  rw [energyNorm_sq, energyNorm_sq, energyNorm_sq, energyInner_sub_left,
    energyInner_sub_right, energyInner_sub_right, S.energyInner_symm v u]; ring

theorem energyNorm_equiv_norm (u : V) : Real.sqrt S.coercivity * ‖u‖ ≤ S.energyNorm u ∧
    S.energyNorm u ≤ Real.sqrt ‖S.op‖ * ‖u‖ := by
  rw [energyNorm_def, ← Real.sqrt_sq (norm_nonneg u)]
  exact ⟨(Real.sqrt_mul S.coercivity_pos.le _).symm ▸ Real.sqrt_le_sqrt
    (S.coercivity_mul_norm_sq_le_energyInner u), (Real.sqrt_mul (norm_nonneg S.op) _).symm ▸
    Real.sqrt_le_sqrt (S.energyInner_self_le_opNorm_mul_norm_sq u)⟩

/-- Transport of a `SubspaceSplittingSPD` along a linear isometry equivalence. -/
noncomputable def congr {W : Type w} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [CompleteSpace W] (e : W ≃ₗᵢ[ℝ] V) : SubspaceSplittingSPD ι W where
  op := e.symm.toLinearIsometry.toContinuousLinearMap ∘L
    S.op ∘L e.toLinearIsometry.toContinuousLinearMap
  isSelfAdjoint := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ by
    change ⟪e.symm (S.op (e x)), y⟫_ℝ = ⟪x, e.symm (S.op (e y))⟫_ℝ
    rw [← e.inner_map_map (e.symm (S.op (e x))) y, e.apply_symm_apply,
      ← e.inner_map_map x (e.symm (S.op (e y))), e.apply_symm_apply]
    nth_rw 1 [← S.isSelfAdjoint.adjoint_eq]; rw [ContinuousLinearMap.adjoint_inner_left]
  coercivity := S.coercivity; coercivity_pos := S.coercivity_pos
  coercivity_le w := by
    change S.coercivity * ‖w‖ ^ 2 ≤ ⟪e.symm (S.op (e w)), w⟫_ℝ
    rw [← e.inner_map_map (e.symm (S.op (e w))) w, e.apply_symm_apply, ← e.norm_map w]
    exact S.coercivity_le (e w)
  subspace i := (S.subspace i).comap e.toLinearMap
  isClosed i := (S.isClosed i).preimage e.continuous
  iSup_eq_top := eq_top_iff.mpr fun w _ ↦ by
    have himg : (⨆ i, (S.subspace i).comap e.toLinearMap).map e.toLinearMap = ⊤ := by
      rw [Submodule.map_iSup, iSup_congr fun i ↦ Submodule.map_comap_eq_self fun v _ ↦
        LinearMap.mem_range.mpr (e.surjective v), S.iSup_eq_top]
    rcases Submodule.mem_map.mp (himg.symm ▸ Submodule.mem_top :
      e w ∈ (⨆ i, (S.subspace i).comap e.toLinearMap).map e.toLinearMap) with ⟨w', hw', h⟩
    exact e.injective h ▸ hw'

@[simp] theorem congr_energyInner {W : Type w} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [CompleteSpace W] (e : W ≃ₗᵢ[ℝ] V) (x y : W) :
    (S.congr e).energyInner x y = S.energyInner (e x) (e y) := by
  rw [energyInner_def, energyInner_def]; change ⟪e.symm (S.op (e x)), y⟫_ℝ = ⟪S.op (e x), e y⟫_ℝ
  rw [← e.inner_map_map (e.symm (S.op (e x))) y, e.apply_symm_apply]

@[simp] theorem congr_energyNorm {W : Type w} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [CompleteSpace W] (e : W ≃ₗᵢ[ℝ] V) (x : W) :
    (S.congr e).energyNorm x = S.energyNorm (e x) := by simp [energyNorm_def]
end EnergyGeometry

/-! ### 2. Square-Root Energy Transport and A-Orthogonal Local Projections -/

section Projections
variable (S : SubspaceSplittingSPD ι V)
private lemma op_isStrictlyPositive : IsStrictlyPositive S.op :=
  ContinuousLinearMap.isStrictlyPositive_of_lowerFormBoundOn S.isSelfAdjoint S.coercivity_pos
    ((ContinuousLinearMap.lowerFormBoundOn_iff S.op ⊤ S.coercivity).mpr
      fun x _ ↦ by simpa [RCLike.re_to_real] using S.coercivity_le x)

/-- Self-adjoint equivalence `A^{1/2} : V ≃L[ℝ] V` sending `A`-energy to `⟪·, ·⟫_ℝ`. -/
noncomputable def sqrtEquiv : V ≃L[ℝ] V := ContinuousLinearMap.cfcSqrtEquiv S.op_isStrictlyPositive

theorem sqrtEquiv_isSelfAdjoint : IsSelfAdjoint S.sqrtEquiv.toContinuousLinearMap := by
  rw [sqrtEquiv, ContinuousLinearMap.toContinuousLinearMap_cfcSqrtEquiv]
  exact (CFC.sqrt_nonneg S.op).isSelfAdjoint

theorem sqrtEquiv_comp_sqrtEquiv :
    S.sqrtEquiv.toContinuousLinearMap ∘L S.sqrtEquiv.toContinuousLinearMap = S.op := by
  rw [sqrtEquiv, ContinuousLinearMap.toContinuousLinearMap_cfcSqrtEquiv]
  exact ContinuousLinearMap.cfcSqrt_comp_cfcSqrt S.op_isStrictlyPositive.nonneg

theorem energyInner_eq_inner_sqrtEquiv (u v : V) :
    S.energyInner u v = ⟪S.sqrtEquiv u, S.sqrtEquiv v⟫_ℝ := by
  rw [energyInner_def, ← S.sqrtEquiv_comp_sqrtEquiv, ContinuousLinearMap.comp_apply]
  nth_rw 1 [← S.sqrtEquiv_isSelfAdjoint.adjoint_eq]
  rw [ContinuousLinearMap.adjoint_inner_left]; rfl

theorem energyNorm_eq_norm_sqrtEquiv (u : V) : S.energyNorm u = ‖S.sqrtEquiv u‖ := by
  rw [energyNorm_def, S.energyInner_eq_inner_sqrtEquiv, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _)]

theorem energyInner_sqrtEquiv_symm (x y : V) :
    S.energyInner (S.sqrtEquiv.symm x) (S.sqrtEquiv.symm y) = ⟪x, y⟫_ℝ := by
  rw [S.energyInner_eq_inner_sqrtEquiv, S.sqrtEquiv.apply_symm_apply, S.sqrtEquiv.apply_symm_apply]

theorem energyNorm_sqrtEquiv_symm (x : V) : S.energyNorm (S.sqrtEquiv.symm x) = ‖x‖ := by
  rw [energyNorm_eq_norm_sqrtEquiv, S.sqrtEquiv.apply_symm_apply]

theorem abs_energyInner_le_energyNorm (u v : V) :
    |S.energyInner u v| ≤ S.energyNorm u * S.energyNorm v := by
  simp_rw [S.energyInner_eq_inner_sqrtEquiv, S.energyNorm_eq_norm_sqrtEquiv]
  exact abs_real_inner_le_norm _ _

theorem energyNorm_add_le (u v : V) : S.energyNorm (u + v) ≤ S.energyNorm u + S.energyNorm v := by
  simp_rw [S.energyNorm_eq_norm_sqrtEquiv, map_add]; exact norm_add_le _ _

private lemma mem_mappedSubspace_iff (i : ι) (x : V) :
    x ∈ (S.subspace i).map S.sqrtEquiv.toLinearMap ↔ S.sqrtEquiv.symm x ∈ S.subspace i :=
  ⟨fun ⟨y, hy, h⟩ ↦ by simpa [← h] using hy,
    fun hx ↦ ⟨S.sqrtEquiv.symm x, hx, S.sqrtEquiv.apply_symm_apply x⟩⟩

private lemma mappedSubspace_completeSpace (i : ι) :
    CompleteSpace ↥((S.subspace i).map S.sqrtEquiv.toLinearMap) :=
  ((Set.ext fun x ↦ S.mem_mappedSubspace_iff i x :
    (((S.subspace i).map S.sqrtEquiv.toLinearMap : Submodule ℝ V) : Set V) =
      S.sqrtEquiv.symm ⁻¹' (S.subspace i : Set V)) ▸
    (S.isClosed i).preimage S.sqrtEquiv.symm.continuous).completeSpace_coe

private noncomputable def mappedProj (i : ι) : V →L[ℝ] V :=
  have := S.mappedSubspace_completeSpace i
  ((S.subspace i).map S.sqrtEquiv.toLinearMap).starProjection

/-- The `A`-orthogonal local projection `P_i = A^{-1/2} ∘ Q_i ∘ A^{1/2} : V →L[ℝ] V` onto
`S.subspace i`. -/
noncomputable def localProj (i : ι) : V →L[ℝ] V :=
  S.sqrtEquiv.symm.toContinuousLinearMap ∘L (S.mappedProj i ∘L S.sqrtEquiv.toContinuousLinearMap)

@[simp] theorem localProj_mem (i : ι) (u : V) : S.localProj i u ∈ S.subspace i := by
  have := S.mappedSubspace_completeSpace i
  exact (S.mem_mappedSubspace_iff i (S.mappedProj i (S.sqrtEquiv u))).1
    (((S.subspace i).map S.sqrtEquiv.toLinearMap).starProjection_apply_mem (S.sqrtEquiv u))

theorem energyInner_localProj_eq_of_mem {i : ι} (u : V) {v : V} (hv : v ∈ S.subspace i) :
    S.energyInner (S.localProj i u) v = S.energyInner u v := by
  rw [S.energyInner_eq_inner_sqrtEquiv, S.energyInner_eq_inner_sqrtEquiv, localProj,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    S.sqrtEquiv.apply_symm_apply]; have := S.mappedSubspace_completeSpace i
  rw [mappedProj, Submodule.inner_starProjection_left_eq_right,
    ((S.subspace i).map S.sqrtEquiv.toLinearMap).starProjection_eq_self_iff.mpr
      ((S.mem_mappedSubspace_iff i _).2 (by simpa using hv))]; rfl

theorem eq_localProj_of_mem_energyOrthogonal {i : ι} {u p : V} (hp : p ∈ S.subspace i)
    (horth : ∀ v ∈ S.subspace i, S.energyInner p v = S.energyInner u v) : p = S.localProj i u :=
  sub_eq_zero.mp ((S.energyInner_self_eq_zero_iff _).mp (by
    have hdiff := Submodule.sub_mem _ hp (S.localProj_mem i u)
    rw [energyInner_sub_left, horth _ hdiff, S.energyInner_localProj_eq_of_mem u hdiff, sub_self]))

/-- Existence and uniqueness (Lax–Milgram) for the local `A`-orthogonal variational problem. -/
theorem existsUnique_localProj_variational (i : ι) (u : V) :
    ∃! p : ↥(S.subspace i), ∀ v ∈ S.subspace i, S.energyInner (p : V) v = S.energyInner u v :=
  ⟨⟨S.localProj i u, S.localProj_mem i u⟩, fun _ hv ↦ S.energyInner_localProj_eq_of_mem u hv,
    fun p hp ↦ Subtype.ext (S.eq_localProj_of_mem_energyOrthogonal p.2 hp)⟩

theorem localProj_apply_of_mem {i : ι} {u : V} (hu : u ∈ S.subspace i) : S.localProj i u = u :=
  (S.eq_localProj_of_mem_energyOrthogonal hu fun _ _ ↦ rfl).symm

@[simp] theorem localProj_apply_eq_self_iff (i : ι) (u : V) :
    S.localProj i u = u ↔ u ∈ S.subspace i :=
  ⟨fun h ↦ h ▸ S.localProj_mem i u, S.localProj_apply_of_mem⟩

@[simp] theorem localProj_comp_self (i : ι) : S.localProj i ∘L S.localProj i = S.localProj i := by
  ext u; exact S.localProj_apply_of_mem (S.localProj_mem i u)

theorem energyInner_localProj_left (i : ι) (u v : V) :
    S.energyInner (S.localProj i u) v = S.energyInner u (S.localProj i v) := by
  rw [S.energyInner_eq_inner_sqrtEquiv, S.energyInner_eq_inner_sqrtEquiv]
  have := S.mappedSubspace_completeSpace i; simpa [localProj, mappedProj] using
    ((S.subspace i).map S.sqrtEquiv.toLinearMap).inner_starProjection_left_eq_right
      (S.sqrtEquiv u) (S.sqrtEquiv v)

theorem energyInner_localProj_self (i : ι) (u : V) :
    S.energyInner (S.localProj i u) u = S.energyNorm (S.localProj i u) ^ 2 := by
  rw [energyNorm_sq, S.energyInner_symm,
    ← S.energyInner_localProj_eq_of_mem u (S.localProj_mem i u), S.energyInner_symm]

theorem energyInner_localProj_nonneg (i : ι) (u : V) : 0 ≤ S.energyInner (S.localProj i u) u :=
  (S.energyInner_localProj_self i u).symm ▸ sq_nonneg _

theorem energyNorm_sq_eq_add_localProj (i : ι) (u : V) : S.energyNorm u ^ 2 =
    S.energyNorm (S.localProj i u) ^ 2 + S.energyNorm (u - S.localProj i u) ^ 2 := by
  conv_lhs => rw [show u = S.localProj i u + (u - S.localProj i u) by abel]
  rw [S.energyNorm_add_sq, S.energyInner_symm (S.localProj i u), energyInner_sub_left,
    S.energyInner_localProj_eq_of_mem u (S.localProj_mem i u), sub_self, mul_zero, add_zero]

theorem energyNorm_localProj_le (i : ι) (u : V) : S.energyNorm (S.localProj i u) ≤ S.energyNorm u :=
  (sq_le_sq₀ (S.energyNorm_nonneg _) (S.energyNorm_nonneg _)).1 <| by
    rw [S.energyNorm_sq_eq_add_localProj i u]; exact le_add_of_nonneg_right (sq_nonneg _)
end Projections

/-! ### 3. Additive Schwarz Operator, Energy Rayleigh Bounds, and Predicates -/

section AdditiveOp
variable [Fintype ι] (S : SubspaceSplittingSPD ι V)
/-- The additive Schwarz operator `P_ad = ∑ i, S.localProj i : V →L[ℝ] V`. -/
noncomputable def additiveSchwarzOp : V →L[ℝ] V := ∑ i : ι, S.localProj i

theorem additiveSchwarzOp_def : S.additiveSchwarzOp = ∑ i : ι, S.localProj i := by rfl

theorem additiveSchwarzOp_apply (u : V) :
    S.additiveSchwarzOp u = ∑ i : ι, S.localProj i u := by simp [additiveSchwarzOp_def]

theorem energyInner_additiveSchwarzOp_symm (u v : V) :
    S.energyInner (S.additiveSchwarzOp u) v = S.energyInner u (S.additiveSchwarzOp v) := by
  simp_rw [S.additiveSchwarzOp_apply, S.energyInner_sum_left, S.energyInner_sum_right]
  exact Finset.sum_congr rfl fun i _ ↦ S.energyInner_localProj_left i u v

theorem energyInner_additiveSchwarzOp_self (u : V) :
    S.energyInner (S.additiveSchwarzOp u) u = ∑ i : ι, S.energyNorm (S.localProj i u) ^ 2 := by
  rw [additiveSchwarzOp_apply, energyInner_sum_left]
  exact Finset.sum_congr rfl fun i _ ↦ S.energyInner_localProj_self i u

theorem energyInner_additiveSchwarzOp_nonneg (u : V) :
    0 ≤ S.energyInner (S.additiveSchwarzOp u) u :=
  (S.energyInner_additiveSchwarzOp_self u).symm ▸ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp] theorem additiveSchwarzOp_eq_zero_iff (u : V) : S.additiveSchwarzOp u = 0 ↔ u = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_zero]⟩
  have hsum : ∑ i : ι, S.energyNorm (S.localProj i u) ^ 2 = 0 := by
    rw [← S.energyInner_additiveSchwarzOp_self u, h, energyInner_zero_left]
  have hp0 (i : ι) : S.localProj i u = 0 := (S.energyNorm_eq_zero_iff _).mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum i (Finset.mem_univ i)))
  have horth : S.sqrtEquiv u ∈ ⨅ i : ι, ((S.subspace i).map S.sqrtEquiv.toLinearMap)ᗮ := by
    rw [Submodule.mem_iInf]; intro i x hx
    have h0 := S.energyInner_localProj_eq_of_mem u ((S.mem_mappedSubspace_iff i x).1 hx)
    rw [hp0 i, energyInner_zero_left, S.energyInner_eq_inner_sqrtEquiv,
      S.sqrtEquiv.apply_symm_apply, real_inner_comm] at h0; exact h0.symm
  rw [Submodule.iInf_orthogonal, ← Submodule.map_iSup, S.iSup_eq_top, Submodule.map_top,
    LinearMap.range_eq_top.mpr S.sqrtEquiv.surjective, Submodule.top_orthogonal_eq_bot,
    Submodule.mem_bot] at horth; simpa using congrArg S.sqrtEquiv.symm horth

theorem additiveSchwarzOp_injective : Function.Injective S.additiveSchwarzOp :=
  (injective_iff_map_eq_zero S.additiveSchwarzOp).2 fun u ↦ (S.additiveSchwarzOp_eq_zero_iff u).mp
end AdditiveOp

section EnergyRayleigh
variable (S : SubspaceSplittingSPD ι V)
private def energyRayleighSet (T : V →L[ℝ] V) : Set ℝ :=
  {r : ℝ | ∃ u : V, S.energyNorm u = 1 ∧ r = S.energyInner (T u) u}

private lemma abs_energyInner_le_of_energyNorm_one (T : V →L[ℝ] V) {u : V}
    (hu : S.energyNorm u = 1) : |S.energyInner (T u) u| ≤ ‖S.op‖ * ‖T‖ / S.coercivity := by
  have hle := S.coercivity_mul_norm_sq_le_energyInner u
  rw [← S.energyNorm_sq u, hu, one_pow] at hle; rw [energyInner_def, div_eq_mul_inv]
  exact (abs_real_inner_le_norm _ _).trans <| (mul_le_mul_of_nonneg_right ((S.op.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (T.le_opNorm u) (norm_nonneg _))) (norm_nonneg u)).trans <| by
    simpa only [mul_assoc, ← sq] using mul_le_mul_of_nonneg_left
      (((le_div_iff₀' S.coercivity_pos).mpr hle).trans_eq (one_div _))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))

private lemma energyRayleighSet_empty_of_subsingleton [Subsingleton V] (T : V →L[ℝ] V) :
    S.energyRayleighSet T = ∅ := Set.eq_empty_of_forall_notMem fun _ ⟨u, hu, _⟩ ↦
  zero_ne_one (by rwa [Subsingleton.elim u 0, S.energyNorm_zero] at hu)

private lemma energyRayleighSet_inv_sq_mem (T : V →L[ℝ] V) {u : V} (hu : u ≠ 0) :
    (S.energyNorm u ^ 2)⁻¹ * S.energyInner (T u) u ∈ S.energyRayleighSet T := by
  have hp := lt_of_le_of_ne (S.energyNorm_nonneg u)
    (Ne.symm (mt (S.energyNorm_eq_zero_iff u).mp hu))
  refine ⟨(S.energyNorm u)⁻¹ • u, ?_, by
    simp only [map_smul, S.energyInner_smul_left, S.energyInner_smul_right]; ring⟩
  rw [S.energyNorm_smul, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']

private lemma energyRayleighSet_nonempty [Nontrivial V] (T : V →L[ℝ] V) :
    (S.energyRayleighSet T).Nonempty :=
  let ⟨_, hx⟩ := exists_ne (0 : V); ⟨_, S.energyRayleighSet_inv_sq_mem T hx⟩

/-- Minimum `A`-energy Rayleigh quotient of `T : V →L[ℝ] V`. -/
noncomputable def minEnergyRayleigh (T : V →L[ℝ] V) : ℝ :=
  sInf {r : ℝ | ∃ u : V, S.energyNorm u = 1 ∧ r = S.energyInner (T u) u}

theorem minEnergyRayleigh_def (T : V →L[ℝ] V) : S.minEnergyRayleigh T =
    sInf {r : ℝ | ∃ u : V, S.energyNorm u = 1 ∧ r = S.energyInner (T u) u} := by rfl

theorem minEnergyRayleigh_mul_energyNorm_sq_le (T : V →L[ℝ] V) (u : V) :
    S.minEnergyRayleigh T * S.energyNorm u ^ 2 ≤ S.energyInner (T u) u := by
  by_cases hu : u = 0; · simp [hu]
  have hp : 0 < S.energyNorm u ^ 2 := sq_pos_of_ne_zero (mt (S.energyNorm_eq_zero_iff u).mp hu)
  have hlb : BddBelow (S.energyRayleighSet T) := ⟨-(‖S.op‖ * ‖T‖ / S.coercivity),
    fun _ ⟨w, hw, h⟩ ↦ h ▸ by
      linarith [neg_abs_le (S.energyInner (T w) w), S.abs_energyInner_le_of_energyNorm_one T hw]⟩
  rw [S.minEnergyRayleigh_def]; change sInf (S.energyRayleighSet T) * _ ≤ _
  exact (mul_le_mul_of_nonneg_right (csInf_le hlb (S.energyRayleighSet_inv_sq_mem T hu))
    hp.le).trans_eq (by rw [mul_right_comm, inv_mul_cancel₀ hp.ne', one_mul])

theorem le_minEnergyRayleigh_iff [Nontrivial V] (T : V →L[ℝ] V) {c : ℝ} :
    c ≤ S.minEnergyRayleigh T ↔ ∀ u : V, c * S.energyNorm u ^ 2 ≤ S.energyInner (T u) u :=
  ⟨fun h u ↦ (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans
    (S.minEnergyRayleigh_mul_energyNorm_sq_le T u), fun h ↦ S.minEnergyRayleigh_def T ▸
    le_csInf (S.energyRayleighSet_nonempty T) fun _ ⟨u, hu, hru⟩ ↦ hru ▸ by simpa [hu] using h u⟩

/-- Maximum `A`-energy Rayleigh quotient of `T : V →L[ℝ] V`. -/
noncomputable def maxEnergyRayleigh (T : V →L[ℝ] V) : ℝ :=
  sSup {r : ℝ | ∃ u : V, S.energyNorm u = 1 ∧ r = S.energyInner (T u) u}

theorem maxEnergyRayleigh_def (T : V →L[ℝ] V) : S.maxEnergyRayleigh T =
    sSup {r : ℝ | ∃ u : V, S.energyNorm u = 1 ∧ r = S.energyInner (T u) u} := by rfl

theorem energyInner_le_maxEnergyRayleigh_mul_energyNorm_sq (T : V →L[ℝ] V) (u : V) :
    S.energyInner (T u) u ≤ S.maxEnergyRayleigh T * S.energyNorm u ^ 2 := by
  by_cases hu : u = 0; · simp [hu]
  have hp : 0 < S.energyNorm u ^ 2 := sq_pos_of_ne_zero (mt (S.energyNorm_eq_zero_iff u).mp hu)
  exact (by rw [mul_right_comm, inv_mul_cancel₀ hp.ne', one_mul] : S.energyInner (T u) u =
    ((S.energyNorm u ^ 2)⁻¹ * S.energyInner (T u) u) * S.energyNorm u ^ 2).symm ▸
    mul_le_mul_of_nonneg_right (le_csSup ⟨‖S.op‖ * ‖T‖ / S.coercivity, fun _ ⟨_, hw, h⟩ ↦
      h ▸ (le_abs_self _).trans (S.abs_energyInner_le_of_energyNorm_one T hw)⟩
      (S.energyRayleighSet_inv_sq_mem T hu)) hp.le

theorem maxEnergyRayleigh_le_iff [Nontrivial V] (T : V →L[ℝ] V) {c : ℝ} :
    S.maxEnergyRayleigh T ≤ c ↔ ∀ u : V, S.energyInner (T u) u ≤ c * S.energyNorm u ^ 2 :=
  ⟨fun h u ↦ (S.energyInner_le_maxEnergyRayleigh_mul_energyNorm_sq T u).trans
    (mul_le_mul_of_nonneg_right h (sq_nonneg _)), fun h ↦ S.maxEnergyRayleigh_def T ▸
    csSup_le (S.energyRayleighSet_nonempty T) fun _ ⟨u, hu, hru⟩ ↦ hru ▸ by simpa [hu] using h u⟩

theorem minEnergyRayleigh_mono {T₁ T₂ : V →L[ℝ] V}
    (hT : ∀ u : V, S.energyInner (T₁ u) u ≤ S.energyInner (T₂ u) u) :
    S.minEnergyRayleigh T₁ ≤ S.minEnergyRayleigh T₂ := by
  rcases subsingleton_or_nontrivial V with _ | _
  · change sInf (S.energyRayleighSet T₁) ≤ sInf (S.energyRayleighSet T₂)
    rw [S.energyRayleighSet_empty_of_subsingleton T₁, S.energyRayleighSet_empty_of_subsingleton T₂]
  · exact (S.le_minEnergyRayleigh_iff T₂).2 fun u ↦
      (S.minEnergyRayleigh_mul_energyNorm_sq_le T₁ u).trans (hT u)

theorem maxEnergyRayleigh_mono {T₁ T₂ : V →L[ℝ] V}
    (hT : ∀ u : V, S.energyInner (T₁ u) u ≤ S.energyInner (T₂ u) u) :
    S.maxEnergyRayleigh T₁ ≤ S.maxEnergyRayleigh T₂ := by
  rcases subsingleton_or_nontrivial V with _ | _
  · change sSup (S.energyRayleighSet T₁) ≤ sSup (S.energyRayleighSet T₂)
    rw [S.energyRayleighSet_empty_of_subsingleton T₁, S.energyRayleighSet_empty_of_subsingleton T₂]
  · exact (S.maxEnergyRayleigh_le_iff T₁).2 fun u ↦
      (hT u).trans (S.energyInner_le_maxEnergyRayleigh_mul_energyNorm_sq T₂ u)

theorem minEnergyRayleigh_le_maxEnergyRayleigh (T : V →L[ℝ] V) :
    S.minEnergyRayleigh T ≤ S.maxEnergyRayleigh T := by
  rcases subsingleton_or_nontrivial V with _ | _
  · change sInf (S.energyRayleighSet T) ≤ sSup (S.energyRayleighSet T)
    rw [S.energyRayleighSet_empty_of_subsingleton T, Real.sInf_empty, Real.sSup_empty]
  · obtain ⟨_, u, hu, _⟩ := S.energyRayleighSet_nonempty T
    exact ((by simp [hu] : S.minEnergyRayleigh T =
      S.minEnergyRayleigh T * S.energyNorm u ^ 2).trans_le
      ((S.minEnergyRayleigh_mul_energyNorm_sq_le T u).trans
        (S.energyInner_le_maxEnergyRayleigh_mul_energyNorm_sq T u))).trans_eq (by simp [hu])

/-- The `A`-energy spectral condition number `maxEnergyRayleigh T / minEnergyRayleigh T`. -/
noncomputable def energyCondNumber (T : V →L[ℝ] V) : ℝ :=
  S.maxEnergyRayleigh T / S.minEnergyRayleigh T

theorem energyCondNumber_def (T : V →L[ℝ] V) :
    S.energyCondNumber T = S.maxEnergyRayleigh T / S.minEnergyRayleigh T := by rfl

theorem one_le_energyCondNumber {T : V →L[ℝ] V} (hmin : 0 < S.minEnergyRayleigh T) :
    1 ≤ S.energyCondNumber T :=
  (S.energyCondNumber_def T).symm ▸
    (one_le_div hmin).mpr (S.minEnergyRayleigh_le_maxEnergyRayleigh T)

theorem energyCondNumber_le_of_bounds [Nontrivial V] {T : V →L[ℝ] V} {c_min c_max : ℝ}
    (hc_min : 0 < c_min) (hlo : ∀ u : V, c_min * S.energyNorm u ^ 2 ≤ S.energyInner (T u) u)
    (hhi : ∀ u : V, S.energyInner (T u) u ≤ c_max * S.energyNorm u ^ 2) :
    S.energyCondNumber T ≤ c_max / c_min := by
  obtain ⟨_, u, hu, _⟩ := S.energyRayleighSet_nonempty T
  have h1 := hlo u; have h2 := hhi u; rw [hu, one_pow, mul_one] at h1 h2
  rw [energyCondNumber_def]; exact div_le_div₀ (hc_min.le.trans (h1.trans h2))
    ((S.maxEnergyRayleigh_le_iff T).2 hhi) hc_min ((S.le_minEnergyRayleigh_iff T).2 hlo)
end EnergyRayleigh

section Predicates
/-- `A`-energy stable splitting with constant `C₀ > 0`. -/
def HasEnergyStableSplitting [Fintype ι] (S : SubspaceSplittingSPD ι V) (C₀ : ℝ) : Prop :=
  0 < C₀ ∧ ∀ u : V, ∃ w : ι → V, (∀ i, w i ∈ S.subspace i) ∧ u = ∑ i, w i ∧
    ∑ i, S.energyNorm (w i) ^ 2 ≤ C₀ * S.energyNorm u ^ 2

theorem hasEnergyStableSplitting_iff [Fintype ι] (S : SubspaceSplittingSPD ι V) (C₀ : ℝ) :
    S.HasEnergyStableSplitting C₀ ↔ 0 < C₀ ∧ ∀ u : V, ∃ w : ι → V, (∀ i, w i ∈ S.subspace i) ∧
      u = ∑ i, w i ∧ ∑ i, S.energyNorm (w i) ^ 2 ≤ C₀ * S.energyNorm u ^ 2 := by rfl

theorem HasEnergyStableSplitting.mono [Fintype ι] {S : SubspaceSplittingSPD ι V} {C₀ C₁ : ℝ}
    (hS : S.HasEnergyStableSplitting C₀) (hC : C₀ ≤ C₁) : S.HasEnergyStableSplitting C₁ :=
  ⟨hS.1.trans_le hC, fun u ↦ let ⟨w, hm, hs, hb⟩ := hS.2 u
    ⟨w, hm, hs, hb.trans (mul_le_mul_of_nonneg_right hC (sq_nonneg _))⟩⟩

/-- Strengthened Cauchy–Schwarz condition in `S.energyInner` with symmetric nonnegative `E`. -/
def HasEnergySCS (S : SubspaceSplittingSPD ι V) (E : Matrix ι ι ℝ) : Prop :=
  (∀ i j, E i j = E j i) ∧ (∀ i j, 0 ≤ E i j) ∧ ∀ i j, ∀ u ∈ S.subspace i,
    ∀ v ∈ S.subspace j, |S.energyInner u v| ≤ E i j * S.energyNorm u * S.energyNorm v

theorem hasEnergySCS_iff (S : SubspaceSplittingSPD ι V) (E : Matrix ι ι ℝ) :
    S.HasEnergySCS E ↔ (∀ i j, E i j = E j i) ∧ (∀ i j, 0 ≤ E i j) ∧ ∀ i j,
      ∀ u ∈ S.subspace i, ∀ v ∈ S.subspace j,
        |S.energyInner u v| ≤ E i j * S.energyNorm u * S.energyNorm v := by rfl

theorem HasEnergySCS.mono {S : SubspaceSplittingSPD ι V} {E E' : Matrix ι ι ℝ}
    (hE : S.HasEnergySCS E) (hsymm : ∀ i j, E' i j = E' j i) (hle : ∀ i j, E i j ≤ E' i j) :
    S.HasEnergySCS E' :=
  ⟨hsymm, fun i j ↦ (hE.2.1 i j).trans (hle i j), fun i j u hu v hv ↦
    (hE.2.2 i j u hu v hv).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (hle i j) (S.energyNorm_nonneg u)) (S.energyNorm_nonneg v))⟩

/-- `A`-orthogonal `n_c`-coloring of the subspaces of `S`. -/
def HasEnergyOrthogonalColoring (S : SubspaceSplittingSPD ι V) (n_c : ℕ) : Prop :=
  ∃ color : ι → Fin n_c, ∀ i j, color i = color j → i ≠ j →
    ∀ u ∈ S.subspace i, ∀ v ∈ S.subspace j, S.energyInner u v = 0

theorem hasEnergyOrthogonalColoring_iff (S : SubspaceSplittingSPD ι V) (n_c : ℕ) :
    S.HasEnergyOrthogonalColoring n_c ↔ ∃ color : ι → Fin n_c, ∀ i j, color i = color j →
      i ≠ j → ∀ u ∈ S.subspace i, ∀ v ∈ S.subspace j, S.energyInner u v = 0 := by rfl

theorem HasEnergyOrthogonalColoring.mono {S : SubspaceSplittingSPD ι V} {n₁ n₂ : ℕ}
    (hC : S.HasEnergyOrthogonalColoring n₁) (hn : n₁ ≤ n₂) : S.HasEnergyOrthogonalColoring n₂ :=
  let ⟨color, hcolor⟩ := hC
  ⟨fun i ↦ Fin.castLE hn (color i), fun i j heq hij ↦ hcolor i j (Fin.castLE_injective hn heq) hij⟩
end Predicates
end SubspaceSplittingSPD

/-! ### 4. Lions's Variational Identity and Additive Schwarz Eigenvalue Sandwich -/

section AdditiveSchwarzSandwich
variable {ι : Type v} {V : Type u} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [CompleteSpace V]
private lemma le_of_sq_le_mul {s R : ℝ} (hs : 0 ≤ s) (hR : 0 ≤ R) (hle : s ^ 2 ≤ R * s) : s ≤ R :=
  by_cases (fun h : s = 0 ↦ h ▸ hR) fun h ↦ le_of_mul_le_mul_right (by linarith : s * s ≤ R * s)
    (lt_of_le_of_ne hs (Ne.symm h))

private lemma coercive_energy_of_hasEnergyStableSplitting (S : SubspaceSplittingSPD ι V)
    {C₀ : ℝ} (hS : S.HasEnergyStableSplitting C₀) (u : V) :
    C₀⁻¹ * S.energyNorm u ^ 2 ≤ S.energyInner (S.additiveSchwarzOp u) u := by
  by_cases hu : u = 0; · simp [hu]
  obtain ⟨hC₀_pos, hsplit⟩ := hS; obtain ⟨w, hw_mem, hw_sum, hw_bd⟩ := hsplit u
  have h1 : S.energyNorm u ^ 2 = ∑ i, S.energyInner (w i) (S.localProj i u) := by
    rw [S.energyNorm_sq]; conv_lhs => lhs; rw [hw_sum]
    rw [S.energyInner_sum_left]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [S.energyInner_symm, ← S.energyInner_localProj_eq_of_mem u (hw_mem i), S.energyInner_symm]
  have hsq := ((sq_le_sq₀ (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ mul_nonneg
    (S.energyNorm_nonneg _) (S.energyNorm_nonneg _))).2 (h1 ▸ Finset.sum_le_sum fun i _ ↦
    (le_abs_self _).trans (S.abs_energyInner_le_energyNorm _ _))).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ S.energyNorm (w i))
      (fun i ↦ S.energyNorm (S.localProj i u)))
  rw [← S.energyInner_additiveSchwarzOp_self u] at hsq
  exact (inv_mul_le_iff₀ hC₀_pos).mpr <| le_of_mul_le_mul_right (by
    linarith [sq (S.energyNorm u ^ 2),
      hsq.trans (mul_le_mul_of_nonneg_right hw_bd (S.energyInner_additiveSchwarzOp_nonneg u))])
    (sq_pos_of_ne_zero (mt (S.energyNorm_eq_zero_iff u).mp hu))

private noncomputable def additiveSchwarzEquivOfEnergyCoercive (S : SubspaceSplittingSPD ι V)
    {α : ℝ} (hα : 0 < α)
    (hcoerc : ∀ u : V, α * S.energyNorm u ^ 2 ≤ S.energyInner (S.additiveSchwarzOp u) u) :
    V ≃L[ℝ] V :=
  let T : V →L[ℝ] V := S.op ∘L S.additiveSchwarzOp
  have hB : IsCoercive ((innerSL ℝ).comp T) := ⟨α * S.coercivity, mul_pos hα S.coercivity_pos,
    fun u ↦ by
      have h1 := mul_le_mul_of_nonneg_left (S.coercivity_mul_norm_sq_le_energyInner u) hα.le
      rw [← S.energyNorm_sq u] at h1
      change α * S.coercivity * ‖u‖ * ‖u‖ ≤ S.energyInner (S.additiveSchwarzOp u) u
      rw [mul_assoc, ← sq]; linarith [hcoerc u]⟩
  let e := hB.continuousLinearEquivOfBilin; let S_inv := e.symm.toContinuousLinearMap ∘L S.op
  have he (u : V) : e u = T u :=
    ext_inner_right ℝ fun v ↦ hB.continuousLinearEquivOfBilin_apply u v
  { toLinearEquiv := {
      toFun := S.additiveSchwarzOp, invFun := S_inv,
      map_add' := S.additiveSchwarzOp.map_add, map_smul' := S.additiveSchwarzOp.map_smul,
      left_inv := fun u ↦ by change e.symm (T u) = u; rw [← he u, e.symm_apply_apply],
      right_inv := fun u ↦ sub_eq_zero.mp ((S.energyInner_self_eq_zero_iff _).mp (by
        rw [S.energyInner_def, map_sub]; change ⟪T (e.symm (S.op u)) - S.op u, _⟫_ℝ = 0
        rw [← he (e.symm (S.op u)), e.apply_symm_apply, sub_self, inner_zero_left])) },
    continuous_toFun := S.additiveSchwarzOp.continuous, continuous_invFun := S_inv.continuous }
namespace SubspaceSplittingSPD
/-- Continuous linear equivalence induced by `additiveSchwarzOp` under a stable splitting. -/
noncomputable def additiveSchwarzEquiv (S : SubspaceSplittingSPD ι V) {C₀ : ℝ}
    (hS : S.HasEnergyStableSplitting C₀) : V ≃L[ℝ] V :=
  additiveSchwarzEquivOfEnergyCoercive S (inv_pos.mpr hS.1)
    (coercive_energy_of_hasEnergyStableSplitting S hS)

@[simp] theorem coe_additiveSchwarzEquiv (S : SubspaceSplittingSPD ι V) {C₀ : ℝ}
    (hS : S.HasEnergyStableSplitting C₀) :
    (S.additiveSchwarzEquiv hS : V →L[ℝ] V) = S.additiveSchwarzOp := by rfl

@[simp] theorem additiveSchwarzEquiv_apply (S : SubspaceSplittingSPD ι V) {C₀ : ℝ}
    (hS : S.HasEnergyStableSplitting C₀) (u : V) :
    S.additiveSchwarzEquiv hS u = S.additiveSchwarzOp u := by rfl

/-- Bounded linear inverse `P_ad⁻¹` of `additiveSchwarzOp` under a stable splitting. -/
noncomputable def additiveSchwarzInv (S : SubspaceSplittingSPD ι V) {C₀ : ℝ}
    (hS : S.HasEnergyStableSplitting C₀) : V →L[ℝ] V :=
  (S.additiveSchwarzEquiv hS).symm.toContinuousLinearMap

theorem additiveSchwarzInv_def (S : SubspaceSplittingSPD ι V) {C₀ : ℝ}
    (hS : S.HasEnergyStableSplitting C₀) :
    S.additiveSchwarzInv hS = (S.additiveSchwarzEquiv hS).symm.toContinuousLinearMap := by rfl

@[simp] theorem additiveSchwarzOp_additiveSchwarzInv (S : SubspaceSplittingSPD ι V) {C₀ : ℝ}
    (hS : S.HasEnergyStableSplitting C₀) (u : V) :
    S.additiveSchwarzOp (S.additiveSchwarzInv hS u) = u :=
  (S.additiveSchwarzEquiv hS).apply_symm_apply u

@[simp] theorem additiveSchwarzInv_additiveSchwarzOp (S : SubspaceSplittingSPD ι V) {C₀ : ℝ}
    (hS : S.HasEnergyStableSplitting C₀) (u : V) :
    S.additiveSchwarzInv hS (S.additiveSchwarzOp u) = u :=
  (S.additiveSchwarzEquiv hS).symm_apply_apply u
end SubspaceSplittingSPD
/-- **P.-L. Lions's Variational Identity (SPD Energy Form)**. -/
theorem lions_energy_variational_identity (S : SubspaceSplittingSPD ι V) {C₀ : ℝ}
    (hS : S.HasEnergyStableSplitting C₀) (u : V) :
    IsLeast {r : ℝ | ∃ w : ι → V, (∀ i, w i ∈ S.subspace i) ∧ u = ∑ i, w i ∧
        r = ∑ i, S.energyNorm (w i) ^ 2} (S.energyInner (S.additiveSchwarzInv hS u) u) := by
  let v := S.additiveSchwarzInv hS u
  have hnorm : ∑ i, S.energyNorm (S.localProj i v) ^ 2 = S.energyInner v u := by
    rw [← S.energyInner_additiveSchwarzOp_self v, S.additiveSchwarzOp_additiveSchwarzInv,
      S.energyInner_symm]
  refine ⟨⟨fun i ↦ S.localProj i v, fun i ↦ S.localProj_mem i v,
    by rw [← S.additiveSchwarzOp_apply v, S.additiveSchwarzOp_additiveSchwarzInv], hnorm.symm⟩, ?_⟩
  rintro _ ⟨w, hw_mem, hw_sum, rfl⟩
  have hcross : ∑ i, S.energyInner (w i) (S.localProj i v) = S.energyInner v u := by
    have h1 (i : ι) : S.energyInner (w i) (S.localProj i v) = S.energyInner (w i) v := by
      rw [S.energyInner_symm, S.energyInner_localProj_eq_of_mem v (hw_mem i), S.energyInner_symm]
    simp_rw [h1, ← S.energyInner_sum_left, ← hw_sum, S.energyInner_symm]
  have hnn : 0 ≤ ∑ i, S.energyNorm (w i - S.localProj i v) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  simp_rw [S.energyNorm_sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hcross, hnorm] at hnn; linarith

/-- **P.-L. Lions's Equivalence**: for `0 < C₀`,
`S.HasEnergyStableSplitting C₀ ↔ C₀⁻¹ ≤ S.minEnergyRayleigh S.additiveSchwarzOp`. -/
theorem lions_energyStableSplitting_iff_minEnergyRayleigh [Nontrivial V]
    (S : SubspaceSplittingSPD ι V) {C₀ : ℝ} (hC₀ : 0 < C₀) :
    S.HasEnergyStableSplitting C₀ ↔ C₀⁻¹ ≤ S.minEnergyRayleigh S.additiveSchwarzOp := by
  refine ⟨fun hS ↦ (S.le_minEnergyRayleigh_iff S.additiveSchwarzOp).2
    (coercive_energy_of_hasEnergyStableSplitting S hS), fun hmin ↦ ⟨hC₀, fun u ↦ ?_⟩⟩
  have hcoerc (w : V) : C₀⁻¹ * S.energyNorm w ^ 2 ≤ S.energyInner (S.additiveSchwarzOp w) w :=
    (mul_le_mul_of_nonneg_right hmin (sq_nonneg _)).trans
      (S.minEnergyRayleigh_mul_energyNorm_sq_le S.additiveSchwarzOp w)
  let e := additiveSchwarzEquivOfEnergyCoercive S (inv_pos.mpr hC₀) hcoerc
  let v := e.symm u; have hv : S.additiveSchwarzOp v = u := e.apply_symm_apply u
  refine ⟨fun i ↦ S.localProj i v, fun i ↦ S.localProj_mem i v,
    S.additiveSchwarzOp_apply v ▸ hv.symm, ?_⟩
  let s := ∑ i, S.energyNorm (S.localProj i v) ^ 2
  have hs_eq : s = S.energyInner u v :=
    (S.energyInner_additiveSchwarzOp_self v).symm.trans (hv ▸ rfl)
  have hv_sq : S.energyNorm v ^ 2 ≤ C₀ * s := (inv_mul_le_iff₀ hC₀).mp
    ((hcoerc v).trans_eq (S.energyInner_additiveSchwarzOp_self v))
  have hinner_sq : s ^ 2 ≤ S.energyNorm u ^ 2 * S.energyNorm v ^ 2 := by
    simpa [hs_eq, sq_abs, mul_pow] using (sq_le_sq₀ (abs_nonneg _) (mul_nonneg
      (S.energyNorm_nonneg u) (S.energyNorm_nonneg v))).2 (S.abs_energyInner_le_energyNorm u v)
  change s ≤ C₀ * S.energyNorm u ^ 2
  exact le_of_sq_le_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (mul_nonneg hC₀.le (sq_nonneg _))
    (by nlinarith [hinner_sq, mul_le_mul_of_nonneg_left hv_sq (sq_nonneg (S.energyNorm u))])

/-- Upper quadratic-form bound for `additiveSchwarzOp` via `HasEnergySCS E` and
`symmMatrixRayleighBound E`. -/
theorem additiveSchwarz_energyInner_le_scs (S : SubspaceSplittingSPD ι V)
    {E : Matrix ι ι ℝ} (hE : S.HasEnergySCS E) (u : V) :
    S.energyInner (S.additiveSchwarzOp u) u ≤ symmMatrixRayleighBound E * S.energyNorm u ^ 2 := by
  rcases hE with ⟨_, hE_nonneg, hE_bd⟩; let s := S.energyInner (S.additiveSchwarzOp u) u
  have hbd : S.energyNorm (∑ i : ι, S.localProj i u) ^ 2 ≤ symmMatrixRayleighBound E * s := by
    rw [S.energyNorm_sq, S.energyInner_sum_left]
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans ((S.energyInner_additiveSchwarzOp_self u) ▸
      quadForm_le_symmMatrixRayleighBound E (fun i ↦ S.energyNorm (S.localProj i u)))
    rw [S.energyInner_sum_right]; exact Finset.sum_le_sum fun j _ ↦
      (le_abs_self _).trans (hE_bd i j _ (S.localProj_mem i u) _ (S.localProj_mem j u))
  have hsq : s ^ 2 ≤ S.energyNorm (∑ i : ι, S.localProj i u) ^ 2 * S.energyNorm u ^ 2 := by
    rw [show s = S.energyInner (∑ i : ι, S.localProj i u) u by rw [← S.additiveSchwarzOp_apply u]]
    simpa [sq_abs, mul_pow] using (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (S.energyNorm_nonneg _)
      (S.energyNorm_nonneg _))).2 (S.abs_energyInner_le_energyNorm _ _)
  exact le_of_sq_le_mul (S.energyInner_additiveSchwarzOp_nonneg u)
    (mul_nonneg (symmMatrixRayleighBound_nonneg hE_nonneg) (sq_nonneg _))
    (by nlinarith [mul_le_mul_of_nonneg_right hbd (sq_nonneg (S.energyNorm u))])

/-- Upper bound `S.maxEnergyRayleigh S.additiveSchwarzOp ≤ symmMatrixRayleighBound E` under
`HasEnergySCS E`. -/
theorem additiveSchwarz_maxEnergyRayleigh_le_of_scs [Nontrivial V]
    (S : SubspaceSplittingSPD ι V) {E : Matrix ι ι ℝ} (hE : S.HasEnergySCS E) :
    S.maxEnergyRayleigh S.additiveSchwarzOp ≤ symmMatrixRayleighBound E :=
  (S.maxEnergyRayleigh_le_iff S.additiveSchwarzOp).2 (additiveSchwarz_energyInner_le_scs S hE)

/-- Coloring upper bound `S.maxEnergyRayleigh S.additiveSchwarzOp ≤ n_c` for an
`A`-orthogonal `n_c`-coloring. -/
theorem additiveSchwarz_maxEnergyRayleigh_le_of_coloring [Nontrivial V]
    (S : SubspaceSplittingSPD ι V) {n_c : ℕ} (hC : S.HasEnergyOrthogonalColoring n_c) :
    S.maxEnergyRayleigh S.additiveSchwarzOp ≤ (n_c : ℝ) := by
  rw [S.maxEnergyRayleigh_le_iff]; intro u; obtain ⟨color, hcolor⟩ := hC
  have hfiber (c : Fin n_c) : ∑ i ∈ Finset.univ.filter (fun i ↦ color i = c),
      S.energyNorm (S.localProj i u) ^ 2 ≤ S.energyNorm u ^ 2 := by
    let F := Finset.univ.filter (fun i ↦ color i = c); let p := ∑ i ∈ F, S.localProj i u
    have hp_sq : S.energyNorm p ^ 2 = ∑ i ∈ F, S.energyNorm (S.localProj i u) ^ 2 := by
      rw [S.energyNorm_sq]; simp only [p, S.energyInner_sum_left, S.energyInner_sum_right]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.sum_eq_single i (fun k hk hik ↦ hcolor i k
        ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hk).2.symm) hik.symm
        _ (S.localProj_mem i u) _ (S.localProj_mem k u)) (fun hi' ↦ absurd hi hi'), S.energyNorm_sq]
    have hp_in : S.energyNorm p ^ 2 = S.energyInner p u := by
      rw [hp_sq]; simp only [p, S.energyInner_sum_left]
      exact Finset.sum_congr rfl fun i _ ↦ (S.energyInner_localProj_self i u).symm
    have hle : S.energyNorm p ≤ S.energyNorm u := le_of_sq_le_mul (S.energyNorm_nonneg p)
      (S.energyNorm_nonneg u) <| by
        rw [hp_in, mul_comm]; exact (le_abs_self _).trans (S.abs_energyInner_le_energyNorm p u)
    exact hp_sq ▸ (sq_le_sq₀ (S.energyNorm_nonneg p) (S.energyNorm_nonneg u)).2 hle
  exact ((S.energyInner_additiveSchwarzOp_self u).trans
    (Finset.sum_fiberwise Finset.univ color _).symm).symm ▸
    (Finset.sum_le_sum fun c _ ↦ hfiber c).trans_eq (by simp)

/-- Two-sided quadratic-form sandwich for `S.additiveSchwarzOp` under stable splitting and SCS. -/
theorem additiveSchwarz_quadForm_sandwich (S : SubspaceSplittingSPD ι V)
    {C₀ : ℝ} {E : Matrix ι ι ℝ} (hS : S.HasEnergyStableSplitting C₀) (hE : S.HasEnergySCS E)
    (u : V) : C₀⁻¹ * S.energyNorm u ^ 2 ≤ S.energyInner (S.additiveSchwarzOp u) u ∧
      S.energyInner (S.additiveSchwarzOp u) u ≤ symmMatrixRayleighBound E * S.energyNorm u ^ 2 :=
  ⟨coercive_energy_of_hasEnergyStableSplitting S hS u, additiveSchwarz_energyInner_le_scs S hE u⟩

/-- **Additive Schwarz Eigenvalue and Condition-Number Sandwich**. -/
theorem additiveSchwarz_eigenvalue_sandwich [Nontrivial V] (S : SubspaceSplittingSPD ι V)
    {C₀ : ℝ} {E : Matrix ι ι ℝ} (hS : S.HasEnergyStableSplitting C₀) (hE : S.HasEnergySCS E) :
    C₀⁻¹ ≤ S.minEnergyRayleigh S.additiveSchwarzOp ∧
      S.maxEnergyRayleigh S.additiveSchwarzOp ≤ symmMatrixRayleighBound E ∧
      S.energyCondNumber S.additiveSchwarzOp ≤ C₀ * symmMatrixRayleighBound E :=
  ⟨(lions_energyStableSplitting_iff_minEnergyRayleigh S hS.1).1 hS,
   additiveSchwarz_maxEnergyRayleigh_le_of_scs S hE,
   (S.energyCondNumber_le_of_bounds (inv_pos.mpr hS.1)
     (coercive_energy_of_hasEnergyStableSplitting S hS)
     (additiveSchwarz_energyInner_le_scs S hE)).trans_eq (by rw [div_inv_eq_mul, mul_comm])⟩

/-- Condition-number bound for `additiveSchwarzOp` from a stable splitting and `n_c`-coloring. -/
theorem additiveSchwarz_energyCondNumber_le_of_coloring [Nontrivial V]
    (S : SubspaceSplittingSPD ι V) {C₀ : ℝ} {n_c : ℕ}
    (hS : S.HasEnergyStableSplitting C₀) (hC : S.HasEnergyOrthogonalColoring n_c) :
    S.energyCondNumber S.additiveSchwarzOp ≤ C₀ * (n_c : ℝ) :=
  (S.energyCondNumber_def _).symm ▸ (div_le_div₀ (Nat.cast_nonneg n_c)
    (additiveSchwarz_maxEnergyRayleigh_le_of_coloring S hC) (inv_pos.mpr hS.1)
    ((lions_energyStableSplitting_iff_minEnergyRayleigh S hS.1).1 hS)).trans_eq
    (by rw [div_inv_eq_mul, mul_comm])
end AdditiveSchwarzSandwich

/-! ### 5. Multiplicative Schwarz and Xu–Zikatanov Product Contraction Theorem -/

section MultiplicativeSchwarz
variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
namespace SubspaceSplittingSPD
/-- Sequential multiplicative Schwarz error-propagation steps `E_0 = id`,
`E_{k+1} = (id - S.localProj k) ∘L E_k`. -/
noncomputable def multiplicativeSchwarzStep {J : ℕ} (S : SubspaceSplittingSPD (Fin J) V) :
    ℕ → (V →L[ℝ] V)
  | 0 => ContinuousLinearMap.id ℝ V
  | k + 1 => if hk : k < J then
      (ContinuousLinearMap.id ℝ V - S.localProj ⟨k, hk⟩) ∘L S.multiplicativeSchwarzStep k
    else S.multiplicativeSchwarzStep k

@[simp] theorem multiplicativeSchwarzStep_zero {J : ℕ} (S : SubspaceSplittingSPD (Fin J) V) :
    S.multiplicativeSchwarzStep 0 = ContinuousLinearMap.id ℝ V := by rfl

theorem multiplicativeSchwarzStep_succ_of_lt {J : ℕ} (S : SubspaceSplittingSPD (Fin J) V)
    {k : ℕ} (hk : k < J) : S.multiplicativeSchwarzStep (k + 1) =
      (ContinuousLinearMap.id ℝ V - S.localProj ⟨k, hk⟩) ∘L S.multiplicativeSchwarzStep k := by
  rw [multiplicativeSchwarzStep]; simp [hk]

theorem multiplicativeSchwarzStep_succ_of_le {J : ℕ} (S : SubspaceSplittingSPD (Fin J) V)
    {k : ℕ} (hk : J ≤ k) : S.multiplicativeSchwarzStep (k + 1) =
      S.multiplicativeSchwarzStep k := by rw [multiplicativeSchwarzStep]; simp [Nat.not_lt.mpr hk]

/-- Full-sweep multiplicative Schwarz error propagator `E_J = (I - P_{J-1}) ⋯ (I - P_0)`. -/
noncomputable def multiplicativeSchwarzOp {J : ℕ} (S : SubspaceSplittingSPD (Fin J) V) :
    V →L[ℝ] V := S.multiplicativeSchwarzStep J

theorem multiplicativeSchwarzOp_def {J : ℕ} (S : SubspaceSplittingSPD (Fin J) V) :
    S.multiplicativeSchwarzOp = S.multiplicativeSchwarzStep J := by rfl

theorem energyNorm_multiplicativeSchwarzStep_le {J : ℕ} (S : SubspaceSplittingSPD (Fin J) V)
    (k : ℕ) (u : V) : S.energyNorm (S.multiplicativeSchwarzStep k u) ≤ S.energyNorm u := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hk : k < J
    · rw [S.multiplicativeSchwarzStep_succ_of_lt hk, ContinuousLinearMap.comp_apply, sub_apply,
        ContinuousLinearMap.id_apply]
      refine ((sq_le_sq₀ (S.energyNorm_nonneg _) (S.energyNorm_nonneg _)).1 ?_).trans ih
      linarith [S.energyNorm_sq_eq_add_localProj ⟨k, hk⟩ (S.multiplicativeSchwarzStep k u),
        sq_nonneg (S.energyNorm (S.localProj ⟨k, hk⟩ (S.multiplicativeSchwarzStep k u)))]
    · rw [S.multiplicativeSchwarzStep_succ_of_le (Nat.not_lt.mp hk)]; exact ih

theorem energyNorm_multiplicativeSchwarzOp_le {J : ℕ} (S : SubspaceSplittingSPD (Fin J) V)
    (u : V) : S.energyNorm (S.multiplicativeSchwarzOp u) ≤ S.energyNorm u :=
  S.multiplicativeSchwarzOp_def ▸ S.energyNorm_multiplicativeSchwarzStep_le J u

/-- Upper-triangular interaction condition (`ω₁ ≥ 0`). -/
def HasUpperInteractionBound {J : ℕ} (S : SubspaceSplittingSPD (Fin J) V) (ω₁ : ℝ) : Prop :=
  0 ≤ ω₁ ∧ ∀ v : Fin J → V, (∀ i, v i ∈ S.subspace i) →
    ∑ j : Fin J, S.energyNorm (S.localProj j (∑ i with j < i, v i) + v j) ^ 2 ≤
      (1 + ω₁) * ∑ j : Fin J, S.energyNorm (v j) ^ 2

theorem hasUpperInteractionBound_iff {J : ℕ} (S : SubspaceSplittingSPD (Fin J) V) (ω₁ : ℝ) :
    S.HasUpperInteractionBound ω₁ ↔ 0 ≤ ω₁ ∧ ∀ v : Fin J → V, (∀ i, v i ∈ S.subspace i) →
      ∑ j : Fin J, S.energyNorm (S.localProj j (∑ i with j < i, v i) + v j) ^ 2 ≤
        (1 + ω₁) * ∑ j : Fin J, S.energyNorm (v j) ^ 2 := by rfl

theorem HasUpperInteractionBound.mono {J : ℕ} {S : SubspaceSplittingSPD (Fin J) V} {ω₁ ω₂ : ℝ}
    (hU : S.HasUpperInteractionBound ω₁) (hω : ω₁ ≤ ω₂) : S.HasUpperInteractionBound ω₂ :=
  ⟨hU.1.trans hω, fun v hv ↦ (hU.2 v hv).trans
    (mul_le_mul_of_nonneg_right (by linarith) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))⟩
end SubspaceSplittingSPD
private lemma filter_lt_succ_eq_insert {J m : ℕ} (hm : m < J) :
    Finset.univ.filter (fun k : Fin J ↦ k.1 < m + 1) =
      insert ⟨m, hm⟩ (Finset.univ.filter fun k : Fin J ↦ k.1 < m) := by
  ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Fin.ext_iff]; omega

/-- Exact `A`-energy Pythagorean identity for multiplicative Schwarz. -/
theorem multiplicativeSchwarz_energy_pythagorean {J : ℕ} (S : SubspaceSplittingSPD (Fin J) V)
    (u : V) : S.energyNorm u ^ 2 - S.energyNorm (S.multiplicativeSchwarzOp u) ^ 2 =
      ∑ k : Fin J, S.energyNorm (S.localProj k (S.multiplicativeSchwarzStep k u)) ^ 2 := by
  have haux (m : ℕ) (hm : m ≤ J) : S.energyNorm u ^ 2 -
      S.energyNorm (S.multiplicativeSchwarzStep m u) ^ 2 = ∑ k ∈ Finset.univ.filter
        (fun k : Fin J ↦ k.1 < m), S.energyNorm (S.localProj k (S.multiplicativeSchwarzStep
          k.1 u)) ^ 2 := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hm_lt : m < J := Nat.lt_of_succ_le hm
      have h0 := S.energyNorm_sq_eq_add_localProj ⟨m, hm_lt⟩ (S.multiplicativeSchwarzStep m u)
      rw [S.multiplicativeSchwarzStep_succ_of_lt hm_lt, ContinuousLinearMap.comp_apply, sub_apply,
        ContinuousLinearMap.id_apply, filter_lt_succ_eq_insert hm_lt, Finset.sum_insert (by simp),
        ← ih hm_lt.le]; linarith
  have h := haux J le_rfl; rw [Finset.filter_true_of_mem fun k _ ↦ k.2] at h
  simpa [SubspaceSplittingSPD.multiplicativeSchwarzOp_def] using h

private lemma sum_matrix_mul_abs_le_rowSum {κ : Type*} [Fintype κ] {E : Matrix κ κ ℝ}
    (hsymm : ∀ i j, E i j = E j i) (hnn : ∀ i j, 0 ≤ E i j) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hrow : ∀ i, ∑ j, E i j ≤ ρ) (a b : κ → ℝ) :
    ∑ i, ∑ j, E i j * |a i| * |b j| ≤
      ρ * Real.sqrt (∑ i, a i ^ 2) * Real.sqrt (∑ j, b j ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (κ × κ))
    (fun p ↦ Real.sqrt (E p.1 p.2) * |a p.1|) (fun p ↦ Real.sqrt (E p.1 p.2) * |b p.2|)
  have hL : ∑ p : κ × κ, (Real.sqrt (E p.1 p.2) * |a p.1|) *
      (Real.sqrt (E p.1 p.2) * |b p.2|) = ∑ i, ∑ j, E i j * |a i| * |b j| := by
    rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl
      fun j _ ↦ by rw [mul_mul_mul_comm, Real.mul_self_sqrt (hnn i j), mul_assoc]
  have hR1 : ∑ p : κ × κ, (Real.sqrt (E p.1 p.2) * |a p.1|) ^ 2 ≤ ρ * ∑ i, a i ^ 2 := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]; dsimp only
    refine Finset.sum_le_sum fun i _ ↦ (Finset.sum_congr rfl fun j _ ↦ by
      rw [mul_pow, Real.sq_sqrt (hnn i j), sq_abs]).trans_le <| by
      rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hrow i) (sq_nonneg _)
  have hR2 : ∑ p : κ × κ, (Real.sqrt (E p.1 p.2) * |b p.2|) ^ 2 ≤ ρ * ∑ j, b j ^ 2 := by
    rw [Fintype.sum_prod_type]; dsimp only; rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ (Finset.sum_congr rfl fun i _ ↦ by
      rw [mul_pow, Real.sq_sqrt (hnn i j), sq_abs, hsymm]).trans_le <| by
      rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hrow j) (sq_nonneg _)
  rw [hL] at hcs
  have hsn (f : κ → ℝ) : 0 ≤ ∑ i, f i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg
    (mul_nonneg (hnn _ _) (abs_nonneg _)) (abs_nonneg _)) (by positivity)).1 <| hcs.trans <|
    (mul_le_mul hR1 hR2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (mul_nonneg hρ (hsn _))).trans_eq
      (by rw [mul_pow, mul_pow, Real.sq_sqrt (hsn a), Real.sq_sqrt (hsn b)]; ring)

private lemma sum_subset_energyInner_le_offDiag {J : ℕ} {S : SubspaceSplittingSPD (Fin J) V}
    {E_off : Matrix (Fin J) (Fin J) ℝ} (hE_symm : ∀ i j, E_off i j = E_off j i)
    (hE_nn : ∀ i j, 0 ≤ E_off i j) {ρ_off : ℝ} (hρ : 0 ≤ ρ_off)
    (hE_row : ∀ i : Fin J, ∑ j : Fin J, E_off i j ≤ ρ_off) {a b : Fin J → V}
    {F : Fin J → Finset (Fin J)} (hbd : ∀ j, ∀ i ∈ F j,
      S.energyInner (a j) (b i) ≤ E_off j i * S.energyNorm (a j) * S.energyNorm (b i)) :
    ∑ j : Fin J, ∑ i ∈ F j, S.energyInner (a j) (b i) ≤ ρ_off *
      Real.sqrt (∑ j, S.energyNorm (a j) ^ 2) * Real.sqrt (∑ i, S.energyNorm (b i) ^ 2) :=
  (Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i hi ↦ hbd j i hi).trans <|
    (Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun i _ _ ↦ mul_nonneg (mul_nonneg (hE_nn j i) (S.energyNorm_nonneg _))
        (S.energyNorm_nonneg _)).trans <| by
      simpa only [abs_of_nonneg (S.energyNorm_nonneg _)] using
        sum_matrix_mul_abs_le_rowSum hE_symm hE_nn hρ hE_row
          (fun j ↦ S.energyNorm (a j)) (fun i ↦ S.energyNorm (b i))

/-- Derivation of `HasUpperInteractionBound (ρ_off + ρ_off ^ 2)` from `HasEnergySCS E` with
off-diagonal row-sum bound `∑ j ≠ i, E i j ≤ ρ_off`. -/
theorem hasUpperInteractionBound_of_offDiagRowSum_le {J : ℕ} {S : SubspaceSplittingSPD (Fin J) V}
    {E : Matrix (Fin J) (Fin J) ℝ} (hE : S.HasEnergySCS E) {ρ_off : ℝ} (hρ : 0 ≤ ρ_off)
    (hrow : ∀ i : Fin J, ∑ j ∈ Finset.univ.erase i, E i j ≤ ρ_off) :
    S.HasUpperInteractionBound (ρ_off + ρ_off ^ 2) := by
  classical rcases hE with ⟨hE_symm, hE_nn, hE_bd⟩
  let E_off : Matrix (Fin J) (Fin J) ℝ := Matrix.of fun i j ↦ if i = j then 0 else E i j
  have hE_off_symm (i j : Fin J) : E_off i j = E_off j i := by
    by_cases h : i = j <;> simp [E_off, h, Ne.symm, hE_symm]
  have hE_off_nn (i j : Fin J) : 0 ≤ E_off i j := by
    dsimp [E_off]; split_ifs; exacts [le_rfl, hE_nn i j]
  have hE_off_row (i : Fin J) : ∑ j : Fin J, E_off i j ≤ ρ_off := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [E_off, Matrix.of_apply, ↓reduceIte, zero_add]
    exact (Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1.symm]).trans_le
      (hrow i)
  refine ⟨add_nonneg hρ (sq_nonneg ρ_off), fun v hv ↦ ?_⟩
  let z : Fin J → V := fun j ↦ S.localProj j (∑ i with j < i, v i)
  have hz_mem (j : Fin J) : z j ∈ S.subspace j := S.localProj_mem j _
  have hsn (f : Fin J → V) : 0 ≤ ∑ j, S.energyNorm (f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcross_eq : 2 * ∑ j : Fin J, S.energyInner (z j) (v j) =
      ∑ j : Fin J, ∑ i ∈ Finset.univ.erase j, S.energyInner (v j) (v i) := by
    have ht (j : Fin J) : S.energyInner (z j) (v j) =
        ∑ i : Fin J, if j < i then S.energyInner (v j) (v i) else 0 := by
      dsimp only [z]; rw [S.energyInner_localProj_eq_of_mem _ (hv j), S.energyInner_sum_left,
        Finset.sum_filter]
      exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> [exact S.energyInner_symm _ _; rfl]
    simp_rw [ht, two_mul]; conv_lhs => rhs; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
    simp only [lt_self_iff_false, ↓reduceIte, add_zero, zero_add]
    exact Finset.sum_congr rfl fun i hi ↦ by
      rcases lt_or_gt_of_ne (Finset.mem_erase.mp hi).1 with h | h
      · simp only [h, lt_asymm h, ↓reduceIte, zero_add]; exact S.energyInner_symm _ _
      · simp [h, lt_asymm h]
  have hcross_bd : 2 * ∑ j : Fin J, S.energyInner (z j) (v j) ≤
      ρ_off * ∑ j : Fin J, S.energyNorm (v j) ^ 2 := hcross_eq ▸
    (sum_subset_energyInner_le_offDiag hE_off_symm hE_off_nn hρ hE_off_row fun j i hi ↦ by
      simpa [E_off, (Finset.mem_erase.mp hi).1.symm] using (le_abs_self _).trans
        (hE_bd j i _ (hv j) _ (hv i))).trans_eq (by rw [mul_assoc, Real.mul_self_sqrt (hsn v)])
  have hz_bd : ∑ j : Fin J, S.energyNorm (z j) ^ 2 ≤
      ρ_off ^ 2 * ∑ j : Fin J, S.energyNorm (v j) ^ 2 := by
    have hZ_eq : ∑ j, S.energyNorm (z j) ^ 2 = ∑ j : Fin J,
        ∑ i ∈ Finset.univ.filter (fun i : Fin J ↦ j < i), S.energyInner (z j) (v i) :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [S.energyNorm_sq, S.energyInner_symm]; dsimp only [z]
        rw [S.energyInner_localProj_eq_of_mem _ (hz_mem j), S.energyInner_symm,
          S.energyInner_sum_right]
    have hZ_bd := sum_subset_energyInner_le_offDiag (S := S) (a := z) (b := v)
      (F := fun j ↦ Finset.univ.filter (fun i : Fin J ↦ j < i)) hE_off_symm hE_off_nn hρ
      hE_off_row fun j i hi ↦ by
        dsimp [E_off]; split_ifs
        exacts [absurd ‹_› (ne_of_lt (Finset.mem_filter.mp hi).2),
          (le_abs_self _).trans (hE_bd j i _ (hz_mem j) _ (hv i))]
    have hrt : Real.sqrt (∑ j, S.energyNorm (z j) ^ 2) ≤
        ρ_off * Real.sqrt (∑ j, S.energyNorm (v j) ^ 2) :=
      le_of_sq_le_mul (Real.sqrt_nonneg _) (mul_nonneg hρ (Real.sqrt_nonneg _))
        (by rw [Real.sq_sqrt (hsn z)]; linarith [hZ_eq ▸ hZ_bd])
    have hsq := (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hρ (Real.sqrt_nonneg _))).2 hrt
    rwa [mul_pow, Real.sq_sqrt (hsn z), Real.sq_sqrt (hsn v)] at hsq
  change ∑ j : Fin J, S.energyNorm (z j + v j) ^ 2 ≤
    (1 + (ρ_off + ρ_off ^ 2)) * ∑ j : Fin J, S.energyNorm (v j) ^ 2
  simp_rw [fun j ↦ S.energyNorm_add_sq (z j) (v j), Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith

/-- Derivation of `HasUpperInteractionBound (ρ + ρ ^ 2)` from `HasEnergySCS E` and row sums
bounded by `ρ`. -/
theorem hasUpperInteractionBound_of_rowSum_le {J : ℕ} {S : SubspaceSplittingSPD (Fin J) V}
    {E : Matrix (Fin J) (Fin J) ℝ} (hE : S.HasEnergySCS E) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hrow : ∀ i : Fin J, ∑ j, E i j ≤ ρ) : S.HasUpperInteractionBound (ρ + ρ ^ 2) :=
  hasUpperInteractionBound_of_offDiagRowSum_le hE hρ fun i ↦ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.erase_subset i Finset.univ) fun j _ _ ↦ hE.2.1 i j).trans (hrow i)

/-- **Xu–Zikatanov Product Contraction Theorem**:
`‖E_J u‖_A² ≤ (1 - (C₀ * (1 + ω₁))⁻¹) * ‖u‖_A²` and `1 - (C₀ * (1 + ω₁))⁻¹ < 1`. -/
theorem xuZikatanov_multiplicativeSchwarz_contraction {J : ℕ}
    (S : SubspaceSplittingSPD (Fin J) V) {C₀ ω₁ : ℝ}
    (hS : S.HasEnergyStableSplitting C₀) (hU : S.HasUpperInteractionBound ω₁) (u : V) :
    S.energyNorm (S.multiplicativeSchwarzOp u) ^ 2 ≤
      (1 - (C₀ * (1 + ω₁))⁻¹) * S.energyNorm u ^ 2 ∧ 1 - (C₀ * (1 + ω₁))⁻¹ < 1 := by
  obtain ⟨hC₀_pos, hsplit⟩ := hS; obtain ⟨_, hupper⟩ := hU
  have h1ω_pos : 0 < 1 + ω₁ := by linarith
  have hden_pos : 0 < C₀ * (1 + ω₁) := mul_pos hC₀_pos h1ω_pos
  refine ⟨?_, sub_lt_self 1 (inv_pos.mpr hden_pos)⟩; by_cases hu : u = 0; · simp [hu]
  obtain ⟨w, hw_mem, hw_sum, hw_bd⟩ := hsplit u
  let p : Fin J → V := fun k ↦ S.localProj k (S.multiplicativeSchwarzStep k u)
  let q : Fin J → V := fun j ↦ S.localProj j (∑ i with j < i, w i) + w j
  have htel (k : ℕ) (hk : k ≤ J) : u - S.multiplicativeSchwarzStep k u =
      ∑ m ∈ Finset.univ.filter (fun m : Fin J ↦ m.1 < k), p m := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_lt : k < J := Nat.lt_of_succ_le hk
      rw [filter_lt_succ_eq_insert hk_lt, Finset.sum_insert (by simp), ← ih hk_lt.le,
        S.multiplicativeSchwarzStep_succ_of_lt hk_lt, ContinuousLinearMap.comp_apply, sub_apply,
        ContinuousLinearMap.id_apply]; simp [p]; abel
  have hu_sq_eq : S.energyNorm u ^ 2 = ∑ j : Fin J, S.energyInner (p j) (q j) := by
    have hterm (j : Fin J) : S.energyInner u (w j) = S.energyInner (p j) (w j) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin J ↦ i < j), S.energyInner (p i) (w j) := by
      rw [eq_add_of_sub_eq' (htel j.1 j.2.le), S.energyInner_add_left,
        (S.energyInner_localProj_eq_of_mem _ (hw_mem j)).symm, S.energyInner_sum_left]
      simp only [Fin.lt_def]; rfl
    rw [S.energyNorm_sq]; nth_rw 2 [hw_sum]; rw [S.energyInner_sum_right]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_filter]
    rw [Finset.sum_comm (f := fun j i ↦ if i < j then S.energyInner (p i) (w j) else 0)]
    have hp_proj (j : Fin J) : S.energyInner (p j) (∑ i with j < i, w i) =
        S.energyInner (p j) (S.localProj j (∑ i with j < i, w i)) := by
      rw [S.energyInner_symm, ← S.energyInner_localProj_eq_of_mem _ (S.localProj_mem j _),
        S.energyInner_symm]
    simp_rw [← Finset.sum_filter, ← S.energyInner_sum_right, hp_proj,
      ← Finset.sum_add_distrib, ← S.energyInner_add_right, add_comm (w _)]; rfl
  have hcs_sq := ((sq_le_sq₀ (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ mul_nonneg
    (S.energyNorm_nonneg _) (S.energyNorm_nonneg _))).2 (hu_sq_eq ▸ Finset.sum_le_sum fun j _ ↦
    (le_abs_self _).trans (S.abs_energyInner_le_energyNorm _ _))).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ S.energyNorm (p j))
      (fun j ↦ S.energyNorm (q j)))
  have hprod := hcs_sq.trans (mul_le_mul_of_nonneg_left ((hupper w hw_mem).trans
    (mul_le_mul_of_nonneg_left hw_bd h1ω_pos.le)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hu_sq := le_of_mul_le_mul_right (by linarith [sq (S.energyNorm u ^ 2)] :
    S.energyNorm u ^ 2 * S.energyNorm u ^ 2 ≤
      (C₀ * (1 + ω₁) * ∑ j, S.energyNorm (p j) ^ 2) * S.energyNorm u ^ 2)
    (sq_pos_of_ne_zero (mt (S.energyNorm_eq_zero_iff u).mp hu))
  rw [← div_le_iff₀' hden_pos, div_eq_inv_mul] at hu_sq
  linarith [(multiplicativeSchwarz_energy_pythagorean S u).symm]

/-- Iterated geometric contraction for `m` sweeps of multiplicative Schwarz. -/
theorem xuZikatanov_multiplicativeSchwarz_iter_contraction {J : ℕ}
    (S : SubspaceSplittingSPD (Fin J) V) {C₀ ω₁ : ℝ}
    (hS : S.HasEnergyStableSplitting C₀) (hU : S.HasUpperInteractionBound ω₁) (m : ℕ) (u : V) :
    S.energyNorm ((S.multiplicativeSchwarzOp ^ m) u) ^ 2 ≤
      (1 - (C₀ * (1 + ω₁))⁻¹) ^ m * S.energyNorm u ^ 2 := by
  rcases subsingleton_or_nontrivial V with _ | _; · simp [Subsingleton.elim u 0]
  have hq : 0 ≤ 1 - (C₀ * (1 + ω₁))⁻¹ := let ⟨w, hw⟩ := exists_ne (0 : V)
    nonneg_of_mul_nonneg_left (le_trans (sq_nonneg _)
      (xuZikatanov_multiplicativeSchwarz_contraction S hS hU w).1)
      (sq_pos_of_ne_zero (mt (S.energyNorm_eq_zero_iff w).mp hw))
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ' S.multiplicativeSchwarzOp m, mul_apply_eq_comp]
    exact ((xuZikatanov_multiplicativeSchwarz_contraction S hS hU _).1).trans
      ((mul_le_mul_of_nonneg_left ih hq).trans_eq
        (by rw [← mul_assoc, ← pow_succ' (1 - (C₀ * (1 + ω₁))⁻¹) m]))

/-- Multiplicative Schwarz contraction directly from `HasEnergySCS` and row-sum bound `ρ`. -/
theorem xuZikatanov_multiplicativeSchwarz_contraction_of_scs {J : ℕ}
    (S : SubspaceSplittingSPD (Fin J) V) {C₀ ρ : ℝ} {E : Matrix (Fin J) (Fin J) ℝ}
    (hS : S.HasEnergyStableSplitting C₀) (hE : S.HasEnergySCS E) (hρ : 0 ≤ ρ)
    (hrow : ∀ i : Fin J, ∑ j, E i j ≤ ρ) (u : V) :
    S.energyNorm (S.multiplicativeSchwarzOp u) ^ 2 ≤
      (1 - (C₀ * (1 + (ρ + ρ ^ 2)))⁻¹) * S.energyNorm u ^ 2 ∧
      1 - (C₀ * (1 + (ρ + ρ ^ 2)))⁻¹ < 1 :=
  xuZikatanov_multiplicativeSchwarz_contraction S hS
    (hasUpperInteractionBound_of_rowSum_le hE hρ hrow) u
end MultiplicativeSchwarz

/-! ### 6. Block-SPD Schur Complement Interface Lemma and PCG Contraction Factor -/

section SchurComplement
variable {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [CompleteSpace V₁]
  [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [CompleteSpace V₂]
/-- Interface Schur complement operator `S_Γ = A₂₂ - A₁₂† A₁₁⁻¹ A₁₂ : V₂ →L[ℝ] V₂`. -/
noncomputable def schurComplementOp (A₁₁ : V₁ →L[ℝ] V₁) (A₁₂ : V₂ →L[ℝ] V₁)
    (A₂₂ : V₂ →L[ℝ] V₂) : V₂ →L[ℝ] V₂ := A₂₂ - A₁₂.adjoint ∘L Ring.inverse A₁₁ ∘L A₁₂

/-- Definitional unfolding of `schurComplementOp`. -/
theorem schurComplementOp_def (A₁₁ : V₁ →L[ℝ] V₁) (A₁₂ : V₂ →L[ℝ] V₁) (A₂₂ : V₂ →L[ℝ] V₂) :
    schurComplementOp A₁₁ A₁₂ A₂₂ = A₂₂ - A₁₂.adjoint ∘L Ring.inverse A₁₁ ∘L A₁₂ := by rfl

/-- **Block-SPD Schur Complement Lemma**: `schurComplementOp A₁₁ A₁₂ A₂₂` is SPD with coercivity
`c` and satisfies the Dirichlet/Steklov–Poincaré minimum-energy equivalence. -/
theorem schurComplement_spd_and_energy_equiv {A₁₁ : V₁ →L[ℝ] V₁} {A₁₂ : V₂ →L[ℝ] V₁}
    {A₂₂ : V₂ →L[ℝ] V₂} (h₁₁ : IsSelfAdjoint A₁₁) (h₂₂ : IsSelfAdjoint A₂₂) {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ (x₁ : V₁) (y : V₂),
      c * (‖x₁‖ ^ 2 + ‖y‖ ^ 2) ≤ ⟪A₁₁ x₁, x₁⟫_ℝ + 2 * ⟪x₁, A₁₂ y⟫_ℝ + ⟪A₂₂ y, y⟫_ℝ) :
    IsSelfAdjoint (schurComplementOp A₁₁ A₁₂ A₂₂) ∧
      (∀ y : V₂, c * ‖y‖ ^ 2 ≤ ⟪schurComplementOp A₁₁ A₁₂ A₂₂ y, y⟫_ℝ) ∧
      (∀ y : V₂, IsLeast {r : ℝ | ∃ x₁ : V₁, r = ⟪A₁₁ x₁, x₁⟫_ℝ + 2 * ⟪x₁, A₁₂ y⟫_ℝ +
        ⟪A₂₂ y, y⟫_ℝ} ⟪schurComplementOp A₁₁ A₁₂ A₂₂ y, y⟫_ℝ) ∧
      (∀ y : V₂, ⟪schurComplementOp A₁₁ A₁₂ A₂₂ y, y⟫_ℝ ≤ ‖A₂₂‖ * ‖y‖ ^ 2) := by
  let M := ContinuousLinearMap.blockOp A₁₁ A₁₂ A₁₂.adjoint A₂₂
  have hMquad (x₁ : V₁) (y : V₂) : ⟪WithLp.toLp 2 (x₁, y), M (WithLp.toLp 2 (x₁, y))⟫_ℝ =
      ⟪A₁₁ x₁, x₁⟫_ℝ + 2 * ⟪x₁, A₁₂ y⟫_ℝ + ⟪A₂₂ y, y⟫_ℝ := by
    have hin := ContinuousLinearMap.inner_blockOp_apply A₁₁ A₁₂ A₁₂.adjoint A₂₂
      (WithLp.toLp 2 (x₁, y)) (WithLp.toLp 2 (x₁, y))
    simp only [WithLp.toLp_fst, WithLp.toLp_snd] at hin
    rw [hin, real_inner_comm x₁ (A₁₁ x₁), real_inner_comm y (A₂₂ y),
      ContinuousLinearMap.adjoint_inner_right, real_inner_comm (A₁₂ y) x₁]; ring
  obtain ⟨h11_sp, hS_sp⟩ := (ContinuousLinearMap.isStrictlyPositive_blockOp_iff_11 A₁₁ A₁₂ A₂₂).mp
    (ContinuousLinearMap.isStrictlyPositive_iff_exists_coercive.mpr
      ⟨ContinuousLinearMap.isSelfAdjoint_blockOp_iff.mpr ⟨h₁₁, h₂₂,
        (ContinuousLinearMap.adjoint_adjoint A₁₂).symm⟩, c, hc, fun x ↦ by
        rw [RCLike.re_to_real, show x = WithLp.toLp 2 (x.fst, x.snd) from
          WithLp.ofLp_injective 2 rfl, WithLp.prod_norm_sq_eq_of_L2, hMquad]
        exact hcoerc x.fst x.snd⟩)
  have hS_eq : schurComplementOp A₁₁ A₁₂ A₂₂ =
      ContinuousLinearMap.opSchurComplement11 (Ring.inverse A₁₁) A₁₂ A₁₂.adjoint A₂₂ := by rfl
  have hquad (x₁ : V₁) (y : V₂) : ⟪A₁₁ x₁, x₁⟫_ℝ + 2 * ⟪x₁, A₁₂ y⟫_ℝ + ⟪A₂₂ y, y⟫_ℝ =
      ⟪A₁₁ (x₁ + Ring.inverse A₁₁ (A₁₂ y)), x₁ + Ring.inverse A₁₁ (A₁₂ y)⟫_ℝ +
      ⟪schurComplementOp A₁₁ A₁₂ A₂₂ y, y⟫_ℝ := by
    have hre := ContinuousLinearMap.re_inner_blockOp_self_eq_add_opSchurComplement11
      A₁₂ A₂₂ h₁₁ (Ring.mul_inverse_cancel A₁₁ h11_sp.isUnit) (WithLp.toLp 2 (x₁, y))
    simp only [RCLike.re_to_real, WithLp.toLp_fst, WithLp.toLp_snd, ← hS_eq] at hre
    linarith [hMquad x₁ y, hre, real_inner_comm x₁ (A₁₁ x₁),
      real_inner_comm (x₁ + Ring.inverse A₁₁ (A₁₂ y)) (A₁₁ (x₁ + Ring.inverse A₁₁ (A₁₂ y))),
      real_inner_comm y (schurComplementOp A₁₁ A₁₂ A₂₂ y)]
  have hleast (y : V₂) : IsLeast {r : ℝ | ∃ x₁ : V₁, r = ⟪A₁₁ x₁, x₁⟫_ℝ + 2 * ⟪x₁, A₁₂ y⟫_ℝ +
      ⟪A₂₂ y, y⟫_ℝ} ⟪schurComplementOp A₁₁ A₁₂ A₂₂ y, y⟫_ℝ :=
    ⟨⟨-Ring.inverse A₁₁ (A₁₂ y), by rw [hquad]; simp⟩, fun _ ⟨x₁, h⟩ ↦ h ▸ by
      rw [hquad]; linarith [(ContinuousLinearMap.nonneg_iff_isPositive.mp
        h11_sp.nonneg).inner_nonneg_left (x₁ + Ring.inverse A₁₁ (A₁₂ y))]⟩
  refine ⟨(ContinuousLinearMap.isStrictlyPositive_iff_exists_coercive.mp (hS_eq ▸ hS_sp)).1,
    fun y ↦ (by nlinarith [hc.le, sq_nonneg ‖-Ring.inverse A₁₁ (A₁₂ y)‖] : c * ‖y‖ ^ 2 ≤
      c * (‖-Ring.inverse A₁₁ (A₁₂ y)‖ ^ 2 + ‖y‖ ^ 2)).trans ((hcoerc _ y).trans_eq (by
        rw [hquad]; simp)), hleast, fun y ↦ ?_⟩
  have h0 := (hleast y).2 ⟨0, rfl⟩
  simp only [map_zero, inner_zero_left, mul_zero, add_zero, zero_add] at h0
  exact h0.trans <| (real_inner_le_norm _ _).trans <|
    (mul_le_mul_of_nonneg_right (A₂₂.le_opNorm y) (norm_nonneg y)).trans_eq (by ring)

/-- Induced `SubspaceSplittingSPD` on `V₂` from the interface Schur complement. -/
noncomputable def schurSubspaceSplittingSPD {ι : Type v} {A₁₁ : V₁ →L[ℝ] V₁} {A₁₂ : V₂ →L[ℝ] V₁}
    {A₂₂ : V₂ →L[ℝ] V₂} (h₁₁ : IsSelfAdjoint A₁₁) (h₂₂ : IsSelfAdjoint A₂₂) {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ (x₁ : V₁) (y : V₂),
      c * (‖x₁‖ ^ 2 + ‖y‖ ^ 2) ≤ ⟪A₁₁ x₁, x₁⟫_ℝ + 2 * ⟪x₁, A₁₂ y⟫_ℝ + ⟪A₂₂ y, y⟫_ℝ)
    (subspace : ι → Submodule ℝ V₂) (isClosed : ∀ i : ι, IsClosed (subspace i : Set V₂))
    (iSup_eq_top : ⨆ i : ι, subspace i = ⊤) : SubspaceSplittingSPD ι V₂ where
  op := schurComplementOp A₁₁ A₁₂ A₂₂
  isSelfAdjoint := (schurComplement_spd_and_energy_equiv h₁₁ h₂₂ hc hcoerc).1
  coercivity := c; coercivity_pos := hc
  coercivity_le := (schurComplement_spd_and_energy_equiv h₁₁ h₂₂ hc hcoerc).2.1
  subspace := subspace; isClosed := isClosed; iSup_eq_top := iSup_eq_top
end SchurComplement
section PCGContraction
/-- Chebyshev PCG contraction factor `(√κ - 1) / (√κ + 1)`. -/
noncomputable def pcgContractionFactor (κ : ℝ) : ℝ := (Real.sqrt κ - 1) / (Real.sqrt κ + 1)

theorem pcgContractionFactor_def (κ : ℝ) :
    pcgContractionFactor κ = (Real.sqrt κ - 1) / (Real.sqrt κ + 1) := by rfl

@[simp] theorem pcgContractionFactor_one : pcgContractionFactor 1 = 0 := by
  simp [pcgContractionFactor_def]

theorem pcgContractionFactor_nonneg {κ : ℝ} (hκ : 1 ≤ κ) : 0 ≤ pcgContractionFactor κ :=
  pcgContractionFactor_def κ ▸ div_nonneg (sub_nonneg.mpr
    (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hκ)) (by positivity)

theorem pcgContractionFactor_lt_one (κ : ℝ) : pcgContractionFactor κ < 1 := by
  rw [pcgContractionFactor_def, div_lt_one (by positivity)]; linarith

theorem pcgContractionFactor_mono {κ₁ κ₂ : ℝ} (h₁₂ : κ₁ ≤ κ₂) :
    pcgContractionFactor κ₁ ≤ pcgContractionFactor κ₂ := by
  have hid (κ : ℝ) : pcgContractionFactor κ = 1 - 2 / (Real.sqrt κ + 1) := by
    rw [pcgContractionFactor_def]; have hp : Real.sqrt κ + 1 ≠ 0 := by positivity
    field_simp [hp]; ring
  rw [hid κ₁, hid κ₂]; have : 0 < Real.sqrt κ₁ + 1 := by positivity
  have hs := Real.sqrt_le_sqrt h₁₂; gcongr

/-- PCG contraction-factor bound for additive Schwarz from stable splitting and SCS matrix `E`. -/
theorem additiveSchwarz_pcgContractionFactor_le {ι : Type v} {V : Type u} [Fintype ι]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [Nontrivial V]
    (S : SubspaceSplittingSPD ι V) {C₀ : ℝ} {E : Matrix ι ι ℝ}
    (hS : S.HasEnergyStableSplitting C₀) (hE : S.HasEnergySCS E) :
    pcgContractionFactor (S.energyCondNumber S.additiveSchwarzOp) ≤
      pcgContractionFactor (C₀ * symmMatrixRayleighBound E) ∧
      pcgContractionFactor (C₀ * symmMatrixRayleighBound E) < 1 :=
  ⟨pcgContractionFactor_mono (additiveSchwarz_eigenvalue_sandwich S hS hE).2.2,
    pcgContractionFactor_lt_one _⟩

private lemma chebyshev_T_eval_half_add_inv {z : ℝ} (hz : z ≠ 0) :
    ∀ k : ℕ, (Polynomial.Chebyshev.T ℝ k).eval ((z + z⁻¹) / 2) = (z ^ k + (z⁻¹) ^ k) / 2
  | 0 => by norm_num
  | 1 => by simp
  | k + 2 => by
    have hrec : Polynomial.Chebyshev.T ℝ ((k + 2 : ℕ) : ℤ) = 2 * Polynomial.X *
        Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ) - Polynomial.Chebyshev.T ℝ k := by
      simpa only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, add_assoc] using
        Polynomial.Chebyshev.T_add_two ℝ k
    rw [hrec]; simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X, chebyshev_T_eval_half_add_inv hz (k + 1), chebyshev_T_eval_half_add_inv
      hz k, pow_succ', inv_pow]; field_simp [hz, pow_ne_zero k hz]; ring

private lemma exists_chebyshev_residualPoly {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (k : ℕ) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ k ∧ p.eval 0 = 1 ∧ ∀ t ∈ Set.Icc μ L,
      |p.eval t| ≤ 2 * pcgContractionFactor (L / μ) ^ k := by
  have hlin (a b : ℝ) : (Polynomial.C a - Polynomial.C b * Polynomial.X).natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp)
      ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
  rcases eq_or_lt_of_le hμL with rfl | hlt
  · let q : Polynomial ℝ := 1 - Polynomial.C μ⁻¹ * Polynomial.X
    have hq : q.natDegree ≤ 1 := hlin 1 μ⁻¹
    refine ⟨q ^ k, Polynomial.natDegree_pow_le.trans
      ((Nat.mul_le_mul_left k hq).trans (Nat.mul_one k).le), by simp [q], fun t ht ↦ ?_⟩
    rw [Polynomial.eval_pow, show q.eval t = 0 by simp [q, le_antisymm ht.2 ht.1, hμ.ne'],
      div_self hμ.ne', pcgContractionFactor_one, abs_of_nonneg (pow_nonneg le_rfl k)]
    exact le_mul_of_one_le_left (pow_nonneg le_rfl k) one_le_two
  let κ := L / μ; have hκ_gt : 1 < κ := (one_lt_div hμ).mpr hlt
  have hsqrt_gt : 1 < Real.sqrt κ := by rwa [Real.lt_sqrt zero_le_one, one_pow]
  let γ := pcgContractionFactor κ
  have hγ_pos : 0 < γ := div_pos (sub_pos.mpr hsqrt_gt) (by positivity)
  have hsub_pos := sub_pos.mpr hlt
  let ψ := Polynomial.C ((L + μ) / (L - μ)) - Polynomial.C (2 / (L - μ)) * Polynomial.X
  have hψ0 : ψ.eval 0 = (γ⁻¹ + (γ⁻¹)⁻¹) / 2 := by
    simp only [ψ, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
      mul_zero, sub_zero, inv_inv, γ, pcgContractionFactor_def]
    have hsq : Real.sqrt κ ^ 2 = κ := Real.sq_sqrt (by positivity)
    have hκs : κ - 1 ≠ 0 := sub_ne_zero.mpr hκ_gt.ne'
    have hs : Real.sqrt κ + 1 ≠ 0 := (by positivity); have hs' := sub_ne_zero.mpr hsqrt_gt.ne'
    rw [show (L + μ) / (L - μ) = (κ + 1) / (κ - 1) by
      rw [show L = κ * μ from (div_mul_cancel₀ L hμ.ne').symm]; field_simp [hμ.ne', hκs], inv_div]
    field_simp [hs, hs', hκs]; linear_combination 2 * (κ + 1) * (by linear_combination hsq :
      (Real.sqrt κ + 1) * (Real.sqrt κ - 1) = κ - 1) - 2 * (κ - 1) * hsq
  let Q := (Polynomial.Chebyshev.T ℝ k).comp ψ
  have hQ0_ge : (γ⁻¹) ^ k / 2 ≤ Q.eval 0 := by
    rw [Polynomial.eval_comp, hψ0, chebyshev_T_eval_half_add_inv (inv_ne_zero hγ_pos.ne') k,
      inv_inv]; linarith [pow_nonneg hγ_pos.le k]
  have hQ0_pos : 0 < Q.eval 0 := lt_of_lt_of_le (by positivity) hQ0_ge
  let p := Polynomial.C (Q.eval 0)⁻¹ * Q
  refine ⟨p, (Polynomial.natDegree_C_mul_le _ _).trans ?_,
    by simp [p, inv_mul_cancel₀ hQ0_pos.ne'], fun t ht ↦ ?_⟩
  · rw [Polynomial.natDegree_comp, Polynomial.Chebyshev.natDegree_T ℝ k, Int.natAbs_natCast]
    exact (Nat.mul_le_mul_left k (hlin _ _)).trans (Nat.mul_one k).le
  rw [show p.eval t = (Q.eval 0)⁻¹ * (Polynomial.Chebyshev.T ℝ k).eval (ψ.eval t) by simp [p, Q],
    abs_mul, abs_of_pos (inv_pos.mpr hQ0_pos)]
  have hψt : |ψ.eval t| ≤ 1 := by
    rw [show ψ.eval t = (L + μ - 2 * t) / (L - μ) by simp only [ψ, Polynomial.eval_sub,
      Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]; ring, abs_div,
      abs_of_pos hsub_pos, div_le_one hsub_pos, abs_le]
    exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  exact ((mul_le_mul_of_nonneg_left (Polynomial.Chebyshev.abs_eval_T_real_le_one k hψt)
    (inv_nonneg.mpr hQ0_pos.le)).trans_eq (mul_one _)).trans ((inv_anti₀ (by positivity)
    hQ0_ge).trans_eq (by rw [inv_div, div_eq_mul_inv, inv_pow, inv_inv]))

/-- **Hilbert-Space Chebyshev PCG Polynomial Contraction Bound**. -/
theorem additiveSchwarz_chebyshev_polynomial_contraction {ι : Type v} {V : Type u} [Fintype ι]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] (S : SubspaceSplittingSPD ι V)
    {C₀ : ℝ} {E : Matrix ι ι ℝ} (hS : S.HasEnergyStableSplitting C₀) (hE : S.HasEnergySCS E)
    (k : ℕ) (e₀ : V) : ∃ c : Fin k → ℝ,
      S.energyNorm (e₀ + ∑ j : Fin k, c j • ((S.additiveSchwarzOp ^ (j.1 + 1)) e₀)) ≤
        2 * pcgContractionFactor (C₀ * symmMatrixRayleighBound E) ^ k * S.energyNorm e₀ := by
  let μ : ℝ := C₀⁻¹; let L : ℝ := symmMatrixRayleighBound E; have hμ_pos : 0 < μ := inv_pos.mpr hS.1
  rcases subsingleton_or_nontrivial V with _ | _
  · exact ⟨fun _ ↦ 0, by simp [Subsingleton.elim e₀ 0]⟩
  have hL_ge : μ ≤ L := by
    obtain ⟨hmin, hmax, -⟩ := additiveSchwarz_eigenvalue_sandwich S hS hE
    exact hmin.trans ((S.minEnergyRayleigh_le_maxEnergyRayleigh S.additiveSchwarzOp).trans hmax)
  let Ttilde : V →L[ℝ] V := S.sqrtEquiv.toContinuousLinearMap ∘L
    (S.additiveSchwarzOp ∘L S.sqrtEquiv.symm.toContinuousLinearMap)
  have hT_sa : IsSelfAdjoint Ttilde := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    fun x y ↦ by simpa [Ttilde, S.energyInner_eq_inner_sqrtEquiv] using
      S.energyInner_additiveSchwarzOp_symm (S.sqrtEquiv.symm x) (S.sqrtEquiv.symm y)
  have hT_lo : μ • (1 : V →L[ℝ] V) ≤ Ttilde :=
    (ContinuousLinearMap.smul_one_le_iff_lowerFormBoundOn hT_sa).2
      ((ContinuousLinearMap.lowerFormBoundOn_iff _ _ _).2 fun x _ ↦ by
        have hco := (additiveSchwarz_quadForm_sandwich S hS hE (S.sqrtEquiv.symm x)).1
        rwa [S.energyNorm_sqrtEquiv_symm, S.energyInner_eq_inner_sqrtEquiv,
          S.sqrtEquiv.apply_symm_apply] at hco)
  have hT_hi : Ttilde ≤ L • (1 : V →L[ℝ] V) :=
    (ContinuousLinearMap.le_smul_one_iff_upperFormBoundOn hT_sa).2
      ((ContinuousLinearMap.upperFormBoundOn_iff _ _ _).2 fun x _ ↦ by
        have hco := (additiveSchwarz_quadForm_sandwich S hS hE (S.sqrtEquiv.symm x)).2
        rwa [S.energyNorm_sqrtEquiv_symm, S.energyInner_eq_inner_sqrtEquiv,
          S.sqrtEquiv.apply_symm_apply] at hco)
  have hspec : spectrum ℝ Ttilde ⊆ Set.Icc μ L :=
    (ContinuousLinearMap.smul_one_le_and_le_smul_one_iff_spectrum_subset_Icc hT_sa μ L).mp ⟨hT_lo,
      hT_hi⟩
  have hconj_pow (m : ℕ) : ∀ v : V,
      S.sqrtEquiv ((S.additiveSchwarzOp ^ m) v) = (Ttilde ^ m) (S.sqrtEquiv v) := by
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro v; rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ← ih v]
      exact congrArg (fun x ↦ S.sqrtEquiv (S.additiveSchwarzOp x))
        (S.sqrtEquiv.symm_apply_apply _).symm
  have hconj_aeval (p : Polynomial ℝ) (v : V) : S.sqrtEquiv ((Polynomial.aeval
      S.additiveSchwarzOp p) v) = (Polynomial.aeval Ttilde p) (S.sqrtEquiv v) :=
    Polynomial.induction_on' p (fun p q hp hq ↦ by simp [hp, hq]) fun n a ↦ by
      simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C,
        Algebra.algebraMap_eq_smul_one, map_pow, Polynomial.aeval_X, smul_mul_assoc, one_mul,
        smul_apply, map_smul, hconj_pow n v]
  obtain ⟨p, hp_deg, hp0, hp_bd⟩ := exists_chebyshev_residualPoly hμ_pos hL_ge k
  have hκ : L / μ = C₀ * symmMatrixRayleighBound E := by simp only [L, μ, div_inv_eq_mul, mul_comm]
  rw [hκ] at hp_bd; refine ⟨fun j ↦ p.coeff (j.1 + 1), ?_⟩
  have hp_sum : e₀ + ∑ j : Fin k, p.coeff (j.1 + 1) • ((S.additiveSchwarzOp ^ (j.1 + 1)) e₀) =
      (Polynomial.aeval S.additiveSchwarzOp p) e₀ := by
    have hsum := Polynomial.as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le hp_deg)
    rw [Finset.sum_range_succ', ← Fin.sum_univ_eq_sum_range fun m ↦
      Polynomial.C (p.coeff (m + 1)) * Polynomial.X ^ (m + 1)] at hsum
    simp only [show p.coeff 0 = 1 by simpa [Polynomial.coeff_zero_eq_eval_zero] using hp0,
      map_one, pow_zero, mul_one, add_comm] at hsum; conv_rhs => rw [hsum]
    simp only [map_add, map_one, add_apply, one_apply_eq_self, map_sum, sum_apply, map_mul,
      Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, map_pow, Polynomial.aeval_X,
      smul_mul_assoc, one_mul, smul_apply]
  rw [hp_sum, S.energyNorm_eq_norm_sqrtEquiv, hconj_aeval p e₀, ← cfc_polynomial p Ttilde hT_sa]
  have h1κ : 1 ≤ C₀ * symmMatrixRayleighBound E := by rw [← hκ, one_le_div hμ_pos]; exact hL_ge
  exact ((cfc p.eval Ttilde).le_opNorm _).trans ((mul_le_mul_of_nonneg_right (norm_cfc_le
    (mul_nonneg zero_le_two (pow_nonneg (pcgContractionFactor_nonneg h1κ) k))
    fun t ht ↦ by simpa [Real.norm_eq_abs] using hp_bd t (hspec ht))
    (norm_nonneg _)).trans_eq (by rw [← S.energyNorm_eq_norm_sqrtEquiv]))
end PCGContraction

/-! ### 7. Concrete Positive and Negative Non-Vacuity Witnesses -/

section Witnesses
private noncomputable def wE0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1

private noncomputable def wE1 : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1

private lemma wE0_apply (i : Fin 2) : wE0 i = if i = 0 then 1 else 0 := by
  simp [wE0, EuclideanSpace.single, PiLp.single_apply]

private lemma wE1_apply (i : Fin 2) : wE1 i = 1 := by
  fin_cases i <;> simp [wE1, EuclideanSpace.single]

private lemma decomp_finTwo_axis_diag (u : EuclideanSpace ℝ (Fin 2)) :
    u = (u 0 - u 1) • wE0 + u 1 • wE1 := by ext i; fin_cases i <;> simp [wE0_apply, wE1_apply]

private noncomputable def witnessSPD : SubspaceSplittingSPD (Fin 2) (EuclideanSpace ℝ (Fin 2)) where
  op := ContinuousLinearMap.diagFinTwo 2 5
  isSelfAdjoint := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ by
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.diagFinTwo_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  coercivity := 2; coercivity_pos := by norm_num
  coercivity_le u := by
    simp only [ContinuousLinearMap.diagFinTwo_apply, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (u 1)]
  subspace i := if i = 0 then Submodule.span ℝ {wE0} else Submodule.span ℝ {wE1}
  isClosed _ := Submodule.isClosed_of_finiteDimensional _
  iSup_eq_top := eq_top_iff.mpr fun u _ ↦ by
    rw [decomp_finTwo_axis_diag u]; exact Submodule.add_mem _
      (Submodule.mem_iSup_of_mem 0 (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
      (Submodule.mem_iSup_of_mem 1 (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))

private lemma witness_energyInner_eq (u v : EuclideanSpace ℝ (Fin 2)) :
    witnessSPD.energyInner u v = 2 * u 0 * v 0 + 5 * u 1 * v 1 := by
  rw [SubspaceSplittingSPD.energyInner_def]; simp only [witnessSPD,
    ContinuousLinearMap.diagFinTwo_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

private lemma witness_energyNorm_sq_eq (u : EuclideanSpace ℝ (Fin 2)) :
    witnessSPD.energyNorm u ^ 2 = 2 * u 0 ^ 2 + 5 * u 1 ^ 2 := by
  rw [SubspaceSplittingSPD.energyNorm_sq, witness_energyInner_eq]; ring

private lemma witness_axis_diag_scs_pair (a b : ℝ) :
    |witnessSPD.energyInner (a • wE0) (b • wE1)| ≤
      Real.sqrt (2 / 7) * witnessSPD.energyNorm (a • wE0) * witnessSPD.energyNorm (b • wE1) := by
  refine (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
    (witnessSPD.energyNorm_nonneg _)) (witnessSPD.energyNorm_nonneg _))).1 ?_
  rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), witness_energyInner_eq,
    witness_energyNorm_sq_eq, witness_energyNorm_sq_eq]
  simp only [PiLp.smul_apply, smul_eq_mul, wE0_apply, wE1_apply, ↓reduceIte, Fin.isValue,
    Fin.reduceEq, mul_one, mul_zero]; exact le_of_eq (by ring)

private lemma witness_localProj0 {u p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ witnessSPD.subspace 0)
    (h : witnessSPD.energyInner p wE0 = witnessSPD.energyInner u wE0) :
    witnessSPD.localProj 0 u = p :=
  (witnessSPD.eq_localProj_of_mem_energyOrthogonal hp fun v hv ↦ by
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hv
    simp only [SubspaceSplittingSPD.energyInner_smul_right, h]).symm

/-- Concrete non-orthogonal SPD witness on `EuclideanSpace ℝ (Fin 2)` with `A = diag(2, 5)`. -/
private theorem exists_subspaceSplittingSPD_sandwich_contraction_witness :
    ∃ (S : SubspaceSplittingSPD (Fin 2) (EuclideanSpace ℝ (Fin 2)))
      (E : Matrix (Fin 2) (Fin 2) ℝ),
      S.coercivity = 2 ∧ S.op ≠ 1 ∧ S.HasEnergyStableSplitting 3 ∧ S.HasEnergySCS E ∧
      symmMatrixRayleighBound E = 1 + Real.sqrt (2 / 7) ∧
      S.HasUpperInteractionBound (Real.sqrt (2 / 7) + 2 / 7) ∧
      (3 : ℝ)⁻¹ ≤ S.minEnergyRayleigh S.additiveSchwarzOp ∧
      S.maxEnergyRayleigh S.additiveSchwarzOp ≤ 1 + Real.sqrt (2 / 7) ∧
      S.energyCondNumber S.additiveSchwarzOp ≤ 3 * (1 + Real.sqrt (2 / 7)) ∧
      (∀ u : EuclideanSpace ℝ (Fin 2), S.energyNorm (S.multiplicativeSchwarzOp u) ^ 2 ≤
        (1 - (3 * (1 + (Real.sqrt (2 / 7) + 2 / 7)))⁻¹) * S.energyNorm u ^ 2) ∧
      1 - (3 * (1 + (Real.sqrt (2 / 7) + 2 / 7)))⁻¹ < 1 ∧
      pcgContractionFactor (S.energyCondNumber S.additiveSchwarzOp) ≤
        pcgContractionFactor (3 * (1 + Real.sqrt (2 / 7))) ∧
      pcgContractionFactor (3 * (1 + Real.sqrt (2 / 7))) < 1 := by
  let γ : ℝ := Real.sqrt (2 / 7); let E : Matrix (Fin 2) (Fin 2) ℝ := !![1, γ; γ, 1]
  have hγ_nn : 0 ≤ γ := Real.sqrt_nonneg _
  have hop_ne : witnessSPD.op ≠ 1 := fun h1 ↦ by
    simpa [witnessSPD, wE0_apply] using congrArg (· 0) (DFunLike.congr_fun h1 wE0)
  have hsplit : witnessSPD.HasEnergyStableSplitting 3 := ⟨by norm_num, fun u ↦ by
    refine ⟨fun i ↦ if i = 0 then (u 0 - u 1) • wE0 else u 1 • wE1, fun i ↦ by
      fin_cases i <;> exact Submodule.smul_mem _ _ (Submodule.subset_span rfl),
      by rw [Fin.sum_univ_two]; exact decomp_finTwo_axis_diag u, ?_⟩
    simp_rw [Fin.sum_univ_two, witness_energyNorm_sq_eq]; simp [wE0_apply, wE1_apply]
    nlinarith [sq_nonneg (2 * u 0 + u 1), sq_nonneg (u 1)]⟩
  have hE_symm (i j : Fin 2) : E i j = E j i := by fin_cases i <;> fin_cases j <;> simp [E]
  have hE_nn (i j : Fin 2) : 0 ≤ E i j := by fin_cases i <;> fin_cases j <;> simp [E, hγ_nn]
  have hE_scs : witnessSPD.HasEnergySCS E := ⟨hE_symm, hE_nn, fun i j u hu v hv ↦ by
    fin_cases i <;> fin_cases j <;> dsimp
    · simpa [E] using witnessSPD.abs_energyInner_le_energyNorm u v
    · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hv
      simpa [E, γ] using witness_axis_diag_scs_pair a b
    · obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hu
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv
      have h01 := witness_axis_diag_scs_pair a b
      rw [witnessSPD.energyInner_symm, mul_assoc, mul_comm (witnessSPD.energyNorm _),
        ← mul_assoc] at h01; simpa [E, γ] using h01
    · simpa [E] using witnessSPD.abs_energyInner_le_energyNorm u v⟩
  have hE_spec : symmMatrixRayleighBound E = 1 + γ := by
    refine le_antisymm (symmMatrixRayleighBound_le_of_rowSum_le hE_symm hE_nn (by positivity)
      fun i ↦ by fin_cases i <;> simp [E, Fin.sum_univ_two]; linarith) ?_
    let x : Fin 2 → ℝ := fun _ ↦ (Real.sqrt 2)⁻¹
    have hinv : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    have hq := quadForm_le_symmMatrixRayleighBound E x
    have hx_sq : ∑ i : Fin 2, x i ^ 2 = 1 := by simp [x, inv_pow]
    have hval : ∑ i : Fin 2, ∑ j : Fin 2, E i j * x i * x j = 1 + γ := by
      simp [Fin.sum_univ_two, E, x]; linear_combination (2 + 2 * γ) * hinv
    rw [hx_sq, mul_one, hval] at hq; exact hq
  have hU : witnessSPD.HasUpperInteractionBound (γ + 2 / 7) :=
    (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 7)) ▸
      hasUpperInteractionBound_of_offDiagRowSum_le hE_scs hγ_nn fun i ↦ by
        fin_cases i <;> simp [E]
  obtain ⟨hmin, hmax, hcond⟩ := additiveSchwarz_eigenvalue_sandwich witnessSPD hsplit hE_scs
  obtain ⟨hpcg_le, hpcg_lt⟩ := additiveSchwarz_pcgContractionFactor_le witnessSPD hsplit hE_scs
  rw [hE_spec] at hmax hcond hpcg_le hpcg_lt
  exact ⟨witnessSPD, E, rfl, hop_ne, hsplit, hE_scs, hE_spec, hU, hmin, hmax, hcond,
    fun u ↦ (xuZikatanov_multiplicativeSchwarz_contraction witnessSPD hsplit hU u).1,
    (xuZikatanov_multiplicativeSchwarz_contraction witnessSPD hsplit hU 0).2, hpcg_le, hpcg_lt⟩

/-- Concrete negative sharpness witness on `EuclideanSpace ℝ (Fin 2)` with `A = diag(2, 5)`. -/
private theorem exists_subspaceSplittingSPD_negative_sharpness_witness :
    ∃ S : SubspaceSplittingSPD (Fin 2) (EuclideanSpace ℝ (Fin 2)),
      ¬ S.HasEnergyStableSplitting 1 ∧ ¬ S.HasEnergySCS (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      ¬ S.HasUpperInteractionBound 0 := by
  let u₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![5, -2]
  have hnot_split : ¬ witnessSPD.HasEnergyStableSplitting 1 := fun hS ↦ by
    have hlow := coercive_energy_of_hasEnergyStableSplitting witnessSPD hS u₀
    have hp0 : witnessSPD.localProj 0 u₀ = (5 : ℝ) • wE0 := witness_localProj0
      (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
      (by simp [witness_energyInner_eq, wE0_apply, u₀])
    have hp1 : witnessSPD.localProj 1 u₀ = 0 := (witnessSPD.eq_localProj_of_mem_energyOrthogonal
      (Submodule.zero_mem _) fun v hv ↦ by
        obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hv
        simp [witness_energyInner_eq, wE1_apply, u₀]; ring).symm
    rw [inv_one, one_mul, witnessSPD.energyInner_additiveSchwarzOp_self, Fin.sum_univ_two, hp0,
      hp1, witness_energyNorm_sq_eq, witness_energyNorm_sq_eq, witness_energyNorm_sq_eq] at hlow
    simp [u₀, wE0_apply] at hlow; norm_num at hlow
  have hnot_scs : ¬ witnessSPD.HasEnergySCS (1 : Matrix (Fin 2) (Fin 2) ℝ) := fun hE ↦ by
    have hbd := hE.2.2 0 1 wE0 (Submodule.subset_span rfl) wE1 (Submodule.subset_span rfl)
    simp [witness_energyInner_eq, wE0_apply, wE1_apply] at hbd; norm_num at hbd
  have hnot_upper : ¬ witnessSPD.HasUpperInteractionBound 0 := fun hU ↦ by
    let v : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ if i = 0 then wE0 else wE1
    have hv : ∀ i, v i ∈ witnessSPD.subspace i :=
      fun i ↦ by fin_cases i <;> exact Submodule.subset_span rfl
    have hbd := hU.2 v hv
    have hp01 : witnessSPD.localProj 0 (v 1) = v 0 := witness_localProj0 (hv 0) (by
      simp [witness_energyInner_eq, v, wE0_apply, wE1_apply])
    have hsum : (∑ i with (0 : Fin 2) < i, v i) = v 1 ∧
        (∑ i with (1 : Fin 2) < i, v i) = 0 := by simp [Finset.sum_filter, Fin.sum_univ_two]
    rw [Fin.sum_univ_two, Fin.sum_univ_two, hsum.1, hsum.2, hp01, map_zero, zero_add, add_zero,
      one_mul] at hbd
    simp_rw [witness_energyNorm_sq_eq] at hbd; simp [v, wE0_apply, wE1_apply] at hbd
    norm_num at hbd
  exact ⟨witnessSPD, hnot_split, hnot_scs, hnot_upper⟩
end Witnesses

end PaperLib.NumericalAnalysis.DomainDecomposition
