module

public import PaperLib.Analysis.Fourier.AlgebraicDualRigidity.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import TauCeti.Analysis.Fourier.Pontryagin.Uniqueness
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Representation.OfRepresentation
public import TauCeti.RepresentationTheory.Continuous.Unitary.Basic

import TauCeti.Analysis.Fourier.Pontryagin.StronglyContinuous

/-!
# Continuous Factor and Spectral Projection of Algebraic Plane Actions

Given a measure-preserving action `τ : AlgebraicPlane → Ω → Ω` of `AlgebraicPlane` on a
finite-measure (in particular, probability) space `(Ω, μ)`, this module develops the continuous
factor `contSubspace ≤ Lp ℂ 2 μ` of vectors `v` with `koopman z v → v` in `L²(μ)` as `z → 0`
in `ℂ`:

1. **Koopman operators and `contSubspace`**: `koopman`, `koopmanCLM`, `koopmanEquiv`,
   `isClosed_contSubspace`, and `contProj := contSubspace.starProjection`.
2. **Conditional expectation characterization (i)**: `contMeasurableSpace ≤ ‹MeasurableSpace Ω›`,
   `contSubspace_eq_lpMeas`, `starProjection_ae_eq_condExp`, real/`[0, 1]`-preservation, and
   integral preservation.
3. **Strongly continuous extension to `ℂ` (iii)**: invariance of `contSubspace` and unique
   strongly continuous unitary extension `contKoopmanExt` on `ℂ`, preserving nonnegative real
   functions and fixing `1`.
4. **Spectral PVM characterization (ii)**: `spectralRep : C(AlgPlaneDual, ℂ) →⋆ₐ[ℂ] ...`
   extending `koopmanAlgHom`, `spectralPVM := TauCeti.ProjValMeasure.ofRepresentation spectralRep`,
   and `contSubspace = (spectralPVM.proj contCharSubgroup _).range`.
5. **Unitary equivariance (iv)**: invariance of `contSubspace` and commutation of
   `contSubspace.starProjection` with unitaries intertwining `koopman z` and `koopman (u * z)`.

## Main declarations

* `AlgebraicPlane.koopman`, `AlgebraicPlane.koopmanCLM`, `AlgebraicPlane.koopmanEquiv`,
  `AlgebraicPlane.contSubspace`, `AlgebraicPlane.isClosed_contSubspace`,
  `AlgebraicPlane.contProj`
* `AlgebraicPlane.contMeasurableSpace`, `AlgebraicPlane.contMeasurableSpace_le`,
  `AlgebraicPlane.contSubspace_eq_lpMeas`, `AlgebraicPlane.starProjection_ae_eq_condExp`,
  `AlgebraicPlane.ae_im_eq_zero_starProjection`, `AlgebraicPlane.ae_nonneg_re_starProjection`,
  `AlgebraicPlane.ae_re_le_one_starProjection`, `AlgebraicPlane.integral_starProjection`
* `AlgebraicPlane.contKoopman`, `AlgebraicPlane.contKoopmanExt`,
  `AlgebraicPlane.contKoopmanExtEquiv`, `AlgebraicPlane.contKoopmanExtRep`,
  `AlgebraicPlane.eq_contKoopmanExt_of_continuous`,
  `AlgebraicPlane.continuous_contKoopmanExt_apply`,
  `AlgebraicPlane.contKoopmanExt_mem_nonnegRealCone`, `AlgebraicPlane.contKoopmanExt_const_one`
* `AlgebraicPlane.koopmanRep`, `AlgebraicPlane.koopmanAlgHom`, `AlgebraicPlane.spectralRep`,
  `AlgebraicPlane.spectralPVM`, `AlgebraicPlane.inner_koopman_eq_integral_spectralPVM`,
  `AlgebraicPlane.contSubspace_eq_range_spectralPVM`,
  `AlgebraicPlane.spectralPVM_proj_contCharSubgroup`,
  `AlgebraicPlane.diag_contCharSubgroup_eq_zero_of_mem_orthogonal`
* `AlgebraicPlane.image_contSubspace_eq`, `AlgebraicPlane.starProjection_comp_equiv`,
  `AlgebraicPlane.commute_starProjection`
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped InnerProductSpace symmDiff

namespace AlgebraicPlane

/-! ### 1. Koopman Unitary Operators and the Continuous Subspace -/

section Koopman
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (τ : AlgebraicPlane → Ω → Ω) (hτ_mp : ∀ z, MeasurePreserving (τ z) μ μ)
include τ hτ_mp
/-- The Koopman linear isometry on `Lp ℂ 2 μ` associated with `z : AlgebraicPlane`. -/
def koopman (z : AlgebraicPlane) : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ :=
  Lp.compMeasurePreservingₗᵢ ℂ (τ z) (hτ_mp z)
theorem koopman_def (z : AlgebraicPlane) :
    koopman τ hτ_mp z = Lp.compMeasurePreservingₗᵢ ℂ (τ z) (hτ_mp z) := rfl
@[grind =] theorem koopman_apply (z : AlgebraicPlane) (v : Lp ℂ 2 μ) :
    koopman τ hτ_mp z v = Lp.compMeasurePreserving (τ z) (hτ_mp z) v := rfl
/-- Almost-everywhere evaluation of `koopman τ hτ_mp z v` as `ω ↦ v (τ z ω)`. -/
theorem koopman_ae_eq (z : AlgebraicPlane) (v : Lp ℂ 2 μ) :
    (koopman τ hτ_mp z v : Ω → ℂ) =ᵐ[μ] fun ω ↦ v (τ z ω) :=
  Lp.coeFn_compMeasurePreserving v (hτ_mp z)
/-- Koopman operators preserve the `L²(μ)` inner product. -/
@[grind =] theorem inner_koopman (z : AlgebraicPlane) (u v : Lp ℂ 2 μ) :
    ⟪koopman τ hτ_mp z u, koopman τ hτ_mp z v⟫_ℂ = ⟪u, v⟫_ℂ := (koopman τ hτ_mp z).inner_map_map u v
/-- Koopman operators preserve the `L²(μ)` norm. -/
@[grind =] theorem norm_koopman (z : AlgebraicPlane) (v : Lp ℂ 2 μ) :
    ‖koopman τ hτ_mp z v‖ = ‖v‖ := (koopman τ hτ_mp z).norm_map v
@[simp, grind =] theorem koopman_const [IsFiniteMeasure μ] (z : AlgebraicPlane) (c : ℂ) :
    koopman τ hτ_mp z (Lp.const 2 μ c) = Lp.const 2 μ c := by
  rw [koopman_apply, ← indicatorConstLp_univ, Lp.indicatorConstLp_compMeasurePreserving]; rfl

/-- The Koopman operator as a bounded linear operator `Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ`. -/
def koopmanCLM (z : AlgebraicPlane) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (koopman τ hτ_mp z).toContinuousLinearMap
theorem koopmanCLM_def (z : AlgebraicPlane) :
    koopmanCLM τ hτ_mp z = (koopman τ hτ_mp z).toContinuousLinearMap := rfl
@[simp, grind =] theorem koopmanCLM_apply (z : AlgebraicPlane) (v : Lp ℂ 2 μ) :
    koopmanCLM τ hτ_mp z v = koopman τ hτ_mp z v := rfl

section ActionZero
variable (hτ0 : ∀ ω, τ 0 ω = ω)
include hτ0
@[simp, grind =] theorem koopman_zero (v : Lp ℂ 2 μ) : koopman τ hτ_mp 0 v = v := by
  ext1; filter_upwards [koopman_ae_eq τ hτ_mp 0 v] with ω hω; rw [hω, hτ0 ω]
/-- `koopmanCLM 0` is the identity operator `1`. -/
@[grind =] theorem koopmanCLM_zero : koopmanCLM τ hτ_mp 0 = 1 :=
  ContinuousLinearMap.ext fun v ↦ koopman_zero τ hτ_mp hτ0 v
end ActionZero

section ActionAdd
variable (hτ_add : ∀ z w ω, τ w (τ z ω) = τ (z + w) ω)
include hτ_add
/-- Additive composition law for Koopman operators. -/
theorem koopman_add (z w : AlgebraicPlane) (v : Lp ℂ 2 μ) :
    koopman τ hτ_mp (z + w) v = koopman τ hτ_mp z (koopman τ hτ_mp w v) := by
  have hmp : MeasurePreserving (τ w ∘ τ z) μ μ := (hτ_mp w).comp (hτ_mp z)
  have heq : Lp.compMeasurePreserving (τ (z + w)) (hτ_mp (z + w)) v =
      Lp.compMeasurePreserving (τ w ∘ τ z) hmp v := by
    ext1; filter_upwards [Lp.coeFn_compMeasurePreserving v (hτ_mp (z + w)),
      Lp.coeFn_compMeasurePreserving v hmp] with ω h1 h2
    dsimp only [Function.comp_apply] at h1 h2; rw [h1, h2, hτ_add z w ω]
  rw [koopman_apply, heq, Lp.compMeasurePreserving_comp_apply]; rfl
/-- Multiplicative composition law `koopmanCLM (z + w) = koopmanCLM z * koopmanCLM w`. -/
theorem koopmanCLM_add (z w : AlgebraicPlane) :
    koopmanCLM τ hτ_mp (z + w) = koopmanCLM τ hτ_mp z * koopmanCLM τ hτ_mp w :=
  ContinuousLinearMap.ext fun v ↦ koopman_add τ hτ_mp hτ_add z w v

variable (hτ0 : ∀ ω, τ 0 ω = ω)
include hτ0
@[simp, grind =] theorem koopman_neg_koopman (z : AlgebraicPlane) (v : Lp ℂ 2 μ) :
    koopman τ hτ_mp (-z) (koopman τ hτ_mp z v) = v := by
  rw [← koopman_add τ hτ_mp hτ_add (-z) z v, neg_add_cancel, koopman_zero τ hτ_mp hτ0]
@[simp, grind =] theorem koopman_koopman_neg (z : AlgebraicPlane) (v : Lp ℂ 2 μ) :
    koopman τ hτ_mp z (koopman τ hτ_mp (-z) v) = v := by
  rw [← koopman_add τ hτ_mp hτ_add z (-z) v, add_neg_cancel, koopman_zero τ hτ_mp hτ0]
@[simp, grind =] theorem adjoint_koopmanCLM (z : AlgebraicPlane) :
    ContinuousLinearMap.adjoint (koopmanCLM τ hτ_mp z) = koopmanCLM τ hτ_mp (-z) := by
  rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]; intro u v
  calc ⟪koopmanCLM τ hτ_mp (-z) u, v⟫_ℂ
      = ⟪koopman τ hτ_mp z (koopman τ hτ_mp (-z) u), koopman τ hτ_mp z v⟫_ℂ :=
          (inner_koopman τ hτ_mp z _ _).symm
    _ = ⟪u, koopmanCLM τ hτ_mp z v⟫_ℂ := by rw [koopman_koopman_neg τ hτ_mp hτ_add hτ0 z u]; rfl
@[simp, grind =] theorem star_koopmanCLM (z : AlgebraicPlane) :
    star (koopmanCLM τ hτ_mp z) = koopmanCLM τ hτ_mp (-z) :=
  adjoint_koopmanCLM τ hτ_mp hτ_add hτ0 z

/-- The Koopman operator at `z : AlgebraicPlane` bundled as `Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ`. -/
def koopmanEquiv (z : AlgebraicPlane) : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ where
  toLinearEquiv :=
    { toFun := koopman τ hτ_mp z, invFun := koopman τ hτ_mp (-z)
      map_add' := map_add (koopman τ hτ_mp z), map_smul' := map_smul (koopman τ hτ_mp z)
      left_inv := koopman_neg_koopman τ hτ_mp hτ_add hτ0 z
      right_inv := koopman_koopman_neg τ hτ_mp hτ_add hτ0 z }
  norm_map' := (koopman τ hτ_mp z).norm_map
theorem koopmanEquiv_def (z : AlgebraicPlane) (v : Lp ℂ 2 μ) :
    koopmanEquiv τ hτ_mp hτ_add hτ0 z v = koopman τ hτ_mp z v := rfl
@[simp, grind =] theorem koopmanEquiv_apply (z : AlgebraicPlane) (v : Lp ℂ 2 μ) :
    koopmanEquiv τ hτ_mp hτ_add hτ0 z v = koopman τ hτ_mp z v := rfl
@[simp, grind =] theorem koopmanEquiv_symm (z : AlgebraicPlane) :
    (koopmanEquiv τ hτ_mp hτ_add hτ0 z).symm = koopmanEquiv τ hτ_mp hτ_add hτ0 (-z) :=
  LinearIsometryEquiv.ext fun _ ↦ rfl
/-- `koopmanEquiv 0` is the identity linear isometry equivalence on `Lp ℂ 2 μ`. -/
@[grind =] theorem koopmanEquiv_zero :
    koopmanEquiv τ hτ_mp hτ_add hτ0 0 = LinearIsometryEquiv.refl ℂ (Lp ℂ 2 μ) :=
  LinearIsometryEquiv.ext fun v ↦ koopman_zero τ hτ_mp hτ0 v
/-- Composition law `(koopmanEquiv w).trans (koopmanEquiv z) = koopmanEquiv (z + w)`. -/
theorem koopmanEquiv_trans (z w : AlgebraicPlane) :
    (koopmanEquiv τ hτ_mp hτ_add hτ0 w).trans (koopmanEquiv τ hτ_mp hτ_add hτ0 z) =
      koopmanEquiv τ hτ_mp hτ_add hτ0 (z + w) :=
  LinearIsometryEquiv.ext fun v ↦ (koopman_add τ hτ_mp hτ_add z w v).symm
end ActionAdd

/-- The continuous subspace of `Lp ℂ 2 μ` consisting of vectors `v` with `koopman z v → v`
in `Lp ℂ 2 μ` as `z → 0` in `ℂ`. -/
def contSubspace : Submodule ℂ (Lp ℂ 2 μ) where
  carrier := {v : Lp ℂ 2 μ | Filter.Tendsto (fun z : AlgebraicPlane ↦ koopman τ hτ_mp z v)
    (Filter.comap AlgebraicPlane.toComplex (𝓝 0)) (𝓝 v)}
  zero_mem' := by
    change Filter.Tendsto (fun z : AlgebraicPlane ↦ koopman τ hτ_mp z 0) _ _
    simp only [map_zero]; exact tendsto_const_nhds
  add_mem' {u v} hu hv := by
    change Filter.Tendsto (fun z : AlgebraicPlane ↦ koopman τ hτ_mp z (u + v)) _ _
    simp only [map_add]; exact hu.add hv
  smul_mem' c {v} hv := by
    change Filter.Tendsto (fun z : AlgebraicPlane ↦ koopman τ hτ_mp z (c • v)) _ _
    simp only [map_smul]; exact hv.const_smul c
theorem contSubspace_def (v : Lp ℂ 2 μ) :
    v ∈ contSubspace τ hτ_mp ↔ Filter.Tendsto (fun z : AlgebraicPlane ↦ koopman τ hτ_mp z v)
      (Filter.comap AlgebraicPlane.toComplex (𝓝 0)) (𝓝 v) := Iff.rfl
@[simp, grind =] theorem mem_contSubspace_iff {v : Lp ℂ 2 μ} :
    v ∈ contSubspace τ hτ_mp ↔ Filter.Tendsto (fun z : AlgebraicPlane ↦ koopman τ hτ_mp z v)
      (Filter.comap AlgebraicPlane.toComplex (𝓝 0)) (𝓝 v) := Iff.rfl

/-- `contSubspace` is a closed subspace of `Lp ℂ 2 μ`. -/
theorem isClosed_contSubspace : IsClosed (contSubspace τ hτ_mp : Set (Lp ℂ 2 μ)) := by
  rw [← closure_subset_iff_isClosed]; intro v hv
  rw [SetLike.mem_coe, mem_contSubspace_iff, Metric.tendsto_nhds]; intro ε hε
  obtain ⟨w, hw, hvw⟩ := Metric.mem_closure_iff.mp hv (ε / 3) (by positivity)
  have hw_tend := Metric.tendsto_nhds.mp ((mem_contSubspace_iff τ hτ_mp).mp hw)
    (ε / 3) (by positivity)
  filter_upwards [hw_tend] with z hz
  have hiso := (koopman τ hτ_mp z).isometry.dist_eq v w
  linarith [dist_triangle (koopman τ hτ_mp z v) (koopman τ hτ_mp z w) v,
    dist_triangle (koopman τ hτ_mp z w) w v, dist_comm w v]

/-- Completeness of `contSubspace` as a closed subspace of `Lp ℂ 2 μ`. -/
instance instCompleteSpaceContSubspace : CompleteSpace (contSubspace τ hτ_mp) :=
  (isClosed_contSubspace τ hτ_mp).completeSpace_coe

/-- Orthogonal projection availability on the closed subspace `contSubspace`. -/
instance instHasOrthogonalProjectionContSubspace :
    (contSubspace τ hτ_mp).HasOrthogonalProjection :=
  Submodule.HasOrthogonalProjection.ofCompleteSpace _

/-- The constant function `1` belongs to `contSubspace` when `μ` is finite. -/
theorem const_one_mem_contSubspace [IsFiniteMeasure μ] :
    Lp.const 2 μ (1 : ℂ) ∈ contSubspace τ hτ_mp := by
  rw [mem_contSubspace_iff]; simpa only [koopman_const τ hτ_mp] using tendsto_const_nhds

/-- The orthogonal projection onto `contSubspace`. -/
def contProj : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := (contSubspace τ hτ_mp).starProjection
theorem contProj_def : contProj τ hτ_mp = (contSubspace τ hτ_mp).starProjection := rfl
@[simp, grind =] theorem contProj_apply (v : Lp ℂ 2 μ) :
    contProj τ hτ_mp v = (contSubspace τ hτ_mp).starProjection v := rfl
/-- Every value of `contProj` lies in `contSubspace`. -/
theorem contProj_mem (v : Lp ℂ 2 μ) : contProj τ hτ_mp v ∈ contSubspace τ hτ_mp :=
  (contSubspace τ hτ_mp).starProjection_apply_mem v
/-- `contProj v = v` holds if and only if `v ∈ contSubspace`. -/
theorem contProj_eq_self_iff {v : Lp ℂ 2 μ} :
    contProj τ hτ_mp v = v ↔ v ∈ contSubspace τ hτ_mp :=
  (contSubspace τ hτ_mp).starProjection_eq_self_iff
end Koopman

/-! ### 2. Conditional Expectation Characterization (Part (i)) -/
private def rampFn (n : ℕ) (c t : ℝ) : ℝ := max (min ((n : ℝ) * (t - c)) 1) 0
private lemma rampFn_bounds (n : ℕ) (c t : ℝ) : 0 ≤ rampFn n c t ∧ rampFn n c t ≤ 1 :=
  ⟨le_max_right _ _, max_le (min_le_right _ _) zero_le_one⟩
private lemma abs_max_sub_max_le (x y d : ℝ) : |max x d - max y d| ≤ |x - y| := by
  rcases le_total x d with hx | hx <;> rcases le_total y d with hy | hy <;>
    simp only [max_eq_left, max_eq_right, hx, hy]
  · simp
  · rw [abs_le]; constructor <;> linarith [neg_abs_le (x - y), le_abs_self (x - y)]
  · rw [abs_le]; constructor <;> linarith [neg_abs_le (x - y), le_abs_self (x - y)]
  · rfl
private lemma abs_rampFn_sub_le (n : ℕ) (c a b : ℝ) :
    |rampFn n c a - rampFn n c b| ≤ (n : ℝ) * |a - b| := by
  have hmin (x y d : ℝ) : |min x d - min y d| ≤ |x - y| := by
    rcases le_total x d with hx | hx <;> rcases le_total y d with hy | hy <;>
      simp only [min_eq_left, min_eq_right, hx, hy]
    · rfl
    · rw [abs_le]; constructor <;> linarith [neg_abs_le (x - y), le_abs_self (x - y)]
    · rw [abs_le]; constructor <;> linarith [neg_abs_le (x - y), le_abs_self (x - y)]
    · simp
  refine (abs_max_sub_max_le _ _ 0).trans ((hmin _ _ 1).trans_eq ?_)
  rw [← mul_sub, sub_sub_sub_cancel_right, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
private lemma memLp_rampFn {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (n : ℕ) (c : ℝ) (u : Lp ℝ 2 μ) : MemLp (fun ω ↦ rampFn n c (u ω)) 2 μ := by
  have hm : Measurable (fun ω ↦ rampFn n c (u ω)) :=
    ((measurable_const.mul ((Lp.stronglyMeasurable u).measurable.sub measurable_const)).min
      measurable_const).max measurable_const
  refine MemLp.of_bound hm.aestronglyMeasurable 1 (.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (rampFn_bounds n c (u ω)).1]; exact (rampFn_bounds n c (u ω)).2
private def rampLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (n : ℕ) (c : ℝ) (u : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  (memLp_rampFn n c u).toLp (fun ω ↦ rampFn n c (u ω))
private lemma rampLp_ae_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (n : ℕ) (c : ℝ) (u : Lp ℝ 2 μ) : (rampLp n c u : Ω → ℝ) =ᵐ[μ] fun ω ↦ rampFn n c (u ω) :=
  (memLp_rampFn n c u).coeFn_toLp
private lemma norm_rampLp_sub_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (n : ℕ) (c : ℝ) (u₁ u₂ : Lp ℝ 2 μ) : ‖rampLp n c u₁ - rampLp n c u₂‖ ≤ (n : ℝ) * ‖u₁ - u₂‖ := by
  have hle : ∀ᵐ ω ∂μ, ‖(rampLp n c u₁ - rampLp n c u₂) ω‖ₑ ≤
      ‖((n : ℝ) • (u₁ - u₂ : Ω → ℝ)) ω‖ₑ := by
    filter_upwards [Lp.coeFn_sub (rampLp n c u₁) (rampLp n c u₂), Lp.coeFn_sub u₁ u₂,
      rampLp_ae_eq n c u₁, rampLp_ae_eq n c u₂] with ω hω hωu hω1 hω2
    rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hω, Pi.sub_apply, hω1, hω2, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    exact abs_rampFn_sub_le n c (u₁ ω) (u₂ ω)
  have he := eLpNorm_mono_eNorm_ae (p := 2) (Lp.aestronglyMeasurable _) hle
  have hsmul : eLpNorm ((n : ℝ) • (u₁ - u₂ : Ω → ℝ)) 2 μ =
      ‖(n : ℝ)‖ₑ * eLpNorm (⇑(u₁ - u₂)) 2 μ := by
    rw [eLpNorm_const_smul, eLpNorm_congr_ae (Lp.coeFn_sub u₁ u₂).symm]
  rw [hsmul, ← ENNReal.toReal_le_toReal (Lp.eLpNorm_ne_top _)
    (ENNReal.mul_ne_top eNorm_ne_top (Lp.eLpNorm_ne_top _))] at he
  rw [Lp.norm_def, Lp.norm_def]
  rwa [ENNReal.toReal_mul, toReal_eNorm, Real.norm_of_nonneg (Nat.cast_nonneg n)] at he

section CompLpLHelper
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (τ : AlgebraicPlane → Ω → Ω) (hτ_mp : ∀ z, MeasurePreserving (τ z) μ μ)
include τ hτ_mp
private lemma compMeasurePreserving_compLpL {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedSpace ℝ E] [NormedSpace ℝ F] (T : E →L[ℝ] F)
    (z : AlgebraicPlane) (v : Lp E 2 μ) :
    Lp.compMeasurePreserving (τ z) (hτ_mp z) (T.compLpL 2 μ v) =
      T.compLpL 2 μ (Lp.compMeasurePreserving (τ z) (hτ_mp z) v) := by
  ext1; filter_upwards [Lp.coeFn_compMeasurePreserving (T.compLpL 2 μ v) (hτ_mp z),
    T.coeFn_compLpL (Lp.compMeasurePreserving (τ z) (hτ_mp z) v),
    (hτ_mp z).quasiMeasurePreserving.ae_eq_comp (T.coeFn_compLpL v),
    Lp.coeFn_compMeasurePreserving v (hτ_mp z)] with ω h1 h2 h3 h4
  dsimp only [Function.comp_apply] at h1 h3 h4; rw [h1, h2, h3, h4]
end CompLpLHelper

section CondExpCharacterization
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
variable (τ : AlgebraicPlane → Ω → Ω) (hτ_mp : ∀ z, MeasurePreserving (τ z) μ μ)
include τ hτ_mp
private lemma indicator_mem_contSubspace_iff_tendsto_measure {s : Set Ω} (hs : MeasurableSet s) :
    indicatorConstLp 2 hs (measure_ne_top μ s) (1 : ℂ) ∈ contSubspace τ hτ_mp ↔
      Filter.Tendsto (fun z : AlgebraicPlane ↦ μ ((τ z ⁻¹' s) ∆ s))
        (Filter.comap AlgebraicPlane.toComplex (𝓝 0)) (𝓝 0) := by
  rw [mem_contSubspace_iff, tendsto_iff_dist_tendsto_zero]
  have hdist : ∀ z : AlgebraicPlane,
      dist (koopman τ hτ_mp z (indicatorConstLp 2 hs (measure_ne_top μ s) (1 : ℂ)))
        (indicatorConstLp 2 hs (measure_ne_top μ s) (1 : ℂ)) =
        (μ ((τ z ⁻¹' s) ∆ s)).toReal ^ (1 / 2 : ℝ) := fun z ↦ by
    rw [koopman_apply, Lp.indicatorConstLp_compMeasurePreserving, dist_indicatorConstLp_eq_norm,
      norm_indicatorConstLp (by norm_num) ENNReal.ofNat_ne_top]; simp [measureReal_def]
  simp_rw [hdist]; constructor
  · intro h
    have hsq : Filter.Tendsto (fun z : AlgebraicPlane ↦ (μ ((τ z ⁻¹' s) ∆ s)).toReal)
        (Filter.comap AlgebraicPlane.toComplex (𝓝 0)) (𝓝 0) := by
      have h2 := h.pow 2
      rw [zero_pow two_ne_zero] at h2
      refine h2.congr fun z ↦ ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
      norm_num
    have hof := (ENNReal.tendsto_ofReal hsq).congr fun z ↦
      ENNReal.ofReal_toReal (measure_ne_top μ _)
    rwa [ENNReal.ofReal_zero] at hof
  · intro h
    have htoReal : Filter.Tendsto (fun z : AlgebraicPlane ↦ (μ ((τ z ⁻¹' s) ∆ s)).toReal)
        (Filter.comap AlgebraicPlane.toComplex (𝓝 0)) (𝓝 0) :=
      ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h).congr fun _ ↦ rfl
    simpa using htoReal.rpow_const (Or.inr (by positivity : (0 : ℝ) ≤ 1 / 2))

/-- The sub-$\sigma$-algebra of measurable sets whose indicator functions lie in `contSubspace`. -/
@[instance_reducible]
def contMeasurableSpace : MeasurableSpace Ω where
  MeasurableSet' s :=
    ∃ hs : MeasurableSet s,
      indicatorConstLp 2 hs (measure_ne_top μ s) (1 : ℂ) ∈ contSubspace τ hτ_mp
  measurableSet_empty := ⟨MeasurableSet.empty, by
    rw [indicatorConstLp_empty]; exact (contSubspace τ hτ_mp).zero_mem⟩
  measurableSet_compl s := by
    rintro ⟨hs, hs_mem⟩; refine ⟨hs.compl, ?_⟩
    have hcompl : indicatorConstLp 2 hs.compl (measure_ne_top μ sᶜ) (1 : ℂ) =
        Lp.const 2 μ (1 : ℂ) - indicatorConstLp 2 hs (measure_ne_top μ s) (1 : ℂ) := by
      ext1; refine indicatorConstLp_coeFn.trans ?_
      filter_upwards [Lp.coeFn_sub (Lp.const 2 μ (1 : ℂ))
        (indicatorConstLp 2 hs (measure_ne_top μ s) (1 : ℂ)), Lp.coeFn_const 2 μ (1 : ℂ),
        (indicatorConstLp_coeFn :
          ⇑(indicatorConstLp 2 hs (measure_ne_top μ s) (1 : ℂ)) =ᵐ[μ] _)] with ω hsub h1 hind
      rw [hsub, Pi.sub_apply, h1, hind]; by_cases hω : ω ∈ s <;> simp [hω]
    rw [hcompl]; exact (contSubspace τ hτ_mp).sub_mem (const_one_mem_contSubspace τ hτ_mp) hs_mem
  measurableSet_iUnion f hf := by
    have hfm : ∀ n, MeasurableSet (f n) := fun n ↦ (hf n).1
    refine ⟨MeasurableSet.iUnion hfm, ?_⟩
    let S : ℕ → Set Ω := fun N ↦ ⋃ k ∈ Finset.range N, f k
    have hSm : ∀ N, MeasurableSet (S N) := fun N ↦
      MeasurableSet.biUnion (Finset.countable_toSet (Finset.range N)) fun k _ ↦ hfm k
    have hS_mem : ∀ N,
        indicatorConstLp 2 (hSm N) (measure_ne_top μ (S N)) (1 : ℂ) ∈ contSubspace τ hτ_mp := by
      intro N; induction N with
      | zero =>
        have h0 : indicatorConstLp 2 (hSm 0) (measure_ne_top μ (S 0)) (1 : ℂ) = 0 := by
          ext1; refine indicatorConstLp_coeFn.trans ?_
          filter_upwards [Lp.coeFn_zero ℂ 2 μ] with ω hω; rw [hω]; simp [S]
        rw [h0]; exact (contSubspace τ hτ_mp).zero_mem
      | succ N ih =>
        have hS_eq : S (N + 1) = S N ∪ f N := by
          ext ω; simp only [S, Set.mem_iUnion, Finset.mem_range, exists_prop, Set.mem_union]
          refine ⟨fun ⟨k, hk, h⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.mp hk).imp
            (fun h' ↦ ⟨k, h', h⟩) (fun h' ↦ by subst h'; exact h), ?_⟩
          rintro (⟨k, hk, hk'⟩ | h')
          · exact ⟨k, Nat.lt_succ_of_lt hk, hk'⟩
          · exact ⟨N, Nat.lt_succ_self N, h'⟩
        have hind_eq : indicatorConstLp 2 (hSm (N + 1)) (measure_ne_top μ (S (N + 1))) (1 : ℂ) =
            indicatorConstLp 2 ((hSm N).union (hfm N)) (measure_ne_top μ (S N ∪ f N)) (1 : ℂ) := by
          ext1; refine indicatorConstLp_coeFn.trans ?_
          filter_upwards [(indicatorConstLp_coeFn : ⇑(indicatorConstLp 2 ((hSm N).union (hfm N))
              (measure_ne_top μ (S N ∪ f N)) (1 : ℂ)) =ᵐ[μ] _)] with ω hω; rw [hω, hS_eq]
        rw [hind_eq, indicator_mem_contSubspace_iff_tendsto_measure]
        have h1 := (indicator_mem_contSubspace_iff_tendsto_measure τ hτ_mp (hSm N)).mp ih
        have h2 := (indicator_mem_contSubspace_iff_tendsto_measure τ hτ_mp (hfm N)).mp (hf N).2
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa using h1.add h2) (fun _ ↦ zero_le) fun z ↦ ?_
        have hsymm : (τ z ⁻¹' (S N ∪ f N)) ∆ (S N ∪ f N) ⊆
            ((τ z ⁻¹' S N) ∆ S N) ∪ ((τ z ⁻¹' f N) ∆ f N) := by
          intro ω hω; simp only [Set.mem_symmDiff, Set.mem_preimage, Set.mem_union] at hω ⊢
          rcases hω with ⟨hA | hB, hCD⟩ | ⟨hC | hD, hAB⟩
          · exact Or.inl (Or.inl ⟨hA, fun h ↦ hCD (Or.inl h)⟩)
          · exact Or.inr (Or.inl ⟨hB, fun h ↦ hCD (Or.inr h)⟩)
          · exact Or.inl (Or.inr ⟨hC, fun h ↦ hAB (Or.inl h)⟩)
          · exact Or.inr (Or.inr ⟨hD, fun h ↦ hAB (Or.inr h)⟩)
        exact (measure_mono hsymm).trans (measure_union_le _ _)
    have hS_tendsto : Filter.Tendsto (fun N : ℕ ↦ μ ((S N) ∆ (⋃ n, f n))) Filter.atTop (𝓝 0) := by
      have hsub : ∀ N, S N ⊆ ⋃ n, f n := fun N ↦ Set.iUnion₂_subset fun k _ ↦ Set.subset_iUnion f k
      have hdiff : ∀ N, (S N) ∆ (⋃ n, f n) = (⋃ n, f n) \ S N := fun N ↦ by
        ext ω; simp only [Set.mem_symmDiff, Set.mem_sdiff]
        exact ⟨fun h ↦ h.elim (fun h1 ↦ absurd (hsub N h1.1) h1.2) id, Or.inr⟩
      have hmono : Monotone S := fun m n hmn ω hω ↦ by
        simp only [S, Set.mem_iUnion, Finset.mem_range, exists_prop] at hω ⊢
        rcases hω with ⟨k, hk, hfk⟩; exact ⟨k, lt_of_lt_of_le hk hmn, hfk⟩
      have hU : (⋃ N, S N) = ⋃ n, f n := by
        ext ω; simp only [S, Set.mem_iUnion, Finset.mem_range, exists_prop]
        exact ⟨fun ⟨_, k, _, h⟩ ↦ ⟨k, h⟩, fun ⟨k, h⟩ ↦ ⟨k + 1, k, Nat.lt_succ_self k, h⟩⟩
      have hm_tend : Filter.Tendsto (fun N ↦ μ (S N)) Filter.atTop (𝓝 (μ (⋃ n, f n))) := by
        rw [← hU]; exact tendsto_measure_iUnion_atTop hmono
      simp_rw [hdiff, fun N ↦ measure_sdiff (hsub N) (hSm N).nullMeasurableSet
        (measure_ne_top μ (S N))]
      have hsub_t : Filter.Tendsto (fun N ↦ μ (⋃ n, f n) - μ (S N)) Filter.atTop
          (𝓝 (μ (⋃ n, f n) - μ (⋃ n, f n))) :=
        ENNReal.Tendsto.sub tendsto_const_nhds hm_tend (Or.inr (measure_ne_top μ _))
      rwa [tsub_self] at hsub_t
    exact (isClosed_contSubspace τ hτ_mp).mem_of_tendsto
      (tendsto_indicatorConstLp_set (hs := MeasurableSet.iUnion hfm) (hμs := measure_ne_top μ _)
        (c := (1 : ℂ)) (ht := hSm) (hμt := fun N ↦ measure_ne_top μ _) ENNReal.ofNat_ne_top
        hS_tendsto) (.of_forall hS_mem)

/-- Definitional unfolding of `contMeasurableSpace`. -/
theorem contMeasurableSpace_def (s : Set Ω) :
    MeasurableSet[contMeasurableSpace τ hτ_mp] s =
      (∃ hs : MeasurableSet s,
        indicatorConstLp 2 hs (measure_ne_top μ s) (1 : ℂ) ∈ contSubspace τ hτ_mp) :=
  rfl

/-- `contMeasurableSpace` is a sub-$\sigma$-algebra of the ambient `MeasurableSpace Ω`. -/
theorem contMeasurableSpace_le : contMeasurableSpace τ hτ_mp ≤ ‹MeasurableSpace Ω› :=
  fun _ ⟨hs, _⟩ ↦ hs

theorem measurableSet_contMeasurableSpace_iff {s : Set Ω} :
    MeasurableSet[contMeasurableSpace τ hτ_mp] s ↔
      ∃ hs : MeasurableSet s,
        indicatorConstLp 2 hs (measure_ne_top μ s) (1 : ℂ) ∈ contSubspace τ hτ_mp := Iff.rfl

/-- Characterization of `contMeasurableSpace`-measurability for an ambient-measurable set `s`. -/
theorem measurableSet_contMeasurableSpace_of_measurableSet {s : Set Ω} (hs : MeasurableSet s) :
    MeasurableSet[contMeasurableSpace τ hτ_mp] s ↔
      indicatorConstLp 2 hs (measure_ne_top μ s) (1 : ℂ) ∈ contSubspace τ hτ_mp :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hs, h⟩⟩
private lemma measurableSet_Ioi_contMeasurableSpace {u : Lp ℝ 2 μ}
    (hu : Filter.Tendsto (fun z : AlgebraicPlane ↦ Lp.compMeasurePreserving (τ z) (hτ_mp z) u)
      (Filter.comap AlgebraicPlane.toComplex (𝓝 0)) (𝓝 u)) (c : ℝ) :
    MeasurableSet[contMeasurableSpace τ hτ_mp] {ω : Ω | c < u ω} := by
  have hs : MeasurableSet {ω : Ω | c < u ω} :=
    measurableSet_lt measurable_const (Lp.stronglyMeasurable u).measurable
  refine ⟨hs, ?_⟩
  let ofRealLp := Complex.ofRealCLM.compLpL 2 μ
  have hramp_cmp (n : ℕ) (z : AlgebraicPlane) :
      Lp.compMeasurePreserving (τ z) (hτ_mp z) (rampLp n c u) =
        rampLp n c (Lp.compMeasurePreserving (τ z) (hτ_mp z) u) := by
    ext1; filter_upwards [Lp.coeFn_compMeasurePreserving (rampLp n c u) (hτ_mp z),
      rampLp_ae_eq n c (Lp.compMeasurePreserving (τ z) (hτ_mp z) u),
      (hτ_mp z).quasiMeasurePreserving.ae_eq_comp (rampLp_ae_eq n c u),
      Lp.coeFn_compMeasurePreserving u (hτ_mp z)] with ω h1 h2 h3 h4
    dsimp only [Function.comp_apply] at h1 h3 h4; rw [h1, h2, h3, h4]
  have hramp_mem : ∀ n : ℕ, ofRealLp (rampLp n c u) ∈ contSubspace τ hτ_mp := fun n ↦ by
    rw [mem_contSubspace_iff, tendsto_iff_norm_sub_tendsto_zero]
    have hnorm : ‖ofRealLp‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun g ↦ by
      rw [one_mul, Lp.norm_def, Lp.norm_def]; refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) ?_
      rw [eLpNorm_congr_ae (Complex.ofRealCLM.coeFn_compLpL g)]
      exact eLpNorm_mono_ae (Complex.ofRealCLM.continuous.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable g)) (ae_of_all _ fun ω ↦ by simp)
    have hbound : ∀ z : AlgebraicPlane,
        ‖koopman τ hτ_mp z (ofRealLp (rampLp n c u)) - ofRealLp (rampLp n c u)‖ ≤
          (n : ℝ) * ‖Lp.compMeasurePreserving (τ z) (hτ_mp z) u - u‖ := fun z ↦ by
      rw [koopman_apply, compMeasurePreserving_compLpL, hramp_cmp n z, ← map_sub]
      calc ‖ofRealLp _‖ ≤ ‖ofRealLp‖ * ‖_‖ := ofRealLp.le_opNorm _
        _ ≤ 1 * ((n : ℝ) * ‖Lp.compMeasurePreserving (τ z) (hτ_mp z) u - u‖) :=
              mul_le_mul hnorm (norm_rampLp_sub_le n c _ _) (norm_nonneg _) zero_le_one
        _ = (n : ℝ) * ‖Lp.compMeasurePreserving (τ z) (hτ_mp z) u - u‖ := one_mul _
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound
      (by simpa only [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp hu).const_mul (n : ℝ))
  let s := {ω : Ω | c < u ω}
  have htend_Lp : Filter.Tendsto (fun n : ℕ ↦ ofRealLp (rampLp n c u)) Filter.atTop
      (𝓝 (indicatorConstLp 2 hs (measure_ne_top μ s) (1 : ℂ))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq_tend : Filter.Tendsto (fun n : ℕ ↦
        ∫ ω, ‖((rampFn n c (u ω) : ℝ) : ℂ) - s.indicator (fun _ ↦ (1 : ℂ)) ω‖ ^ 2 ∂μ)
        Filter.atTop (𝓝 0) := by
      rw [← integral_zero Ω ℝ]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (4 : ℝ)) (fun n ↦ ?_)
        (integrable_const _) (fun n ↦ .of_forall fun ω ↦ ?_) (.of_forall fun ω ↦ ?_)
      · exact ((Complex.continuous_ofReal.measurable.comp ((((measurable_const.mul
          ((Lp.stronglyMeasurable u).measurable.sub measurable_const)).min measurable_const).max
            measurable_const))).sub (measurable_const.indicator hs)).norm.pow_const 2
              |>.aestronglyMeasurable
      · rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hb := rampFn_bounds n c (u ω)
        have hind_le : ‖s.indicator (fun _ ↦ (1 : ℂ)) ω‖ ≤ 1 := by
          by_cases hω : ω ∈ s <;> simp [hω]
        have h1 : ‖((rampFn n c (u ω) : ℝ) : ℂ) - s.indicator (fun _ ↦ (1 : ℂ)) ω‖ ≤ 2 :=
          (norm_sub_le _ _).trans
            (by rw [Complex.norm_real, Real.norm_of_nonneg hb.1]; linarith [hb.2])
        nlinarith [norm_nonneg (((rampFn n c (u ω) : ℝ) : ℂ) - s.indicator (fun _ ↦ (1 : ℂ)) ω)]
      · have hp : Filter.Tendsto (fun n : ℕ ↦ rampFn n c (u ω)) Filter.atTop
            (𝓝 (s.indicator (fun _ ↦ (1 : ℝ)) ω)) := by
          by_cases hω : ω ∈ s
          · have hpos : 0 < u ω - c := sub_pos.mpr hω
            obtain ⟨N, hN⟩ := exists_nat_one_div_lt hpos
            have hN1 : 1 < (u ω - c) * ((N : ℝ) + 1) := (div_lt_iff₀ (by positivity)).mp hN
            rw [Set.indicator_of_mem hω]
            refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨N + 1, fun n hn ↦ ?_⟩)
            have hge : 1 ≤ (n : ℝ) * (u ω - c) := by
              rw [mul_comm]
              exact hN1.le.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hn :
                ((N : ℝ) + 1) ≤ (n : ℝ)) hpos.le)
            simp [rampFn, min_eq_right hge]
          · rw [Set.indicator_of_notMem hω]
            refine tendsto_const_nhds.congr fun n ↦ ?_
            have hp0 : (n : ℝ) * (u ω - c) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (sub_nonpos.mpr (not_lt.mp hω))
            simp [rampFn, min_eq_left (hp0.trans zero_le_one), max_eq_right hp0]
        have hpC : Filter.Tendsto (fun n : ℕ ↦ ((rampFn n c (u ω) : ℝ) : ℂ)) Filter.atTop
            (𝓝 (s.indicator (fun _ ↦ (1 : ℂ)) ω)) := by
          have hindC : ((s.indicator (fun _ ↦ (1 : ℝ)) ω : ℝ) : ℂ) =
              s.indicator (fun _ ↦ (1 : ℂ)) ω := by by_cases hω : ω ∈ s <;> simp [hω]
          rw [← hindC]; exact ((Complex.continuous_ofReal.tendsto _).comp hp).congr fun _ ↦ rfl
        have hsub0 : Filter.Tendsto (fun n : ℕ ↦
            ‖((rampFn n c (u ω) : ℝ) : ℂ) - s.indicator (fun _ ↦ (1 : ℂ)) ω‖ ^ 2)
            Filter.atTop (𝓝 (‖s.indicator (fun _ ↦ (1 : ℂ)) ω -
              s.indicator (fun _ ↦ (1 : ℂ)) ω‖ ^ 2)) :=
          (hpC.sub tendsto_const_nhds).norm.pow 2
        simpa only [sub_self, norm_zero, zero_pow two_ne_zero] using hsub0
    have hnorm_eq : ∀ n : ℕ,
        ‖ofRealLp (rampLp n c u) - indicatorConstLp 2 hs (measure_ne_top μ s) (1 : ℂ)‖ ^ 2 =
          ∫ ω, ‖((rampFn n c (u ω) : ℝ) : ℂ) - s.indicator (fun _ ↦ (1 : ℂ)) ω‖ ^ 2 ∂μ := by
      intro n; rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def]
      have hae : (fun ω ↦ inner ℂ ((ofRealLp (rampLp n c u) -
            indicatorConstLp 2 hs (measure_ne_top μ s) (1 : ℂ)) ω)
          ((ofRealLp (rampLp n c u) -
            indicatorConstLp 2 hs (measure_ne_top μ s) (1 : ℂ)) ω)) =ᵐ[μ]
          fun ω ↦ ((‖((rampFn n c (u ω) : ℝ) : ℂ) -
            s.indicator (fun _ ↦ (1 : ℂ)) ω‖ ^ 2 : ℝ) : ℂ) := by
        filter_upwards [Lp.coeFn_sub (ofRealLp (rampLp n c u))
            (indicatorConstLp 2 hs (measure_ne_top μ s) (1 : ℂ)),
          Complex.ofRealCLM.coeFn_compLpL (rampLp n c u), rampLp_ae_eq n c u,
          (indicatorConstLp_coeFn :
            ⇑(indicatorConstLp 2 hs (measure_ne_top μ s) (1 : ℂ)) =ᵐ[μ] _)]
          with ω hω1 hω2 hω3 hω4
        dsimp only [ofRealLp] at hω1 hω2 ⊢
        rw [hω1, Pi.sub_apply, hω2, hω4, Complex.ofRealCLM_apply, hω3, inner_self_eq_norm_sq_to_K]
        norm_cast
      rw [integral_congr_ae hae, integral_complex_ofReal]; simp
    exact ((hsq_tend.congr fun n ↦ (hnorm_eq n).symm).sqrt.congr
      fun n ↦ Real.sqrt_sq (norm_nonneg _)).trans (by rw [Real.sqrt_zero])
  exact (isClosed_contSubspace τ hτ_mp).mem_of_tendsto htend_Lp (.of_forall hramp_mem)

/-- The continuous subspace `contSubspace` coincides with `lpMeas ℂ ℂ contMeasurableSpace 2 μ`. -/
theorem contSubspace_eq_lpMeas :
    contSubspace τ hτ_mp = lpMeas ℂ ℂ (contMeasurableSpace τ hτ_mp) 2 μ := by
  refine le_antisymm ?_ ?_
  · intro v hv; rw [mem_lpMeas_iff_aestronglyMeasurable]
    have hre : Filter.Tendsto (fun z : AlgebraicPlane ↦ Lp.compMeasurePreserving (τ z) (hτ_mp z)
        (Complex.reCLM.compLpL 2 μ v)) (Filter.comap AlgebraicPlane.toComplex (𝓝 0))
        (𝓝 (Complex.reCLM.compLpL 2 μ v)) :=
      (((Complex.reCLM.compLpL 2 μ).continuous.tendsto v).comp
        ((mem_contSubspace_iff τ hτ_mp).mp hv)).congr
        fun z ↦ (compMeasurePreserving_compLpL τ hτ_mp Complex.reCLM z v).symm
    have him : Filter.Tendsto (fun z : AlgebraicPlane ↦ Lp.compMeasurePreserving (τ z) (hτ_mp z)
        (Complex.imCLM.compLpL 2 μ v)) (Filter.comap AlgebraicPlane.toComplex (𝓝 0))
        (𝓝 (Complex.imCLM.compLpL 2 μ v)) :=
      (((Complex.imCLM.compLpL 2 μ).continuous.tendsto v).comp
        ((mem_contSubspace_iff τ hτ_mp).mp hv)).congr
        fun z ↦ (compMeasurePreserving_compLpL τ hτ_mp Complex.imCLM z v).symm
    have hm_re : Measurable[contMeasurableSpace τ hτ_mp] (Complex.reCLM.compLpL 2 μ v : Ω → ℝ) :=
      measurable_of_Ioi (mδ := contMeasurableSpace τ hτ_mp)
        fun c ↦ measurableSet_Ioi_contMeasurableSpace τ hτ_mp hre c
    have hm_im : Measurable[contMeasurableSpace τ hτ_mp] (Complex.imCLM.compLpL 2 μ v : Ω → ℝ) :=
      measurable_of_Ioi (mδ := contMeasurableSpace τ hτ_mp)
        fun c ↦ measurableSet_Ioi_contMeasurableSpace τ hτ_mp him c
    let v' : Ω → ℂ := fun ω ↦ Complex.equivRealProdCLM.symm
      (Complex.reCLM.compLpL 2 μ v ω, Complex.imCLM.compLpL 2 μ v ω)
    refine ⟨v', ((Complex.equivRealProdCLM.symm.continuous.measurable.comp
        (hm_re.prodMk hm_im))).stronglyMeasurable, ?_⟩
    filter_upwards [Complex.reCLM.coeFn_compLpL v, Complex.imCLM.coeFn_compLpL v]
      with ω hωr hωi
    apply Complex.ext <;> [simpa [v'] using hωr.symm; simpa [v'] using hωi.symm]
  · intro v hv; rw [mem_lpMeas_iff_aestronglyMeasurable] at hv
    refine Lp.induction_stronglyMeasurable (contMeasurableSpace_le τ hτ_mp) ENNReal.ofNat_ne_top
      (fun f ↦ f ∈ contSubspace τ hτ_mp) ?_ ?_ ?_ v hv
    · intro c s hs hμs; rw [Lp.simpleFunc.coe_indicatorConst]
      rw [measurableSet_contMeasurableSpace_iff] at hs; rcases hs with ⟨hs₀, hs_mem⟩
      have heq : indicatorConstLp 2 (contMeasurableSpace_le τ hτ_mp s ⟨hs₀, hs_mem⟩) hμs.ne c =
          c • indicatorConstLp 2 hs₀ (measure_ne_top μ s) (1 : ℂ) := by
        ext1
        filter_upwards [(indicatorConstLp_coeFn : ⇑(indicatorConstLp 2
            (contMeasurableSpace_le τ hτ_mp s ⟨hs₀, hs_mem⟩) hμs.ne c) =ᵐ[μ] _),
          Lp.coeFn_smul c (indicatorConstLp 2 hs₀ (measure_ne_top μ s) (1 : ℂ)),
          (indicatorConstLp_coeFn :
            ⇑(indicatorConstLp 2 hs₀ (measure_ne_top μ s) (1 : ℂ)) =ᵐ[μ] _)]
          with ω h1 h2 h3
        rw [h1, h2, Pi.smul_apply, h3]; by_cases hω : ω ∈ s <;> simp [hω]
      rw [heq]; exact (contSubspace τ hτ_mp).smul_mem c hs_mem
    · intro f g hf hg _ _ _ hPf hPg; exact (contSubspace τ hτ_mp).add_mem hPf hPg
    · exact (isClosed_contSubspace τ hτ_mp).preimage continuous_subtype_val

/-- The orthogonal projection onto `contSubspace` equals `condExpL2` for `contMeasurableSpace`. -/
theorem starProjection_eq_condExpL2 (v : Lp ℂ 2 μ) :
    (contSubspace τ hτ_mp).starProjection v =
      (condExpL2 ℂ ℂ (contMeasurableSpace_le τ hτ_mp) v : Lp ℂ 2 μ) := by
  refine (contSubspace τ hτ_mp).eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_
  · rw [contSubspace_eq_lpMeas τ hτ_mp]; exact Submodule.coe_mem _
  · intro w hw; rw [contSubspace_eq_lpMeas τ hτ_mp, mem_lpMeas_iff_aestronglyMeasurable] at hw
    rw [inner_sub_left, inner_condExpL2_eq_inner_fun (contMeasurableSpace_le τ hτ_mp) v w hw,
      sub_self]

/-- **Conditional expectation characterization**: orthogonal projection onto `contSubspace` equals
almost everywhere the conditional expectation with respect to `contMeasurableSpace`. -/
theorem starProjection_ae_eq_condExp (v : Lp ℂ 2 μ) :
    ((contSubspace τ hτ_mp).starProjection v : Ω → ℂ) =ᵐ[μ]
      μ[(v : Ω → ℂ) | contMeasurableSpace τ hτ_mp] := by
  have h1 := starProjection_eq_condExpL2 τ hτ_mp v
  have h2 := (Lp.memLp v).condExpL2_ae_eq_condExp (E := ℂ) (𝕜 := ℂ)
    (contMeasurableSpace_le τ hτ_mp)
  rw [Lp.toLp_coeFn v (Lp.memLp v)] at h2; filter_upwards [h2] with ω hω; rw [h1, hω]
private lemma condExp_comp_starProjection (T : ℂ →L[ℝ] ℝ) (v : Lp ℂ 2 μ) :
    (fun ω ↦ T (((contSubspace τ hτ_mp).starProjection v : Lp ℂ 2 μ) ω)) =ᵐ[μ]
      μ[(T ∘ (v : Ω → ℂ)) | contMeasurableSpace τ hτ_mp] := by
  have hT := T.comp_condExp_comm ((Lp.memLp v).integrable one_le_two)
    (m := contMeasurableSpace τ hτ_mp)
  filter_upwards [starProjection_ae_eq_condExp τ hτ_mp v, hT] with ω h1 h2; rw [h1]; exact h2
/-- Orthogonal projection onto `contSubspace` preserves a.e. zero imaginary part. -/
theorem ae_im_eq_zero_starProjection {v : Lp ℂ 2 μ} (hv : ∀ᵐ ω ∂μ, (v ω).im = 0) :
    ∀ᵐ ω ∂μ, (((contSubspace τ hτ_mp).starProjection v : Lp ℂ 2 μ) ω).im = 0 := by
  have hzero : μ[(Complex.imCLM ∘ (v : Ω → ℂ)) | contMeasurableSpace τ hτ_mp] =ᵐ[μ] 0 :=
    (condExp_congr_ae (hv.mono fun ω hω ↦ by simpa using hω)).trans
      (by change μ[0 | contMeasurableSpace τ hτ_mp] =ᵐ[μ] 0; rw [condExp_zero])
  filter_upwards [condExp_comp_starProjection τ hτ_mp Complex.imCLM v, hzero] with ω h1 h2
  simpa [Complex.imCLM_apply] using h1.trans h2
/-- Orthogonal projection onto `contSubspace` preserves a.e. nonnegative real part. -/
theorem ae_nonneg_re_starProjection {v : Lp ℂ 2 μ} (hv : ∀ᵐ ω ∂μ, 0 ≤ (v ω).re) :
    ∀ᵐ ω ∂μ, 0 ≤ (((contSubspace τ hτ_mp).starProjection v : Lp ℂ 2 μ) ω).re := by
  have hnn : 0 ≤ᵐ[μ] μ[(Complex.reCLM ∘ (v : Ω → ℂ)) | contMeasurableSpace τ hτ_mp] :=
    condExp_nonneg (hv.mono fun ω hω ↦ by simpa using hω)
  filter_upwards [condExp_comp_starProjection τ hτ_mp Complex.reCLM v, hnn] with ω h1 h2
  exact le_trans h2 h1.symm.le
/-- Orthogonal projection onto `contSubspace` preserves a.e. upper bound `1` on the real part. -/
theorem ae_re_le_one_starProjection {v : Lp ℂ 2 μ} (hv : ∀ᵐ ω ∂μ, (v ω).re ≤ 1) :
    ∀ᵐ ω ∂μ, (((contSubspace τ hτ_mp).starProjection v : Lp ℂ 2 μ) ω).re ≤ 1 := by
  have hm := condExp_mono (m := contMeasurableSpace τ hτ_mp)
    (Complex.reCLM.integrable_comp ((Lp.memLp v).integrable one_le_two))
    (integrable_const (1 : ℝ)) (hv.mono fun ω hω ↦ by simpa using hω)
  rw [condExp_const (contMeasurableSpace_le τ hτ_mp) (1 : ℝ)] at hm
  filter_upwards [condExp_comp_starProjection τ hτ_mp Complex.reCLM v, hm] with ω h1 h2
  exact h1.le.trans h2
/-- Orthogonal projection onto `contSubspace` preserves `[0, 1]`-valued real functions a.e. -/
theorem ae_re_mem_Icc_starProjection {v : Lp ℂ 2 μ}
    (him : ∀ᵐ ω ∂μ, (v ω).im = 0) (hre : ∀ᵐ ω ∂μ, 0 ≤ (v ω).re ∧ (v ω).re ≤ 1) :
    (∀ᵐ ω ∂μ, (((contSubspace τ hτ_mp).starProjection v : Lp ℂ 2 μ) ω).im = 0) ∧
      (∀ᵐ ω ∂μ, 0 ≤ (((contSubspace τ hτ_mp).starProjection v : Lp ℂ 2 μ) ω).re ∧
        (((contSubspace τ hτ_mp).starProjection v : Lp ℂ 2 μ) ω).re ≤ 1) :=
  ⟨ae_im_eq_zero_starProjection τ hτ_mp him,
    (ae_nonneg_re_starProjection τ hτ_mp (hre.mono fun _ h ↦ h.1)).and
      (ae_re_le_one_starProjection τ hτ_mp (hre.mono fun _ h ↦ h.2))⟩
/-- Orthogonal projection onto `contSubspace` preserves the `μ`-integral. -/
@[simp, grind =] theorem integral_starProjection (v : Lp ℂ 2 μ) :
    ∫ ω, ((contSubspace τ hτ_mp).starProjection v : Lp ℂ 2 μ) ω ∂μ = ∫ ω, v ω ∂μ := by
  rw [integral_congr_ae (starProjection_ae_eq_condExp τ hτ_mp v)]
  exact integral_condExp (contMeasurableSpace_le τ hτ_mp)
end CondExpCharacterization

/-! ### 3. Strongly Continuous Extension to `ℂ` (Part (iii)) -/
private def clampNonnegReal (z : ℂ) : ℂ := ⟨max z.re 0, 0⟩
private lemma lipschitzWith_clampNonnegReal : LipschitzWith 1 clampNonnegReal := by
  refine LipschitzWith.of_dist_le_mul fun z w ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have hre : clampNonnegReal z - clampNonnegReal w =
      ((max z.re 0 - max w.re 0 : ℝ) : ℂ) := Complex.ext rfl (by simp [clampNonnegReal])
  rw [hre, Complex.norm_real, Real.norm_eq_abs]
  exact (abs_max_sub_max_le z.re w.re 0).trans (by simpa using Complex.abs_re_le_norm (z - w))
private abbrev algPlaneRange : Set ℂ := Set.range (fun z : AlgebraicPlane ↦ (z : ℂ))
private lemma denseRange_algPlaneRange : DenseRange ((↑) : algPlaneRange → ℂ) := by
  rw [denseRange_iff_closure_range, Subtype.range_coe_subtype]
  exact AlgebraicPlane.denseRange_toComplex.closure_range

section NonnegRealCone
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
private def clampNonnegRealLp (μ : Measure Ω) (f : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  (lipschitzWith_clampNonnegReal.comp_memLp (Complex.ext (max_self 0) rfl)
    (Lp.memLp f)).toLp (clampNonnegReal ∘ f)
private lemma clampNonnegRealLp_ae_eq (f : Lp ℂ 2 μ) :
    (clampNonnegRealLp μ f : Ω → ℂ) =ᵐ[μ] clampNonnegReal ∘ f :=
  (lipschitzWith_clampNonnegReal.comp_memLp (Complex.ext (max_self 0) rfl)
    (Lp.memLp f)).coeFn_toLp
private lemma continuous_clampNonnegRealLp : Continuous (clampNonnegRealLp μ) := by
  refine LipschitzWith.continuous (K := 1) fun f g ↦ ?_
  rw [ENNReal.coe_one, one_mul, Lp.edist_def, Lp.edist_def]
  refine eLpNorm_mono_eNorm_ae ((Lp.aestronglyMeasurable (clampNonnegRealLp μ f)).sub
    (Lp.aestronglyMeasurable (clampNonnegRealLp μ g))) ?_
  filter_upwards [clampNonnegRealLp_ae_eq f, clampNonnegRealLp_ae_eq g] with ω hf hg
  rw [Pi.sub_apply, Pi.sub_apply, hf, hg, Function.comp_apply, Function.comp_apply,
    ← eDist_eq_eNorm_sub, ← eDist_eq_eNorm_sub]
  simpa only [ENNReal.coe_one, one_mul] using lipschitzWith_clampNonnegReal.edist_le_mul (f ω) (g ω)
private lemma mem_nonnegRealCone_iff (f : Lp ℂ 2 μ) :
    (∀ᵐ ω ∂μ, 0 ≤ (f ω).re ∧ (f ω).im = 0) ↔ clampNonnegRealLp μ f = f := by
  constructor
  · intro h; ext1; refine (clampNonnegRealLp_ae_eq f).trans ?_
    filter_upwards [h] with ω ⟨hre, him⟩
    exact Complex.ext (max_eq_left hre) (by simpa [clampNonnegReal] using him.symm)
  · intro h; filter_upwards [clampNonnegRealLp_ae_eq f] with ω hω
    have hEq := congrFun (congrArg (fun g : Lp ℂ 2 μ ↦ (g : Ω → ℂ)) h) ω
    rw [← hEq, hω]; exact ⟨le_max_right _ _, rfl⟩
end NonnegRealCone

section ContinuousExtension
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (τ : AlgebraicPlane → Ω → Ω) (hτ_mp : ∀ z, MeasurePreserving (τ z) μ μ)
variable (hτ_add : ∀ z w ω, τ w (τ z ω) = τ (z + w) ω)
include τ hτ_mp hτ_add
/-- `contSubspace` is invariant under every Koopman operator `koopman z`. -/
theorem koopman_mem_contSubspace {z : AlgebraicPlane} {v : Lp ℂ 2 μ}
    (hv : v ∈ contSubspace τ hτ_mp) : koopman τ hτ_mp z v ∈ contSubspace τ hτ_mp := by
  rw [mem_contSubspace_iff] at hv ⊢
  have hcomm : (fun y : AlgebraicPlane ↦ koopman τ hτ_mp y (koopman τ hτ_mp z v)) =
      fun y : AlgebraicPlane ↦ koopman τ hτ_mp z (koopman τ hτ_mp y v) := by
    funext y
    rw [← koopman_add τ hτ_mp hτ_add y z v, add_comm y z, koopman_add τ hτ_mp hτ_add z y v]
  rw [hcomm]; exact ((koopman τ hτ_mp z).continuous.tendsto v).comp hv

/-- Restriction of `koopman z` to the invariant closed subspace `contSubspace`. -/
def contKoopman (z : AlgebraicPlane) : contSubspace τ hτ_mp →ₗᵢ[ℂ] contSubspace τ hτ_mp where
  toFun v := ⟨koopman τ hτ_mp z v, koopman_mem_contSubspace τ hτ_mp hτ_add v.2⟩
  map_add' u v := Subtype.ext (map_add (koopman τ hτ_mp z) u.1 v.1)
  map_smul' c v := Subtype.ext (map_smul (koopman τ hτ_mp z) c v.1)
  norm_map' v := (koopman τ hτ_mp z).norm_map v.1
theorem contKoopman_def (z : AlgebraicPlane) (v : contSubspace τ hτ_mp) :
    (contKoopman τ hτ_mp hτ_add z v : Lp ℂ 2 μ) = koopman τ hτ_mp z v := rfl
@[simp, grind =] theorem coe_contKoopman_apply (z : AlgebraicPlane) (v : contSubspace τ hτ_mp) :
    (contKoopman τ hτ_mp hτ_add z v : Lp ℂ 2 μ) = koopman τ hτ_mp z v := rfl
/-- Additive composition law for the restricted Koopman operators `contKoopman`. -/
theorem contKoopman_add (z w : AlgebraicPlane) (v : contSubspace τ hτ_mp) :
    contKoopman τ hτ_mp hτ_add (z + w) v =
      contKoopman τ hτ_mp hτ_add z (contKoopman τ hτ_mp hτ_add w v) :=
  Subtype.ext (koopman_add τ hτ_mp hτ_add z w v.1)
private lemma uniformContinuous_contKoopmanOn (v : contSubspace τ hτ_mp) :
    UniformContinuous
      (fun x : algPlaneRange ↦ contKoopman τ hτ_mp hτ_add (Classical.choose x.2) v) := by
  rw [Metric.uniformContinuous_iff]; intro ε hε
  have hv := Metric.tendsto_nhds.mp ((mem_contSubspace_iff τ hτ_mp).mp v.2) ε hε
  rw [Filter.Eventually, Filter.mem_comap] at hv; rcases hv with ⟨U, hU, hUsub⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨δ, hδ, fun {a b} hab ↦ ?_⟩
  let z₁ := Classical.choose a.2; let z₂ := Classical.choose b.2
  have ha : (z₁ : ℂ) = a := Classical.choose_spec a.2
  have hb : (z₂ : ℂ) = b := Classical.choose_spec b.2
  have hdiff : ((z₁ - z₂ : AlgebraicPlane) : ℂ) ∈ U := hball <| by
    rw [Metric.mem_ball, dist_zero_right, AlgebraicPlane.coe_sub, ha, hb]
    simpa [Subtype.dist_eq, dist_eq_norm] using hab
  have hdist : dist (contKoopman τ hτ_mp hτ_add z₁ v) (contKoopman τ hτ_mp hτ_add z₂ v) =
      dist (koopman τ hτ_mp (z₁ - z₂) v.1) v.1 := by
    change dist (koopman τ hτ_mp z₁ v.1) (koopman τ hτ_mp z₂ v.1) =
      dist (koopman τ hτ_mp (z₁ - z₂) v.1) v.1
    nth_rw 1 [← add_sub_cancel z₂ z₁]; rw [koopman_add τ hτ_mp hτ_add z₂ (z₁ - z₂) v.1]
    exact (koopman τ hτ_mp z₂).isometry.dist_eq _ _
  exact hdist.symm ▸ hUsub hdiff
private lemma continuous_contKoopmanExt_aux (w : contSubspace τ hτ_mp) :
    Continuous (fun x' : ℂ ↦
      ((isUniformInducing_val algPlaneRange).isDenseInducing denseRange_algPlaneRange).extend
        (fun y : algPlaneRange ↦ contKoopman τ hτ_mp hτ_add (Classical.choose y.2) w) x') :=
  (uniformContinuous_uniformly_extend (isUniformInducing_val _) denseRange_algPlaneRange
    (uniformContinuous_contKoopmanOn τ hτ_mp hτ_add w)).continuous
private lemma contKoopmanExt_aux_toComplex (w : contSubspace τ hτ_mp) (z : AlgebraicPlane) :
    ((isUniformInducing_val algPlaneRange).isDenseInducing denseRange_algPlaneRange).extend
      (fun y : algPlaneRange ↦ contKoopman τ hτ_mp hτ_add (Classical.choose y.2) w) (z : ℂ) =
      contKoopman τ hτ_mp hτ_add z w := by
  have hz := uniformly_extend_of_ind (isUniformInducing_val _) denseRange_algPlaneRange
    (uniformContinuous_contKoopmanOn τ hτ_mp hτ_add w) ⟨(z : ℂ), z, rfl⟩
  have hch : Classical.choose (⟨z, rfl⟩ : (z : ℂ) ∈ algPlaneRange) = z :=
    AlgebraicPlane.coe_injective (Classical.choose_spec (⟨z, rfl⟩ : (z : ℂ) ∈ algPlaneRange))
  simpa only [hch] using hz

/-- The unique strongly continuous linear-isometric extension of `contKoopman` from
`AlgebraicPlane` to `ℂ`. -/
def contKoopmanExt (x : ℂ) : contSubspace τ hτ_mp →ₗᵢ[ℂ] contSubspace τ hτ_mp where
  toFun v := ((isUniformInducing_val _).isDenseInducing (by
    rw [denseRange_iff_closure_range, Subtype.range_coe_subtype]
    exact AlgebraicPlane.denseRange_toComplex.closure_range)).extend
    (fun y : Set.range (fun z : AlgebraicPlane ↦ (z : ℂ)) ↦
      contKoopman τ hτ_mp hτ_add (Classical.choose y.2) v) x
  map_add' u v := by
    refine congrFun (AlgebraicPlane.denseRange_toComplex.equalizer
      (continuous_contKoopmanExt_aux τ hτ_mp hτ_add (u + v))
      ((continuous_contKoopmanExt_aux τ hτ_mp hτ_add u).add
        (continuous_contKoopmanExt_aux τ hτ_mp hτ_add v)) (funext fun z ↦ ?_)) x
    dsimp only [Function.comp_apply, Pi.add_apply]
    rw [contKoopmanExt_aux_toComplex, contKoopmanExt_aux_toComplex,
      contKoopmanExt_aux_toComplex, map_add]
  map_smul' c v := by
    refine congrFun (AlgebraicPlane.denseRange_toComplex.equalizer
      (continuous_contKoopmanExt_aux τ hτ_mp hτ_add (c • v))
      ((continuous_contKoopmanExt_aux τ hτ_mp hτ_add v).const_smul c) (funext fun z ↦ ?_)) x
    dsimp only [Function.comp_apply, Pi.smul_apply, RingHom.id_apply]
    rw [contKoopmanExt_aux_toComplex, contKoopmanExt_aux_toComplex, map_smul]
  norm_map' v := by
    refine congrFun (AlgebraicPlane.denseRange_toComplex.equalizer
      (continuous_contKoopmanExt_aux τ hτ_mp hτ_add v).norm continuous_const
      (funext fun z ↦ ?_)) x
    dsimp only [Function.comp_apply]; rw [contKoopmanExt_aux_toComplex, LinearIsometry.norm_map]
/-- Strong continuity of `contKoopmanExt` in the complex shift parameter. -/
theorem continuous_contKoopmanExt (v : contSubspace τ hτ_mp) :
    Continuous (fun x : ℂ ↦ contKoopmanExt τ hτ_mp hτ_add x v) :=
  continuous_contKoopmanExt_aux τ hτ_mp hτ_add v
/-- Strong continuity of `contKoopmanExt` viewed in the ambient space `Lp ℂ 2 μ`. -/
theorem continuous_contKoopmanExt_apply (v : contSubspace τ hτ_mp) :
    Continuous (fun x : ℂ ↦ (contKoopmanExt τ hτ_mp hτ_add x v : Lp ℂ 2 μ)) :=
  (contSubspace τ hτ_mp).subtypeL.continuous.comp (continuous_contKoopmanExt τ hτ_mp hτ_add v)
@[simp, grind =] theorem contKoopmanExt_toComplex (z : AlgebraicPlane) :
    contKoopmanExt τ hτ_mp hτ_add (z : ℂ) = contKoopman τ hτ_mp hτ_add z :=
  LinearIsometry.ext fun v ↦ contKoopmanExt_aux_toComplex τ hτ_mp hτ_add v z
/-- Group homomorphism property `contKoopmanExt (x + y) = contKoopmanExt x ∘ contKoopmanExt y`. -/
theorem contKoopmanExt_add (x y : ℂ) :
    contKoopmanExt τ hτ_mp hτ_add (x + y) =
      (contKoopmanExt τ hτ_mp hτ_add x).comp (contKoopmanExt τ hτ_mp hτ_add y) := by
  ext1 v
  have h1 : ∀ (x' : ℂ) (w : AlgebraicPlane),
      contKoopmanExt τ hτ_mp hτ_add (x' + (w : ℂ)) v =
        contKoopmanExt τ hτ_mp hτ_add x' (contKoopmanExt τ hτ_mp hτ_add (w : ℂ) v) := fun x' w ↦ by
    refine congrFun (AlgebraicPlane.denseRange_toComplex.equalizer
      ((continuous_contKoopmanExt τ hτ_mp hτ_add v).comp (continuous_id.add continuous_const))
      (continuous_contKoopmanExt τ hτ_mp hτ_add _) (funext fun z ↦ ?_)) x'
    dsimp only [Function.comp_apply, Pi.add_apply, id_eq]
    rw [← AlgebraicPlane.coe_add, contKoopmanExt_toComplex, contKoopmanExt_toComplex,
      contKoopmanExt_toComplex, contKoopman_add]
  refine congrFun (AlgebraicPlane.denseRange_toComplex.equalizer
    ((continuous_contKoopmanExt τ hτ_mp hτ_add v).comp (continuous_const.add continuous_id))
    ((contKoopmanExt τ hτ_mp hτ_add x).continuous.comp
      (continuous_contKoopmanExt τ hτ_mp hτ_add v)) (funext fun w ↦ h1 x w)) y
/-- Uniqueness of the strongly continuous extension `contKoopmanExt`. -/
theorem eq_contKoopmanExt_of_continuous
    (T : ℂ → (contSubspace τ hτ_mp →ₗᵢ[ℂ] contSubspace τ hτ_mp))
    (hT_cont : ∀ v, Continuous fun x ↦ T x v)
    (hT_eq : ∀ z : AlgebraicPlane, T (z : ℂ) = contKoopman τ hτ_mp hτ_add z) :
    T = contKoopmanExt τ hτ_mp hτ_add := by
  funext x; ext1 v
  exact congrFun (AlgebraicPlane.denseRange_toComplex.equalizer (hT_cont v)
    (continuous_contKoopmanExt τ hτ_mp hτ_add v) (funext fun z ↦ by simp [hT_eq z])) x
/-- `contKoopmanExt` preserves the cone of a.e. nonnegative real-valued functions in `Lp ℂ 2 μ`. -/
theorem contKoopmanExt_mem_nonnegRealCone {v : contSubspace τ hτ_mp}
    (hv : ∀ᵐ ω ∂μ, 0 ≤ ((v : Lp ℂ 2 μ) ω).re ∧ ((v : Lp ℂ 2 μ) ω).im = 0) (x : ℂ) :
    ∀ᵐ ω ∂μ, 0 ≤ (((contKoopmanExt τ hτ_mp hτ_add x v : contSubspace τ hτ_mp) : Lp ℂ 2 μ) ω).re ∧
      (((contKoopmanExt τ hτ_mp hτ_add x v : contSubspace τ hτ_mp) : Lp ℂ 2 μ) ω).im = 0 := by
  rw [mem_nonnegRealCone_iff]
  have hcont := continuous_contKoopmanExt_apply τ hτ_mp hτ_add v
  have hclosed : IsClosed {x' : ℂ | clampNonnegRealLp μ
      (contKoopmanExt τ hτ_mp hτ_add x' v : Lp ℂ 2 μ) =
      (contKoopmanExt τ hτ_mp hτ_add x' v : Lp ℂ 2 μ)} :=
    isClosed_eq ((continuous_clampNonnegRealLp (μ := μ)).comp hcont) hcont
  refine AlgebraicPlane.denseRange_toComplex.induction_on x hclosed fun z ↦ ?_
  rw [contKoopmanExt_toComplex, coe_contKoopman_apply, ← mem_nonnegRealCone_iff]
  filter_upwards [koopman_ae_eq τ hτ_mp z (v : Lp ℂ 2 μ),
    (hτ_mp z).quasiMeasurePreserving.ae hv] with ω h1 h2; rwa [h1]
@[simp, grind =] theorem contKoopmanExt_const_one [IsFiniteMeasure μ] (x : ℂ) :
    (contKoopmanExt τ hτ_mp hτ_add x
      ⟨Lp.const 2 μ (1 : ℂ), const_one_mem_contSubspace τ hτ_mp⟩ : Lp ℂ 2 μ) =
      Lp.const 2 μ (1 : ℂ) := by
  refine congrFun (AlgebraicPlane.denseRange_toComplex.equalizer
    (continuous_contKoopmanExt_apply τ hτ_mp hτ_add
      ⟨Lp.const 2 μ (1 : ℂ), const_one_mem_contSubspace τ hτ_mp⟩)
    continuous_const (funext fun z ↦ ?_)) x
  dsimp only [Function.comp_apply]
  rw [contKoopmanExt_toComplex, coe_contKoopman_apply, koopman_const]

section ExtensionWithZero
variable (hτ0 : ∀ ω, τ 0 ω = ω)
include hτ0
@[simp, grind =] theorem contKoopman_zero (v : contSubspace τ hτ_mp) :
    contKoopman τ hτ_mp hτ_add 0 v = v := Subtype.ext (koopman_zero τ hτ_mp hτ0 v.1)
@[simp, grind =] theorem contKoopmanExt_zero :
    contKoopmanExt τ hτ_mp hτ_add 0 = LinearIsometry.id := by
  ext1 v; rw [← AlgebraicPlane.coe_zero, contKoopmanExt_toComplex,
    contKoopman_zero τ hτ_mp hτ_add hτ0 v]; rfl

/-- `contKoopmanExt x` as a unitary isomorphism `contSubspace ≃ₗᵢ[ℂ] contSubspace`. -/
def contKoopmanExtEquiv (x : ℂ) : contSubspace τ hτ_mp ≃ₗᵢ[ℂ] contSubspace τ hτ_mp where
  toLinearEquiv :=
    { toFun := contKoopmanExt τ hτ_mp hτ_add x, invFun := contKoopmanExt τ hτ_mp hτ_add (-x)
      map_add' := map_add (contKoopmanExt τ hτ_mp hτ_add x)
      map_smul' := map_smul (contKoopmanExt τ hτ_mp hτ_add x)
      left_inv v := by
        change (contKoopmanExt τ hτ_mp hτ_add (-x)).comp (contKoopmanExt τ hτ_mp hτ_add x) v = v
        rw [← contKoopmanExt_add, neg_add_cancel, contKoopmanExt_zero τ hτ_mp hτ_add hτ0]; rfl
      right_inv v := by
        change (contKoopmanExt τ hτ_mp hτ_add x).comp (contKoopmanExt τ hτ_mp hτ_add (-x)) v = v
        rw [← contKoopmanExt_add, add_neg_cancel, contKoopmanExt_zero τ hτ_mp hτ_add hτ0]; rfl }
  norm_map' := (contKoopmanExt τ hτ_mp hτ_add x).norm_map
@[simp, grind =] theorem contKoopmanExtEquiv_apply (x : ℂ) (v : contSubspace τ hτ_mp) :
    contKoopmanExtEquiv τ hτ_mp hτ_add hτ0 x v = contKoopmanExt τ hτ_mp hτ_add x v := rfl
@[simp, grind =] theorem contKoopmanExtEquiv_symm (x : ℂ) :
    (contKoopmanExtEquiv τ hτ_mp hτ_add hτ0 x).symm =
      contKoopmanExtEquiv τ hτ_mp hτ_add hτ0 (-x) := LinearIsometryEquiv.ext fun _ ↦ rfl

/-- `contKoopmanExt` bundled as a `ContRepresentation ℂ (Multiplicative ℂ) contSubspace`. -/
def contKoopmanExtRep : ContRepresentation ℂ (Multiplicative ℂ) (contSubspace τ hτ_mp) :=
  ContRepresentation.ofMonoidHom
    { toFun x := (contKoopmanExt τ hτ_mp hτ_add x.toAdd).toContinuousLinearMap
      map_one' := ContinuousLinearMap.ext fun v ↦ by simp [contKoopmanExt_zero τ hτ_mp hτ_add hτ0]
      map_mul' x y := ContinuousLinearMap.ext fun v ↦ by simp [contKoopmanExt_add τ hτ_mp hτ_add] }
@[simp, grind =] theorem contKoopmanExtRep_apply (x : Multiplicative ℂ) (v : contSubspace τ hτ_mp) :
    contKoopmanExtRep τ hτ_mp hτ_add hτ0 x v = contKoopmanExt τ hτ_mp hτ_add x.toAdd v := rfl
/-- `contKoopmanExtRep` is a unitary representation on `contSubspace`. -/
theorem isUnitary_contKoopmanExtRep : (contKoopmanExtRep τ hτ_mp hτ_add hτ0).IsUnitary :=
  (ContRepresentation.isUnitary_iff_norm_map _).mpr fun x v ↦
    (contKoopmanExt τ hτ_mp hτ_add x.toAdd).norm_map v
end ExtensionWithZero
end ContinuousExtension

/-! ### 4. Spectral Projection-Valued Measure Characterization (Part (ii)) -/
private def starAddAlg (a : AddMonoidAlgebra ℂ AlgebraicPlane) :
    AddMonoidAlgebra ℂ AlgebraicPlane :=
  let e : AlgebraicPlane ↪ AlgebraicPlane := ⟨fun g ↦ -g, neg_injective⟩
  AddMonoidAlgebra.ofCoeff ((a.coeff.mapRange (starRingEnd ℂ) (map_zero _)).embDomain e)
private lemma evalAlgHom_starAddAlg (a : AddMonoidAlgebra ℂ AlgebraicPlane) :
    PontryaginDual.evalAlgHom (starAddAlg a) = star (PontryaginDual.evalAlgHom a) := by
  ext χ
  simp only [starAddAlg, PontryaginDual.evalAlgHom_apply, Finsupp.sum_embDomain,
    BoundedContinuousFunction.star_apply, Complex.star_def]
  rw [Finsupp.sum_mapRange_index (fun _ ↦ by simp), map_finsuppSum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  change (starRingEnd ℂ) (a.coeff z) * (χ (Multiplicative.ofAdd (-z)) : ℂ) =
    (starRingEnd ℂ) (a.coeff z * (χ (Multiplicative.ofAdd z) : ℂ))
  rw [map_mul, ofAdd_neg, map_inv, Circle.coe_inv_eq_conj]
private lemma denseRange_evalAlgMap :
    DenseRange (fun a : AddMonoidAlgebra ℂ AlgebraicPlane ↦
      (PontryaginDual.evalAlgHom a).toContinuousMapStarₐ ℂ) := by
  have htop := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
    ((PontryaginDual.evalPoly (G := AlgebraicPlane)).map
      (BoundedContinuousFunction.toContinuousMapStarₐ ℂ))
    PontryaginDual.separatesPoints_evalPoly
  have hrange : Set.range (fun a : AddMonoidAlgebra ℂ AlgebraicPlane ↦
        (PontryaginDual.evalAlgHom a).toContinuousMapStarₐ ℂ) =
      (((PontryaginDual.evalPoly (G := AlgebraicPlane)).map
        (BoundedContinuousFunction.toContinuousMapStarₐ ℂ)) : Set C(AlgPlaneDual, ℂ)) := by
    ext f; simp only [Set.mem_range, SetLike.mem_coe, StarSubalgebra.mem_map]
    constructor
    · rintro ⟨a, rfl⟩; refine ⟨PontryaginDual.evalAlgHom a, ?_, rfl⟩
      rw [← StarSubalgebra.mem_toSubalgebra, PontryaginDual.evalPoly_toSubalgebra]; exact ⟨a, rfl⟩
    · rintro ⟨g, hg, rfl⟩
      rw [← StarSubalgebra.mem_toSubalgebra, PontryaginDual.evalPoly_toSubalgebra] at hg
      rcases hg with ⟨a, rfl⟩; exact ⟨a, rfl⟩
  rw [denseRange_iff_closure_range, hrange]
  exact congrArg (fun S : StarSubalgebra ℂ C(AlgPlaneDual, ℂ) ↦ (S : Set C(AlgPlaneDual, ℂ))) htop

/-- Evaluation character at `z : AlgebraicPlane` as an element of `C(AlgPlaneDual, ℂ)`. -/
def evalCharC (z : AlgebraicPlane) : C(AlgPlaneDual, ℂ) :=
  (PontryaginDual.evalBoundedContinuous z).toContinuousMapStarₐ ℂ

@[simp, grind =] theorem evalCharC_apply (z : AlgebraicPlane) (d : AlgPlaneDual) :
    evalCharC z d = (AlgebraicPlane.evalChar z d : ℂ) := by
  change (PontryaginDual.evalBoundedContinuous z d) = (AlgebraicPlane.evalChar z d : ℂ)
  rw [PontryaginDual.evalBoundedContinuous_apply, AlgebraicPlane.evalChar_apply]
private lemma circleHom_eq_exp_mul {f : ℝ → Circle} (hf_cont : Continuous f)
    (hf_zero : f 0 = 1) (hf_add : ∀ s t, f (s + t) = f s * f t) :
    ∃ a : ℝ, ∀ t : ℝ, f t = Circle.exp (t * a) := by
  have hpi2 : Real.pi / 2 ≤ Real.pi := div_le_self Real.pi_pos.le one_le_two
  have hnhds : Circle.centeredArc (Real.pi / 2) ∈ 𝓝 (1 : Circle) :=
    (Circle.isOpen_centeredArc (Real.pi / 2)).mem_nhds
      ((Circle.mem_centeredArc hpi2).mpr (by simpa using half_pos Real.pi_pos))
  have hev := hf_cont.continuousAt (x := 0).tendsto; rw [hf_zero] at hev
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hev hnhds)
  set δ₀ := δ / 2; have hδ₀_pos : 0 < δ₀ := by positivity
  have hsmall : ∀ s : ℝ, |s| ≤ δ₀ → |Complex.arg (f s)| < Real.pi / 2 := fun s hs ↦
    (Circle.mem_centeredArc hpi2).mp (hball (by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; dsimp only [δ₀] at hs; linarith))
  have hdyad : ∀ k : ℕ, Complex.arg (f (δ₀ / 2 ^ k)) = Complex.arg (f δ₀) / 2 ^ k := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      have hk1 : |δ₀ / 2 ^ k| ≤ δ₀ := by
        rw [abs_of_nonneg (by positivity)]; exact div_le_self hδ₀_pos.le (one_le_pow₀ one_le_two)
      have hk2 : |δ₀ / 2 ^ (k + 1)| ≤ δ₀ := by
        rw [abs_of_nonneg (by positivity)]; exact div_le_self hδ₀_pos.le (one_le_pow₀ one_le_two)
      have hhalf : (δ₀ / 2 ^ k) / 2 = δ₀ / 2 ^ (k + 1) := by ring
      have ht := hsmall _ hk1; have ht2 := hsmall _ hk2; rw [abs_lt] at ht ht2
      have hexp : Circle.exp (2 * Complex.arg (f (δ₀ / 2 ^ (k + 1)))) =
          Circle.exp (Complex.arg (f (δ₀ / 2 ^ k))) := by
        rw [two_mul, Circle.exp_add, Circle.exp_arg, Circle.exp_arg, ← hf_add, ← hhalf, add_halves]
      have harg := congrArg (fun x : Circle ↦ Complex.arg (x : ℂ)) hexp
      rw [Circle.arg_exp (by linarith) (by linarith),
        Circle.arg_exp (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at harg
      have hdiv : Complex.arg (f (δ₀ / 2 ^ (k + 1))) = Complex.arg (f (δ₀ / 2 ^ k)) / 2 := by
        linarith
      rw [hdiv, ih, div_div, ← pow_succ]
  have hf_zsmul : ∀ (n : ℤ) (s : ℝ), f ((n : ℝ) * s) = (f s) ^ n := fun n s ↦ by
    induction n using Int.induction_on with
    | zero => simp [hf_zero]
    | succ k ih =>
      rw [Int.cast_add, Int.cast_one, add_mul, one_mul, hf_add, zpow_add_one]
      rw [Int.cast_natCast] at ih ⊢; rw [ih]
    | pred k ih =>
      have hinv : f (-s) = (f s)⁻¹ :=
        eq_inv_of_mul_eq_one_left (by rw [← hf_add, neg_add_cancel, hf_zero])
      rw [Int.cast_sub, Int.cast_one, sub_mul, one_mul, sub_eq_add_neg, hf_add, zpow_sub_one, hinv]
      rw [Int.cast_neg, Int.cast_natCast] at ih ⊢; rw [ih]
  refine ⟨Complex.arg (f δ₀) / δ₀, fun t ↦ ?_⟩
  let m : ℕ → ℤ := fun k ↦ ⌊t * (2 ^ k : ℝ) / δ₀⌋
  let x : ℕ → ℝ := fun k ↦ (m k : ℝ) * (δ₀ / 2 ^ k)
  have hx_tend : Filter.Tendsto x Filter.atTop (𝓝 t) := by
    have hbound : ∀ k : ℕ, |x k - t| ≤ δ₀ / 2 ^ k := fun k ↦ by
      have h1 : (m k : ℝ) * (δ₀ / 2 ^ k) ≤ (t * (2 ^ k : ℝ) / δ₀) * (δ₀ / 2 ^ k) :=
        mul_le_mul_of_nonneg_right (Int.floor_le _) (by positivity)
      have h2 : (t * (2 ^ k : ℝ) / δ₀) * (δ₀ / 2 ^ k) < ((m k : ℝ) + 1) * (δ₀ / 2 ^ k) :=
        mul_lt_mul_of_pos_right (Int.lt_floor_add_one _) (by positivity)
      have hsimp : (t * (2 ^ k : ℝ) / δ₀) * (δ₀ / 2 ^ k) = t := by field_simp [hδ₀_pos.ne']
      rw [abs_le]; exact ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ by simpa [Real.norm_eq_abs] using hbound k) ?_
    have hpow : Filter.Tendsto (fun k : ℕ ↦ (2 ^ k : ℝ)⁻¹) Filter.atTop (𝓝 0) := by
      simpa only [one_div, inv_pow] using
        tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    simpa only [div_eq_mul_inv, mul_zero] using tendsto_const_nhds.mul hpow
  have hval : ∀ k : ℕ, f (x k) = Circle.exp (x k * (Complex.arg (f δ₀) / δ₀)) := fun k ↦ by
    rw [show x k = (m k : ℝ) * (δ₀ / 2 ^ k) from rfl, hf_zsmul, ← Circle.exp_arg (f (δ₀ / 2 ^ k)),
      hdyad k, ← Circle.exp_zsmul, zsmul_eq_mul]; congr 1; field_simp [hδ₀_pos.ne']
  exact tendsto_nhds_unique ((hf_cont.tendsto t).comp hx_tend)
    (((Circle.exp.continuous.comp (continuous_id.mul continuous_const)).tendsto t).comp
      hx_tend |>.congr fun k ↦ (hval k).symm)
private def dualRestrictHom : PontryaginDual (Multiplicative ℂ) →ₜ* AlgPlaneDual :=
  PontryaginDual.map
    { toFun := fun z : Multiplicative AlgebraicPlane ↦ .ofAdd (z.toAdd : ℂ)
      map_one' := rfl, map_mul' := fun a b ↦ by simp [ofAdd_add]
      continuous_toFun := continuous_of_discreteTopology }
private lemma dualRestrictHom_mem_contCharSubgroup (χ : PontryaginDual (Multiplicative ℂ)) :
    dualRestrictHom χ ∈ AlgebraicPlane.contCharSubgroup := by
  have hf1 : Continuous (fun t : ℝ ↦ χ (.ofAdd (t : ℂ))) :=
    χ.continuous.comp (continuous_ofAdd.comp Complex.continuous_ofReal)
  have hf2 : Continuous (fun t : ℝ ↦ χ (.ofAdd ((t : ℂ) * Complex.I))) :=
    χ.continuous.comp (continuous_ofAdd.comp (Complex.continuous_ofReal.mul continuous_const))
  obtain ⟨ξ₁, hξ₁⟩ := circleHom_eq_exp_mul hf1 (by simp) fun s t ↦ by simp [ofAdd_add, map_mul]
  obtain ⟨ξ₂, hξ₂⟩ := circleHom_eq_exp_mul hf2 (by simp) fun s t ↦ by
    simp [add_mul, ofAdd_add, map_mul]
  rw [AlgebraicPlane.mem_contCharSubgroup_iff]
  refine ⟨⟨ξ₁, ξ₂⟩, PontryaginDual.ext fun z ↦ ?_⟩
  rw [show z = Multiplicative.ofAdd z.toAdd from (ofAdd_toAdd z).symm,
    AlgebraicPlane.contChar_apply]
  change Circle.exp (inner ℝ (⟨ξ₁, ξ₂⟩ : ℂ) (z.toAdd : ℂ)) = χ (.ofAdd (z.toAdd : ℂ))
  conv_rhs => rw [← Complex.re_add_im (z.toAdd : ℂ), ofAdd_add, map_mul]
  rw [hξ₁ (z.toAdd : ℂ).re, hξ₂ (z.toAdd : ℂ).im, ← Circle.exp_add]
  congr 1; simp [Complex.inner, mul_comm]

section SpectralPVM
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (τ : AlgebraicPlane → Ω → Ω) (hτ_mp : ∀ z, MeasurePreserving (τ z) μ μ)
variable (hτ_add : ∀ z w ω, τ w (τ z ω) = τ (z + w) ω) (hτ0 : ∀ ω, τ 0 ω = ω)
include τ hτ_mp hτ_add hτ0
/-- The discrete unitary Koopman representation of `Multiplicative AlgebraicPlane` on `Lp ℂ 2 μ`. -/
def koopmanRep : ContRepresentation ℂ (Multiplicative AlgebraicPlane) (Lp ℂ 2 μ) :=
  ContRepresentation.ofMonoidHom
    { toFun g := koopmanCLM τ hτ_mp g.toAdd
      map_one' := koopmanCLM_zero τ hτ_mp hτ0
      map_mul' g h := koopmanCLM_add τ hτ_mp hτ_add g.toAdd h.toAdd }

@[simp, grind =] theorem koopmanRep_apply (g : Multiplicative AlgebraicPlane) :
    koopmanRep τ hτ_mp hτ_add hτ0 g = koopmanCLM τ hτ_mp g.toAdd := rfl

/-- `koopmanRep` is a unitary representation on `Lp ℂ 2 μ`. -/
theorem isUnitary_koopmanRep : (koopmanRep τ hτ_mp hτ_add hτ0).IsUnitary :=
  (ContRepresentation.isUnitary_iff_norm_map _).mpr fun g v ↦ norm_koopman τ hτ_mp g.toAdd v

/-- The group algebra homomorphism
`AddMonoidAlgebra ℂ AlgebraicPlane →ₐ[ℂ] (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)`. -/
def koopmanAlgHom : AddMonoidAlgebra ℂ AlgebraicPlane →ₐ[ℂ] (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :=
  AddMonoidAlgebra.lift ℂ _ AlgebraicPlane (koopmanRep τ hτ_mp hτ_add hτ0).toMonoidHom

@[simp, grind =] theorem koopmanAlgHom_apply (a : AddMonoidAlgebra ℂ AlgebraicPlane) :
    koopmanAlgHom τ hτ_mp hτ_add hτ0 a = a.coeff.sum fun z c ↦ c • koopmanCLM τ hτ_mp z := by
  rw [koopmanAlgHom, AddMonoidAlgebra.lift_apply]; rfl
private lemma koopmanAlgHom_starAddAlg (a : AddMonoidAlgebra ℂ AlgebraicPlane) :
    koopmanAlgHom τ hτ_mp hτ_add hτ0 (starAddAlg a) =
      star (koopmanAlgHom τ hτ_mp hτ_add hτ0 a) := by
  rw [koopmanAlgHom_apply, koopmanAlgHom_apply, ContinuousLinearMap.star_eq_adjoint, map_finsuppSum]
  change ((a.coeff.mapRange (starRingEnd ℂ) (map_zero _)).embDomain
      ⟨fun g ↦ -g, neg_injective⟩).sum (fun z c ↦ c • koopmanCLM τ hτ_mp z) = _
  rw [Finsupp.sum_embDomain,
    Finsupp.sum_mapRange_index (fun _ ↦ zero_smul ℂ (koopmanCLM τ hτ_mp _))]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  change (starRingEnd ℂ) (a.coeff z) • koopmanCLM τ hτ_mp (-z) =
    ContinuousLinearMap.adjoint (a.coeff z • koopmanCLM τ hτ_mp z)
  rw [← ContinuousLinearMap.star_eq_adjoint, star_smul, star_koopmanCLM τ hτ_mp hτ_add hτ0 z]; rfl
private lemma inner_koopmanAlgHom_eq_integral (ξ : Lp ℂ 2 μ) {ν : FiniteMeasure AlgPlaneDual}
    (hν : ∀ z : AlgebraicPlane, ν.pontryaginMeasureTransform z = ⟪ξ, koopmanCLM τ hτ_mp z ξ⟫_ℂ)
    (b : AddMonoidAlgebra ℂ AlgebraicPlane) :
    ⟪ξ, koopmanAlgHom τ hτ_mp hτ_add hτ0 b ξ⟫_ℂ =
      ∫ d : AlgPlaneDual, (PontryaginDual.evalAlgHom b d : ℂ) ∂ν.toMeasure := by
  rw [koopmanAlgHom_apply]
  simp only [Finsupp.sum, sum_apply, smul_apply, inner_sum, inner_smul_right]
  have hint : ∀ z ∈ b.coeff.support,
      Integrable (fun d : AlgPlaneDual ↦ b.coeff z * (d (Multiplicative.ofAdd z) : ℂ))
        ν.toMeasure := fun z _ ↦
    (TauCeti.PontryaginDual.integrable_coe_eval (Multiplicative.ofAdd z)).const_mul (b.coeff z)
  have hfun : (fun d : AlgPlaneDual ↦ PontryaginDual.evalAlgHom b d) =
      fun d : AlgPlaneDual ↦ ∑ z ∈ b.coeff.support,
        b.coeff z * (d (Multiplicative.ofAdd z) : ℂ) := by
    ext d; simp [PontryaginDual.evalAlgHom_apply, Finsupp.sum]
  rw [hfun, integral_finsetSum b.coeff.support hint]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [integral_const_mul, ← FiniteMeasure.pontryaginMeasureTransform_apply, hν z]
private lemma norm_koopmanAlgHom_le (a : AddMonoidAlgebra ℂ AlgebraicPlane) :
    ‖koopmanAlgHom τ hτ_mp hτ_add hτ0 a‖ ≤
      ‖(PontryaginDual.evalAlgHom a).toContinuousMapStarₐ ℂ‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun ξ ↦ ?_
  obtain ⟨ν, _, hν⟩ := (koopmanRep τ hτ_mp hτ_add hτ0).exists_pontryaginMeasureTransform_eq_inner
    (fun _ ↦ continuous_of_discreteTopology) (isUnitary_koopmanRep τ hτ_mp hτ_add hτ0) ξ
  have hnorm_sq : (‖koopmanAlgHom τ hτ_mp hτ_add hτ0 a ξ‖ ^ 2 : ℂ) =
      ∫ d : AlgPlaneDual, ((‖(PontryaginDual.evalAlgHom a) d‖ ^ 2 : ℝ) : ℂ) ∂ν.toMeasure := by
    calc (‖koopmanAlgHom τ hτ_mp hτ_add hτ0 a ξ‖ ^ 2 : ℂ)
        = ⟪koopmanAlgHom τ hτ_mp hτ_add hτ0 a ξ, koopmanAlgHom τ hτ_mp hτ_add hτ0 a ξ⟫_ℂ :=
            (@inner_self_eq_norm_sq_to_K ℂ (Lp ℂ 2 μ) _ _ _
              (koopmanAlgHom τ hτ_mp hτ_add hτ0 a ξ)).symm
      _ = ⟪ξ, (star (koopmanAlgHom τ hτ_mp hτ_add hτ0 a) *
              koopmanAlgHom τ hτ_mp hτ_add hτ0 a) ξ⟫_ℂ := by
            rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
              ContinuousLinearMap.adjoint_inner_right]
      _ = ⟪ξ, koopmanAlgHom τ hτ_mp hτ_add hτ0 (starAddAlg a * a) ξ⟫_ℂ := by
            rw [map_mul, koopmanAlgHom_starAddAlg]
      _ = ∫ d : AlgPlaneDual, (PontryaginDual.evalAlgHom (starAddAlg a * a) d : ℂ) ∂ν.toMeasure :=
            inner_koopmanAlgHom_eq_integral τ hτ_mp hτ_add hτ0 ξ hν (starAddAlg a * a)
      _ = ∫ d : AlgPlaneDual, ((‖(PontryaginDual.evalAlgHom a) d‖ ^ 2 : ℝ) : ℂ) ∂ν.toMeasure := by
            refine integral_congr_ae (.of_forall fun d ↦ ?_)
            rw [map_mul, evalAlgHom_starAddAlg, mul_apply,
              BoundedContinuousFunction.star_apply, Complex.star_def, Complex.conj_mul']; norm_cast
  have hmass : ν.toMeasure.real Set.univ = ‖ξ‖ ^ 2 := by
    have h0 := hν 0
    rw [FiniteMeasure.pontryaginMeasureTransform_zero, koopmanRep_apply, toAdd_ofAdd,
      koopmanCLM_zero _ _ hτ0, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply,
      @inner_self_eq_norm_sq_to_K ℂ (Lp ℂ 2 μ) _ _ _] at h0
    apply Complex.ofReal_injective; simpa using h0
  have hre_sq : ‖koopmanAlgHom τ hτ_mp hτ_add hτ0 a ξ‖ ^ 2 =
      ∫ d : AlgPlaneDual, ‖(PontryaginDual.evalAlgHom a) d‖ ^ 2 ∂ν.toMeasure := by
    rw [integral_complex_ofReal] at hnorm_sq; exact_mod_cast hnorm_sq
  have hle : ‖koopmanAlgHom τ hτ_mp hτ_add hτ0 a ξ‖ ^ 2 ≤
      (‖(PontryaginDual.evalAlgHom a).toContinuousMapStarₐ ℂ‖ * ‖ξ‖) ^ 2 := by
    rw [hre_sq, mul_pow, ← hmass]
    have hbound : ∀ d : AlgPlaneDual, ‖(PontryaginDual.evalAlgHom a) d‖ ^ 2 ≤
        ‖(PontryaginDual.evalAlgHom a).toContinuousMapStarₐ ℂ‖ ^ 2 := fun d ↦
      pow_le_pow_left₀ (norm_nonneg _)
        (((PontryaginDual.evalAlgHom a).toContinuousMapStarₐ ℂ).norm_coe_le_norm d) 2
    calc ∫ d : AlgPlaneDual, ‖(PontryaginDual.evalAlgHom a) d‖ ^ 2 ∂ν.toMeasure
        ≤ ∫ _ : AlgPlaneDual,
            ‖(PontryaginDual.evalAlgHom a).toContinuousMapStarₐ ℂ‖ ^ 2 ∂ν.toMeasure :=
          integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _) (integrable_const _)
            (.of_forall hbound)
      _ = ‖(PontryaginDual.evalAlgHom a).toContinuousMapStarₐ ℂ‖ ^ 2 *
            ν.toMeasure.real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hle
private lemma spectralRepCLM_evalAlgHom (a : AddMonoidAlgebra ℂ AlgebraicPlane) :
    ((koopmanAlgHom τ hτ_mp hτ_add hτ0).toLinearMap.extendOfNorm
      (((BoundedContinuousFunction.toContinuousMapStarₐ ℂ).toAlgHom.comp
        PontryaginDual.evalAlgHom).toLinearMap))
      ((PontryaginDual.evalAlgHom a).toContinuousMapStarₐ ℂ) =
      koopmanAlgHom τ hτ_mp hτ_add hτ0 a :=
  LinearMap.extendOfNorm_eq denseRange_evalAlgMap
    ⟨1, fun x ↦ (norm_koopmanAlgHom_le τ hτ_mp hτ_add hτ0 x).trans_eq (one_mul _).symm⟩ a

/-- The unital `⋆`-algebra homomorphism
`C(AlgPlaneDual, ℂ) →⋆ₐ[ℂ] (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)` extending `koopmanAlgHom`. -/
def spectralRep : C(AlgPlaneDual, ℂ) →⋆ₐ[ℂ] (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) where
  toFun := (koopmanAlgHom τ hτ_mp hτ_add hτ0).toLinearMap.extendOfNorm
    (((BoundedContinuousFunction.toContinuousMapStarₐ ℂ).toAlgHom.comp
      PontryaginDual.evalAlgHom).toLinearMap)
  map_one' := by
    have h1 : (1 : C(AlgPlaneDual, ℂ)) = (PontryaginDual.evalAlgHom 1).toContinuousMapStarₐ ℂ := by
      simp
    change ((koopmanAlgHom τ hτ_mp hτ_add hτ0).toLinearMap.extendOfNorm _) 1 = 1
    rw [h1, spectralRepCLM_evalAlgHom, map_one]
  map_mul' f g := by
    let φ := (koopmanAlgHom τ hτ_mp hτ_add hτ0).toLinearMap.extendOfNorm
      (((BoundedContinuousFunction.toContinuousMapStarₐ ℂ).toAlgHom.comp
        PontryaginDual.evalAlgHom).toLinearMap)
    change φ (f * g) = φ f * φ g
    refine DenseRange.induction_on₂ (p := fun x y ↦ φ (x * y) = φ x * φ y)
      denseRange_evalAlgMap ?_ ?_ f g
    · have hc1 : Continuous (fun p : C(AlgPlaneDual, ℂ) × C(AlgPlaneDual, ℂ) ↦ φ (p.1 * p.2)) :=
        φ.continuous.comp ((continuous_fst (X := C(AlgPlaneDual, ℂ))
          (Y := C(AlgPlaneDual, ℂ))).mul (continuous_snd (X := C(AlgPlaneDual, ℂ))
          (Y := C(AlgPlaneDual, ℂ))))
      have hc2 : Continuous (fun p : C(AlgPlaneDual, ℂ) × C(AlgPlaneDual, ℂ) ↦ φ p.1 * φ p.2) :=
        (φ.continuous.comp (continuous_fst (X := C(AlgPlaneDual, ℂ))
          (Y := C(AlgPlaneDual, ℂ)))).mul (φ.continuous.comp
          (continuous_snd (X := C(AlgPlaneDual, ℂ)) (Y := C(AlgPlaneDual, ℂ))))
      exact isClosed_eq hc1 hc2
    · intro a b
      have hm : (PontryaginDual.evalAlgHom a).toContinuousMapStarₐ ℂ *
          (PontryaginDual.evalAlgHom b).toContinuousMapStarₐ ℂ =
          (PontryaginDual.evalAlgHom (a * b)).toContinuousMapStarₐ ℂ := by rw [← map_mul, ← map_mul]
      rw [hm, spectralRepCLM_evalAlgHom, spectralRepCLM_evalAlgHom, spectralRepCLM_evalAlgHom,
        map_mul]
  map_zero' := map_zero _
  map_add' := map_add _
  commutes' c := by
    have hc : algebraMap ℂ C(AlgPlaneDual, ℂ) c =
        (PontryaginDual.evalAlgHom
          (algebraMap ℂ (AddMonoidAlgebra ℂ AlgebraicPlane) c)).toContinuousMapStarₐ ℂ := by
      rw [AlgHomClass.commutes, AlgHomClass.commutes]
    change ((koopmanAlgHom τ hτ_mp hτ_add hτ0).toLinearMap.extendOfNorm _) _ = _
    rw [hc, spectralRepCLM_evalAlgHom, AlgHomClass.commutes]
  map_star' f := by
    let φ := (koopmanAlgHom τ hτ_mp hτ_add hτ0).toLinearMap.extendOfNorm
      (((BoundedContinuousFunction.toContinuousMapStarₐ ℂ).toAlgHom.comp
        PontryaginDual.evalAlgHom).toLinearMap)
    change φ (star f) = star (φ f)
    refine denseRange_evalAlgMap.induction_on f ?_ ?_
    · have hadj : Continuous (fun T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ ↦ star T) := by
        simpa only [ContinuousLinearMap.star_eq_adjoint] using
          (ContinuousLinearMap.adjoint :
            (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) ≃ₗᵢ⋆[ℂ] (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)).continuous
      exact isClosed_eq (φ.continuous.comp continuous_star) (hadj.comp φ.continuous)
    · intro a
      have hstar : star ((PontryaginDual.evalAlgHom a).toContinuousMapStarₐ ℂ) =
          (PontryaginDual.evalAlgHom (starAddAlg a)).toContinuousMapStarₐ ℂ := by
        rw [← map_star, evalAlgHom_starAddAlg]
      rw [hstar, spectralRepCLM_evalAlgHom, spectralRepCLM_evalAlgHom, koopmanAlgHom_starAddAlg]
@[simp, grind =] theorem spectralRep_evalAlgHom (a : AddMonoidAlgebra ℂ AlgebraicPlane) :
    spectralRep τ hτ_mp hτ_add hτ0 ((PontryaginDual.evalAlgHom a).toContinuousMapStarₐ ℂ) =
      koopmanAlgHom τ hτ_mp hτ_add hτ0 a :=
  spectralRepCLM_evalAlgHom τ hτ_mp hτ_add hτ0 a
@[simp, grind =] theorem spectralRep_evalCharC (z : AlgebraicPlane) :
    spectralRep τ hτ_mp hτ_add hτ0 (evalCharC z) = koopmanCLM τ hτ_mp z := by
  have hsingle : evalCharC z =
      (PontryaginDual.evalAlgHom (AddMonoidAlgebra.single z 1)).toContinuousMapStarₐ ℂ := by
    ext d; simp [evalCharC, PontryaginDual.evalAlgHom_apply]
  rw [hsingle, spectralRep_evalAlgHom, koopmanAlgHom, AddMonoidAlgebra.lift_single, one_smul]; rfl

/-- The spectral projection-valued measure of the Koopman action on `AlgPlaneDual`. -/
def spectralPVM : TauCeti.ProjValMeasure AlgPlaneDual (Lp ℂ 2 μ) :=
  TauCeti.ProjValMeasure.ofRepresentation (spectralRep τ hτ_mp hτ_add hτ0)

theorem spectralPVM_def :
    spectralPVM τ hτ_mp hτ_add hτ0 =
      TauCeti.ProjValMeasure.ofRepresentation (spectralRep τ hτ_mp hτ_add hτ0) := rfl

/-- Spectral representation of diagonal matrix elements of `koopman`. -/
theorem inner_koopman_eq_integral_spectralPVM (ξ : Lp ℂ 2 μ) (z : AlgebraicPlane) :
    ⟪ξ, koopman τ hτ_mp z ξ⟫_ℂ =
      ∫ d : AlgPlaneDual, (AlgebraicPlane.evalChar z d : ℂ)
        ∂((spectralPVM τ hτ_mp hτ_add hτ0).diag ξ) := by
  have hfn : (fun d : AlgPlaneDual ↦ (AlgebraicPlane.evalChar z d : ℂ)) = evalCharC z :=
    funext fun d ↦ (evalCharC_apply z d).symm
  rw [spectralPVM_def, TauCeti.ProjValMeasure.ofRepresentation_diag, hfn,
    StarAlgHom.integral_representationDiagMeasure, spectralRep_evalCharC]; rfl
private lemma mem_contSubspace_of_diag_compl_eq_zero {v : Lp ℂ 2 μ}
    (hv : (spectralPVM τ hτ_mp hτ_add hτ0).diag v
      (AlgebraicPlane.contCharSubgroup : Set AlgPlaneDual)ᶜ = 0) :
    v ∈ contSubspace τ hτ_mp := by
  rw [mem_contSubspace_iff, tendsto_iff_norm_sub_tendsto_zero]
  have hnorm_sq : ∀ z : AlgebraicPlane,
      ‖koopman τ hτ_mp z v - v‖ ^ 2 =
        ∫ d : AlgPlaneDual, ‖(AlgebraicPlane.evalChar z d : ℂ) - 1‖ ^ 2
          ∂((spectralPVM τ hτ_mp hτ_add hτ0).diag v) := fun z ↦ by
    have hop : koopman τ hτ_mp z v - v =
        (spectralPVM τ hτ_mp hτ_add hτ0).integral
          (TauCeti.BoundedBorelFunction.ofContinuousMap (evalCharC z - 1)) v := by
      rw [spectralPVM_def, TauCeti.ProjValMeasure.integral_ofRepresentation_ofContinuousMap,
        map_sub, map_one, spectralRep_evalCharC]; simp
    rw [hop, TauCeti.ProjValMeasure.norm_sq_integral_apply]
    refine integral_congr_ae (.of_forall fun d ↦ ?_)
    rw [TauCeti.BoundedBorelFunction.coe_ofContinuousMap]
    dsimp only [ContinuousMap.sub_apply, ContinuousMap.one_apply]; rw [evalCharC_apply]
  have hpt : ∀ᵐ d ∂((spectralPVM τ hτ_mp hτ_add hτ0).diag v),
      Filter.Tendsto (fun z : AlgebraicPlane ↦ ‖(AlgebraicPlane.evalChar z d : ℂ) - 1‖ ^ 2)
        (Filter.comap AlgebraicPlane.toComplex (𝓝 0)) (𝓝 0) := by
    filter_upwards [ae_iff.mpr hv] with d hd
    obtain ⟨ξ, rfl⟩ := AlgebraicPlane.mem_contCharSubgroup_iff.mp hd
    have hcont : Continuous (fun x : ℂ ↦ ‖(Circle.exp (inner ℝ ξ x) : ℂ) - 1‖ ^ 2) := by fun_prop
    have h0 : ‖(Circle.exp (inner ℝ ξ (0 : ℂ)) : ℂ) - 1‖ ^ 2 = 0 := by simp
    have ht := (hcont.tendsto 0).comp (Filter.tendsto_comap (f := AlgebraicPlane.toComplex))
    rw [h0] at ht
    refine ht.congr fun z ↦ ?_
    change ‖(Circle.exp (inner ℝ ξ (z : ℂ)) : ℂ) - 1‖ ^ 2 =
      ‖(AlgebraicPlane.evalChar z (contChar ξ) : ℂ) - 1‖ ^ 2
    rw [AlgebraicPlane.evalChar_apply, AlgebraicPlane.contChar_apply]
  have hbound : ∀ z : AlgebraicPlane, ∀ᵐ d ∂((spectralPVM τ hτ_mp hτ_add hτ0).diag v),
      ‖‖(AlgebraicPlane.evalChar z d : ℂ) - 1‖ ^ 2‖ ≤ (4 : ℝ) := fun z ↦ .of_forall fun d ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 : ‖(AlgebraicPlane.evalChar z d : ℂ) - 1‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by norm_num [Circle.norm_coe])
    nlinarith [norm_nonneg ((AlgebraicPlane.evalChar z d : ℂ) - 1)]
  have hint_tend : Filter.Tendsto (fun z : AlgebraicPlane ↦
        ∫ d : AlgPlaneDual, ‖(AlgebraicPlane.evalChar z d : ℂ) - 1‖ ^ 2
          ∂((spectralPVM τ hτ_mp hτ_add hτ0).diag v))
      (Filter.comap AlgebraicPlane.toComplex (𝓝 0)) (𝓝 0) := by
    rw [← integral_zero AlgPlaneDual ℝ]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (4 : ℝ)) (.of_forall fun z ↦
      (((AlgebraicPlane.continuous_coe_evalChar z).sub
        continuous_const).norm.pow 2).aestronglyMeasurable)
      (.of_forall hbound) (integrable_const _) hpt
  exact ((hint_tend.congr fun z ↦ (hnorm_sq z).symm).sqrt.congr
    fun z ↦ Real.sqrt_sq (norm_nonneg _)).trans (by rw [Real.sqrt_zero])

/-- `contSubspace` equals the range of the spectral projection of `spectralPVM` on the
continuous character subgroup `AlgebraicPlane.contCharSubgroup`. -/
theorem contSubspace_eq_range_spectralPVM :
    contSubspace τ hτ_mp =
      ((spectralPVM τ hτ_mp hτ_add hτ0).proj
        (AlgebraicPlane.contCharSubgroup : Set AlgPlaneDual)
        AlgebraicPlane.measurableSet_contCharSubgroup).range := by
  let C : Set AlgPlaneDual := AlgebraicPlane.contCharSubgroup
  let hC : MeasurableSet C := AlgebraicPlane.measurableSet_contCharSubgroup
  let P := spectralPVM τ hτ_mp hτ_add hτ0
  have hdiag_compl : ∀ v : Lp ℂ 2 μ,
      v ∈ (P.proj C hC).range ↔ (P.diag v) Cᶜ = 0 := fun v ↦ by
    have hproj_eq : P.proj C hC v = v ↔ v ∈ (P.proj C hC).range := by
      refine ⟨fun h ↦ ⟨v, h⟩, fun ⟨w, hw⟩ ↦ ?_⟩
      rw [← hw]; change (P.proj C hC * P.proj C hC) w = P.proj C hC w; rw [P.proj_idem C hC]
    rw [← hproj_eq]
    have hcompl : ‖(1 - P.proj C hC) v‖ ^ 2 = ((P.diag v) Cᶜ).toReal := by
      have h1 : (1 - P.proj C hC) v = P.proj Cᶜ hC.compl v := by rw [P.proj_compl C hC]; rfl
      rw [h1, P.norm_sq_proj_apply Cᶜ hC.compl v]
    constructor
    · intro hv; have h0 : ‖(1 - P.proj C hC) v‖ ^ 2 = 0 := by simp [hv]
      rw [hcompl] at h0
      exact (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (measure_ne_top _ _)
    · intro hv; have h0 : ‖(1 - P.proj C hC) v‖ ^ 2 = 0 := by rw [hcompl, hv, ENNReal.toReal_zero]
      have hzero : (1 - P.proj C hC) v = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
      rw [sub_apply, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, sub_eq_zero]
        at hzero
      exact hzero.symm
  ext v; rw [hdiag_compl v]
  constructor
  · intro hv
    let _ : MeasurableSpace (PontryaginDual (Multiplicative ℂ)) := borel _
    let _ : BorelSpace (PontryaginDual (Multiplicative ℂ)) := ⟨rfl⟩
    obtain ⟨νℂ, _, hνℂ⟩ :=
      (contKoopmanExtRep τ hτ_mp hτ_add hτ0).exists_pontryaginMeasureTransform_eq_inner
        (fun w ↦ by
          simpa only [contKoopmanExtRep_apply, toAdd_ofAdd] using
            continuous_contKoopmanExt τ hτ_mp hτ_add w)
        (isUnitary_contKoopmanExtRep τ hτ_mp hτ_add hτ0) ⟨v, hv⟩
    let νD : FiniteMeasure AlgPlaneDual := νℂ.map dualRestrictHom
    let νP : FiniteMeasure AlgPlaneDual := ⟨P.diag v, inferInstance⟩
    have hmeas : Measurable (dualRestrictHom : PontryaginDual (Multiplicative ℂ) → AlgPlaneDual) :=
      dualRestrictHom.continuous.measurable
    have htrans : ∀ z : AlgebraicPlane,
        νD.pontryaginMeasureTransform z = νP.pontryaginMeasureTransform z := by
      intro z
      rw [FiniteMeasure.pontryaginMeasureTransform_apply, FiniteMeasure.toMeasure_map]
      change ∫ d : AlgPlaneDual, (d (Multiplicative.ofAdd z) : ℂ)
          ∂(νℂ.toMeasure.map (dualRestrictHom :
            PontryaginDual (Multiplicative ℂ) → AlgPlaneDual)) = _
      rw [integral_map hmeas.aemeasurable (TauCeti.PontryaginDual.continuous_coe_eval_const
            (Multiplicative.ofAdd z)).aestronglyMeasurable]
      have h1 : ∫ χ, (dualRestrictHom χ (Multiplicative.ofAdd z) : ℂ) ∂νℂ.toMeasure =
          νℂ.pontryaginMeasureTransform (z : ℂ) := by
        rw [FiniteMeasure.pontryaginMeasureTransform_apply]; rfl
      rw [h1, hνℂ (z : ℂ), contKoopmanExtRep_apply, toAdd_ofAdd, contKoopmanExt_toComplex,
        Submodule.coe_inner, coe_contKoopman_apply, FiniteMeasure.pontryaginMeasureTransform_apply]
      exact inner_koopman_eq_integral_spectralPVM τ hτ_mp hτ_add hτ0 v z
    have hdiag_eq : P.diag v =
        νℂ.toMeasure.map (dualRestrictHom : PontryaginDual (Multiplicative ℂ) → AlgPlaneDual) := by
      have h := congrArg FiniteMeasure.toMeasure
        (FiniteMeasure.ext_of_forall_pontryaginMeasureTransform_eq htrans)
      simpa [νD, νP, FiniteMeasure.toMeasure_map] using h.symm
    rw [hdiag_eq, Measure.map_apply hmeas hC.compl]
    have hempty : (dualRestrictHom : PontryaginDual (Multiplicative ℂ) → AlgPlaneDual) ⁻¹' Cᶜ =
        ∅ := by
      ext χ; simp [C, dualRestrictHom_mem_contCharSubgroup χ]
    rw [hempty, measure_empty]
  · exact mem_contSubspace_of_diag_compl_eq_zero τ hτ_mp hτ_add hτ0

/-- The spectral projection of `contCharSubgroup` coincides with orthogonal projection onto
`contSubspace`. -/
theorem spectralPVM_proj_contCharSubgroup :
    (spectralPVM τ hτ_mp hτ_add hτ0).proj
      (AlgebraicPlane.contCharSubgroup : Set AlgPlaneDual)
      AlgebraicPlane.measurableSet_contCharSubgroup =
      (contSubspace τ hτ_mp).starProjection := by
  let P := (spectralPVM τ hτ_mp hτ_add hτ0).proj
    (AlgebraicPlane.contCharSubgroup : Set AlgPlaneDual)
    AlgebraicPlane.measurableSet_contCharSubgroup
  have hsym : ∀ x y : Lp ℂ 2 μ, ⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ :=
    ((spectralPVM τ hτ_mp hτ_add hτ0).isSelfAdjoint_proj _ _).isSymmetric
  ext1 v
  refine ((contSubspace τ hτ_mp).eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_).symm
  · rw [contSubspace_eq_range_spectralPVM τ hτ_mp hτ_add hτ0]; exact ⟨v, rfl⟩
  · intro w hw
    rw [contSubspace_eq_range_spectralPVM τ hτ_mp hτ_add hτ0] at hw
    obtain ⟨u, rfl⟩ := hw
    change ⟪v - P v, P u⟫_ℂ = 0
    rw [inner_sub_left, hsym v (P u), ← mul_apply_eq_comp,
      (spectralPVM τ hτ_mp hτ_add hτ0).proj_idem _ AlgebraicPlane.measurableSet_contCharSubgroup,
      sub_self]

/-- For `b ∈ (contSubspace)ᗮ`, the diagonal spectral measure `diag b` gives mass `0` to
`contCharSubgroup`. -/
theorem diag_contCharSubgroup_eq_zero_of_mem_orthogonal {b : Lp ℂ 2 μ}
    (hb : b ∈ (contSubspace τ hτ_mp)ᗮ) :
    (spectralPVM τ hτ_mp hτ_add hτ0).diag b
      (AlgebraicPlane.contCharSubgroup : Set AlgPlaneDual) = 0 := by
  have hPb : (spectralPVM τ hτ_mp hτ_add hτ0).proj
      (AlgebraicPlane.contCharSubgroup : Set AlgPlaneDual)
      AlgebraicPlane.measurableSet_contCharSubgroup b = 0 := by
    rw [spectralPVM_proj_contCharSubgroup]
    exact (contSubspace τ hτ_mp).starProjection_apply_eq_zero_iff.mpr hb
  have hsq := (spectralPVM τ hτ_mp hτ_add hτ0).norm_sq_proj_apply
    (AlgebraicPlane.contCharSubgroup : Set AlgPlaneDual)
    AlgebraicPlane.measurableSet_contCharSubgroup b
  rw [hPb, norm_zero, zero_pow two_ne_zero] at hsq
  exact (ENNReal.toReal_eq_zero_iff _).mp hsq.symm |>.resolve_right (measure_ne_top _ _)
end SpectralPVM

/-! ### 5. Equivariance with Algebraic Circle Unitaries (Part (iv)) -/
private lemma tendsto_mul_comap_zero (u : AlgUnitCircle) :
    Filter.Tendsto (fun z : AlgebraicPlane ↦ (u : AlgebraicPlane) * z)
      (Filter.comap AlgebraicPlane.toComplex (𝓝 0))
      (Filter.comap AlgebraicPlane.toComplex (𝓝 0)) := by
  rw [Filter.tendsto_comap_iff]
  have hmul : Continuous (fun x : ℂ ↦ ((u : AlgebraicPlane) : ℂ) * x) :=
    continuous_const.mul continuous_id
  have h0 : Filter.Tendsto (fun x : ℂ ↦ ((u : AlgebraicPlane) : ℂ) * x) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero] using hmul.continuousAt (x := 0).tendsto
  exact (h0.comp (Filter.tendsto_comap (f := AlgebraicPlane.toComplex))).congr fun z ↦ by simp

section Equivariance
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (τ : AlgebraicPlane → Ω → Ω) (hτ_mp : ∀ z, MeasurePreserving (τ z) μ μ)
include τ hτ_mp
/-- A unitary `V` intertwining `koopman z` with `koopman (u * z)` preserves membership in
`contSubspace`. -/
theorem mem_contSubspace_map_iff (u : AlgUnitCircle) (V : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ)
    (hV : ∀ z v, V (koopman τ hτ_mp z v) = koopman τ hτ_mp ((u : AlgebraicPlane) * z) (V v))
    (v : Lp ℂ 2 μ) :
    V v ∈ contSubspace τ hτ_mp ↔ v ∈ contSubspace τ hτ_mp := by
  constructor
  · intro hVv; rw [mem_contSubspace_iff] at hVv ⊢
    have hVsymm : ∀ z : AlgebraicPlane,
        koopman τ hτ_mp z v = V.symm (koopman τ hτ_mp ((u : AlgebraicPlane) * z) (V v)) :=
      fun z ↦ by rw [← hV z v, V.symm_apply_apply]
    have hlim := ((V.symm.continuous.tendsto (V v)).comp
      (hVv.comp (tendsto_mul_comap_zero u))).congr fun z ↦ (hVsymm z).symm
    simpa only [V.symm_apply_apply] using hlim
  · intro hv; rw [mem_contSubspace_iff] at hv ⊢
    have hVw : ∀ w : AlgebraicPlane, koopman τ hτ_mp w (V v) =
        V (koopman τ hτ_mp (((u⁻¹ : AlgUnitCircle) : AlgebraicPlane) * w) v) := fun w ↦ by
      rw [hV, ← mul_assoc, ← AlgUnitCircle.coe_mul, mul_inv_cancel, AlgUnitCircle.coe_one, one_mul]
    exact ((V.continuous.tendsto v).comp (hv.comp (tendsto_mul_comap_zero u⁻¹))).congr
      fun w ↦ (hVw w).symm

/-- If `V` intertwines `koopman z` with `koopman (u * z)`, it maps `contSubspace` onto itself. -/
theorem image_contSubspace_eq (u : AlgUnitCircle) (V : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ)
    (hV : ∀ z v, V (koopman τ hτ_mp z v) = koopman τ hτ_mp ((u : AlgebraicPlane) * z) (V v)) :
    V '' (contSubspace τ hτ_mp : Set (Lp ℂ 2 μ)) = (contSubspace τ hτ_mp : Set (Lp ℂ 2 μ)) := by
  ext w; constructor
  · rintro ⟨v, hv, rfl⟩; exact (mem_contSubspace_map_iff τ hτ_mp u V hV v).mpr hv
  · intro hw; refine ⟨V.symm w, ?_, V.apply_symm_apply w⟩
    have hmem : V (V.symm w) ∈ contSubspace τ hτ_mp := by rwa [V.apply_symm_apply]
    exact (mem_contSubspace_map_iff τ hτ_mp u V hV (V.symm w)).mp hmem

/-- If `V` intertwines `koopman z` with `koopman (u * z)`, `contSubspace.map V = contSubspace`. -/
theorem map_contSubspace_eq (u : AlgUnitCircle) (V : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ)
    (hV : ∀ z v, V (koopman τ hτ_mp z v) = koopman τ hτ_mp ((u : AlgebraicPlane) * z) (V v)) :
    (contSubspace τ hτ_mp).map V.toLinearIsometry.toLinearMap = contSubspace τ hτ_mp :=
  SetLike.ext' (image_contSubspace_eq τ hτ_mp u V hV)

/-- A unitary `V` intertwining `koopman z` with `koopman (u * z)` commutes pointwise with the
orthogonal projection onto `contSubspace`. -/
theorem starProjection_comp_equiv (u : AlgUnitCircle) (V : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ)
    (hV : ∀ z v, V (koopman τ hτ_mp z v) = koopman τ hτ_mp ((u : AlgebraicPlane) * z) (V v))
    (v : Lp ℂ 2 μ) :
    V ((contSubspace τ hτ_mp).starProjection v) = (contSubspace τ hτ_mp).starProjection (V v) := by
  have hmap := map_contSubspace_eq τ hτ_mp u V hV
  have _ : ((contSubspace τ hτ_mp).map V.toLinearIsometry.toLinearMap).HasOrthogonalProjection :=
    by rw [hmap]; infer_instance
  have hlin := V.toLinearIsometry.map_starProjection (contSubspace τ hτ_mp) v
  change V.toLinearIsometry ((contSubspace τ hτ_mp).starProjection v) =
    (contSubspace τ hτ_mp).starProjection (V.toLinearIsometry v)
  simpa only [hmap] using hlin
/-- `V` commutes with `(contSubspace).starProjection` when intertwining `koopman` by `u`. -/
theorem commute_starProjection (u : AlgUnitCircle) (V : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ)
    (hV : ∀ z v, V (koopman τ hτ_mp z v) = koopman τ hτ_mp ((u : AlgebraicPlane) * z) (V v)) :
    Commute (V.toContinuousLinearEquiv : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
      (contSubspace τ hτ_mp).starProjection :=
  ContinuousLinearMap.ext fun v ↦ starProjection_comp_equiv τ hτ_mp u V hV v
end Equivariance
end AlgebraicPlane

end
