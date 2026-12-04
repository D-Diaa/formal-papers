/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.NormalSynchronousGauge.NormalChart
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.Translate

/-!
# Uniform Higher-Derivative Bounds in Geodesic Normal Coordinates

This module establishes local joint `C^∞` regularity of the geodesic normal-coordinate metric,
inverse metric, and volume density with respect to basepoint and normal coordinates, `O(n)`
equivariance bounds for their iterated Fréchet derivatives, and basis-independent uniform `C^L`
bounds across compact boundaryless smooth Riemannian manifolds.

## Main declarations

* `TauCeti.exists_compact_slice_iteratedFDeriv_bound`: uniform `C^L` slice derivative bound over
  compact product patches for jointly `C^∞` maps.
* `TauCeti.localFrameBasis`, `TauCeti.localFrameBasis_apply`, `TauCeti.isOpen_chartImage_of_isOpen`:
  pointwise orthonormal basis induced by an orthonormal local tangent frame and openness of chart
  images.
* `TauCeti.norm_iteratedFDeriv_normalCoordVolDensity_changeBasis`: exact `O(n)` invariance of
  the norm of the `l`-th iterated Fréchet derivative of `normalCoordVolDensity`.
* `TauCeti.norm_iteratedFDeriv_normalMetricMatrix_entry_changeBasis_le` and
  `TauCeti.norm_iteratedFDeriv_normalInvMetricMatrix_entry_changeBasis_le`: `O(n)` change-of-basis
  bounds on iterated Fréchet derivatives of `normalMetricMatrix` and `normalInvMetricMatrix`.
* `TauCeti.exists_local_orthonormalFrame_normalMetric_contDiffOn`: every point of a boundaryless
  smooth Riemannian manifold admits a local smooth orthonormal frame and a uniform normal ball on
  which the normal metric, inverse metric, and volume density vary jointly `C^∞` in `(x₀, y)`.
* `TauCeti.exists_uniform_normalGeometry_bounds`: master compact-manifold theorem giving a single
  uniform normal radius `r > 0`, a uniform positive lower bound on `normalCoordVolDensity`, and
  basis-independent uniform `C^L` bounds on all iterated Fréchet derivatives of the metric, inverse
  metric, and volume density on `Metric.closedBall 0 (r / 2)`.
* `TauCeti.exists_uniform_normalMetricMatrix_iteratedFDeriv_bound`,
  `TauCeti.exists_uniform_normalInvMetricMatrix_iteratedFDeriv_bound`,
  `TauCeti.exists_uniform_normalCoordVolDensity_iteratedFDeriv_bound`: specialized uniform `C^L`
  bounds for each geometric coefficient.
* `TauCeti.normalInvMetricMatrix_uniform_bounds` and `TauCeti.normalCoordVolDensity_uniform_bounds`:
  bundled uniform bounds together with canonical 0-jet and vanishing 1-jet identities at `0`.
* `TauCeti.uniformBounds_sphere_fin2_witness`: non-vacuity witness instantiating the compact
  uniform bounds on the round 2-sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`.
-/

@[expose] public section

open Bundle Filter Manifold Set TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Matrix Topology

noncomputable section

namespace TauCeti

/-! ### 1. Normed-space slice and matrix-regularity helpers -/

section SliceHelpers

private lemma norm_iteratedFDeriv_slice_le {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {U : Set E₁} {B : Set E₂} {F : E₁ × E₂ → ℝ}
    (hU : IsOpen U) (hB : IsOpen B) (hF : ContDiffOn ℝ ∞ F (U ×ˢ B))
    {u : E₁} (hu : u ∈ U) {y : E₂} (hy : y ∈ B) (l : ℕ) :
    ‖iteratedFDeriv ℝ l (fun z ↦ F (u, z)) y‖ ≤ ‖iteratedFDeriv ℝ l F (u, y)‖ := by
  let inr : E₂ →L[ℝ] E₁ × E₂ := ContinuousLinearMap.inr ℝ E₁ E₂
  let G : E₁ × E₂ → ℝ := fun p ↦ F ((u, (0 : E₂)) + p)
  let W : Set (E₁ × E₂) := (fun p : E₁ × E₂ ↦ (u, (0 : E₂)) + p) ⁻¹' (U ×ˢ B)
  have hW_open : IsOpen W := (hU.prod hB).preimage (continuous_const.add continuous_id)
  have hG_cd : ContDiffOn ℝ ∞ G W :=
    hF.comp (contDiff_const.add contDiff_id).contDiffOn fun _ hp ↦ hp
  have hinr_pre : inr ⁻¹' W = B := by
    ext z
    simp [inr, W, hu]
  have hyW : inr y ∈ W := by
    change ((u, (0 : E₂)) + ((0 : E₁), y)) ∈ U ×ˢ B
    simpa only [Prod.mk_add_mk, add_zero, zero_add] using Set.mk_mem_prod hu hy
  have hcomp_eq : G ∘ inr = fun z ↦ F (u, z) := by
    funext z
    change F ((u, (0 : E₂)) + ((0 : E₁), z)) = F (u, z)
    simp only [Prod.mk_add_mk, add_zero, zero_add]
  have hderiv :
      iteratedFDeriv ℝ l (fun z ↦ F (u, z)) y =
        (iteratedFDeriv ℝ l F (u, y)).compContinuousLinearMap (fun _ ↦ inr) := by
    rw [← hcomp_eq, ← iteratedFDerivWithin_of_isOpen l (hinr_pre.symm ▸ hB)
      (by rwa [hinr_pre])]
    rw [inr.iteratedFDerivWithin_comp_right hG_cd hW_open.uniqueDiffOn
      (hinr_pre.symm ▸ hB).uniqueDiffOn hyW (by simp)]
    rw [iteratedFDerivWithin_of_isOpen l hW_open hyW]
    have hshift := iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := F) l (u, (0 : E₂)) (inr y)
    have hpt : (u, (0 : E₂)) + inr y = (u, y) := by
      change (u, (0 : E₂)) + ((0 : E₁), y) = (u, y)
      simp only [Prod.mk_add_mk, add_zero, zero_add]
    rw [hpt] at hshift
    exact congrArg (fun M ↦ M.compContinuousLinearMap (fun _ ↦ inr)) hshift
  rw [hderiv]
  have hinr_norm : ‖inr‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
      simp [inr]
  calc
    ‖(iteratedFDeriv ℝ l F (u, y)).compContinuousLinearMap (fun _ ↦ inr)‖
        ≤ ‖iteratedFDeriv ℝ l F (u, y)‖ * ∏ _ : Fin l, ‖inr‖ :=
      ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ ‖iteratedFDeriv ℝ l F (u, y)‖ * ∏ _ : Fin l, (1 : ℝ) := by
      gcongr
    _ = ‖iteratedFDeriv ℝ l F (u, y)‖ := by simp

/-- Uniform `C^L` slice derivative bound over a compact product `K₁ ×ˢ K₂ ⊆ U ×ˢ B` for a
jointly `C^∞` scalar function `F : E₁ × E₂ → ℝ`. -/
theorem exists_compact_slice_iteratedFDeriv_bound {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {U : Set E₁} {B : Set E₂} {K₁ : Set E₁} {K₂ : Set E₂} {F : E₁ × E₂ → ℝ}
    (hU : IsOpen U) (hB : IsOpen B) (hF : ContDiffOn ℝ ∞ F (U ×ˢ B))
    (hK₁ : IsCompact K₁) (hK₁U : K₁ ⊆ U) (hK₂ : IsCompact K₂) (hK₂B : K₂ ⊆ B)
    (l : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ K₁, ∀ y ∈ K₂,
      ‖iteratedFDeriv ℝ l (fun z ↦ F (u, z)) y‖ ≤ C := by
  have hcont_w : ContinuousOn (iteratedFDerivWithin ℝ l F (U ×ˢ B)) (U ×ˢ B) :=
    hF.continuousOn_iteratedFDerivWithin (by simp) (hU.prod hB).uniqueDiffOn
  have hcont : ContinuousOn (iteratedFDeriv ℝ l F) (U ×ˢ B) :=
    hcont_w.congr fun p hp ↦ (iteratedFDerivWithin_of_isOpen l (hU.prod hB) hp).symm
  obtain ⟨C, hC⟩ := (hK₁.prod hK₂).exists_bound_of_continuousOn
    (hcont.mono (Set.prod_mono hK₁U hK₂B))
  refine ⟨max 0 C, le_max_left _ _, fun u hu y hy ↦ ?_⟩
  exact (norm_iteratedFDeriv_slice_le hU hB hF (hK₁U hu) (hK₂B hy) l).trans
    ((hC (u, y) ⟨hu, hy⟩).trans (le_max_right _ _))

private lemma contDiffOn_det_of_entries_general {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
    {A : F → Matrix (Fin n) (Fin n) ℝ} {s : Set F}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun p ↦ A p i j) s) :
    ContDiffOn ℝ ∞ (fun p ↦ (A p).det) s := by
  classical
  have hexp : (fun p ↦ (A p).det) = fun p ↦ ∑ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, A p (σ i) i := by
    funext p
    rw [Matrix.det_apply]
    simp [Units.smul_def]
  rw [hexp]
  exact ContDiffOn.sum fun σ _ ↦ contDiffOn_const.mul (contDiffOn_prod fun i _ ↦ hA (σ i) i)

private lemma contDiffOn_inv_entry_of_entries_general {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
    {A : F → Matrix (Fin n) (Fin n) ℝ} {s : Set F}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun p ↦ A p i j) s)
    (hdet : ∀ p ∈ s, (A p).det ≠ 0) (i j : Fin n) :
    ContDiffOn ℝ ∞ (fun p ↦ (A p)⁻¹ i j) s := by
  classical
  have hcongr : EqOn (fun p ↦ (A p)⁻¹ i j)
      (fun p ↦ ((A p).det)⁻¹ * (A p).adjugate i j) s := fun p _ ↦ by
    change (A p)⁻¹ i j = (A p).det⁻¹ * (A p).adjugate i j
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
  refine ContDiffOn.congr (ContDiffOn.mul ?_ ?_) hcongr
  · exact (contDiffOn_det_of_entries_general hA).inv hdet
  · have hadj : (fun p ↦ (A p).adjugate i j) =
        fun p ↦ ((A p).updateRow j (Pi.single i (1 : ℝ))).det :=
      funext fun p ↦ Matrix.adjugate_apply _ i j
    rw [hadj]
    refine contDiffOn_det_of_entries_general fun k l ↦ ?_
    by_cases hkj : k = j
    · subst k
      simpa only [Matrix.updateRow_self] using contDiffOn_const
    · simp only [Matrix.updateRow_apply, hkj, ite_false]
      exact hA k l

end SliceHelpers

/-! ### 2. `O(n)` equivariance of iterated Fréchet derivatives -/

section ChangeOfBasisIteratedFDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Changing orthonormal basis at `x₀` preserves the norm of every iterated Fréchet derivative of
`normalCoordVolDensity` up to the orthogonal rotation `e'.repr ∘ e.repr.symm`. -/
theorem norm_iteratedFDeriv_normalCoordVolDensity_changeBasis {n : ℕ} (x₀ : M)
    (e e' : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀))
    (y : EuclideanSpace ℝ (Fin n)) (l : ℕ) :
    ‖iteratedFDeriv ℝ l (normalCoordVolDensity I M x₀ e) y‖ =
      ‖iteratedFDeriv ℝ l (normalCoordVolDensity I M x₀ e') (e'.repr (e.repr.symm y))‖ := by
  let Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    e.repr.symm.trans e'.repr
  have hfn : normalCoordVolDensity I M x₀ e = normalCoordVolDensity I M x₀ e' ∘ Q :=
    funext fun z ↦ normalCoordVolDensity_changeBasis x₀ e e' z
  rw [hfn]
  exact Q.norm_iteratedFDeriv_comp_right (normalCoordVolDensity I M x₀ e') y l

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma norm_iteratedFDeriv_matrix_conj_le {n : ℕ} {x₀ : M}
    (e e' : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀))
    {A B : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {y : EuclideanSpace ℝ (Fin n)} (l : ℕ)
    (hconj : ∀ z, A z =
      (Matrix.of fun a i ↦ ⟪e' a, e i⟫_ℝ)ᵀ * B (e'.repr (e.repr.symm z)) *
        Matrix.of fun a i ↦ ⟪e' a, e i⟫_ℝ)
    (hB_cd : ∀ a b : Fin n, ContDiffAt ℝ l (fun w ↦ B w a b) (e'.repr (e.repr.symm y)))
    (i j : Fin n) :
    ‖iteratedFDeriv ℝ l (fun z ↦ A z i j) y‖ ≤
      ∑ a : Fin n, ∑ b : Fin n,
        ‖iteratedFDeriv ℝ l (fun w ↦ B w a b) (e'.repr (e.repr.symm y))‖ := by
  let Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    e.repr.symm.trans e'.repr
  let O : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a k ↦ ⟪e' a, e k⟫_ℝ
  have hentry : (fun z ↦ A z i j) = fun z ↦
      ∑ a : Fin n, ∑ b : Fin n, (O a i * O b j) • ((fun w ↦ B w a b) ∘ Q) z := by
    funext z
    rw [hconj z]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul, Function.comp_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    change (O a i * B (Q z) a b) * O b j = O a i * O b j * B (Q z) a b
    ring
  have hQ_cd : ContDiffAt ℝ l (⇑Q) y := Q.toContinuousLinearEquiv.contDiff.contDiffAt
  have hterm_cd : ∀ a b : Fin n,
      ContDiffAt ℝ l (fun z ↦ (O a i * O b j) • ((fun w ↦ B w a b) ∘ Q) z) y := fun a b ↦
    ((hB_cd a b).comp y hQ_cd).const_smul (O a i * O b j)
  rw [hentry, iteratedFDeriv_fun_sum_apply fun a _ ↦ ContDiffAt.sum fun b _ ↦ hterm_cd a b]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
  rw [iteratedFDeriv_fun_sum_apply fun b _ ↦ hterm_cd a b]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
  rw [iteratedFDeriv_const_smul_apply' ((hB_cd a b).comp y hQ_cd), norm_smul, Real.norm_eq_abs,
    Q.norm_iteratedFDeriv_comp_right (fun w ↦ B w a b) y l]
  have hO_le : ∀ p q : Fin n, |O p q| ≤ 1 := fun p q ↦ by
    have h1 := abs_real_inner_le_norm (e' p) (e q)
    rw [e'.orthonormal.1 p, e.orthonormal.1 q, mul_one] at h1
    exact h1
  have hab : |O a i * O b j| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul (hO_le a i) (hO_le b j) (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
  exact mul_le_of_le_one_left (norm_nonneg _) hab

/-- On a normal ball, the norm of the `l`-th iterated Fréchet derivative of any entry of
`normalMetricMatrix` under an arbitrary orthonormal basis `e` is bounded by the sum of the
corresponding derivative norms under any reference orthonormal basis `e'`. -/
theorem norm_iteratedFDeriv_normalMetricMatrix_entry_changeBasis_le
    [I.Boundaryless] [T2Space M] {n : ℕ} {x₀ : M} {r : ℝ}
    (h : IsNormalDomain I M x₀ (Metric.ball 0 r))
    (e e' : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀))
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Metric.ball 0 r) (i j : Fin n) (l : ℕ) :
    ‖iteratedFDeriv ℝ l (fun z ↦ normalMetricMatrix I M x₀ e z i j) y‖ ≤
      ∑ a : Fin n, ∑ b : Fin n,
        ‖iteratedFDeriv ℝ l (fun w ↦ normalMetricMatrix I M x₀ e' w a b)
          (e'.repr (e.repr.symm y))‖ := by
  have hy' : e'.repr (e.repr.symm y) ∈ Metric.ball 0 r := by
    simpa only [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map] using hy
  refine norm_iteratedFDeriv_matrix_conj_le e e' l
    (normalMetricMatrix_changeBasis x₀ e e') (fun a b ↦ ?_) i j
  exact ((contDiffOn_normalMetricMatrix_entry h e' a b).contDiffAt
    (Metric.isOpen_ball.mem_nhds hy')).of_le (by simp)

/-- On a normal ball, the norm of the `l`-th iterated Fréchet derivative of any entry of
`normalInvMetricMatrix` under an arbitrary orthonormal basis `e` is bounded by the sum of the
corresponding derivative norms under any reference orthonormal basis `e'`. -/
theorem norm_iteratedFDeriv_normalInvMetricMatrix_entry_changeBasis_le
    [I.Boundaryless] [T2Space M] {n : ℕ} {x₀ : M} {r : ℝ}
    (h : IsNormalDomain I M x₀ (Metric.ball 0 r))
    (e e' : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀))
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Metric.ball 0 r) (i j : Fin n) (l : ℕ) :
    ‖iteratedFDeriv ℝ l (fun z ↦ normalInvMetricMatrix I M x₀ e z i j) y‖ ≤
      ∑ a : Fin n, ∑ b : Fin n,
        ‖iteratedFDeriv ℝ l (fun w ↦ normalInvMetricMatrix I M x₀ e' w a b)
          (e'.repr (e.repr.symm y))‖ := by
  have hy' : e'.repr (e.repr.symm y) ∈ Metric.ball 0 r := by
    simpa only [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map] using hy
  refine norm_iteratedFDeriv_matrix_conj_le e e' l
    (normalInvMetricMatrix_changeBasis x₀ e e') (fun a b ↦ ?_) i j
  exact ((contDiffOn_normalInvMetricMatrix_entry h e' a b).contDiffAt
    (Metric.isOpen_ball.mem_nhds hy')).of_le (by simp)

end ChangeOfBasisIteratedFDeriv

/-! ### 3. Local smooth orthonormal frames and joint `C^∞` normal-coordinate families -/

section LocalSmoothFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Pointwise orthonormal basis of `TangentSpace I x` induced by an orthonormal smooth local
tangent frame `e` on `U`. -/
def localFrameBasis {n : ℕ} {U : Set M}
    {e : Fin n → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I E ∞ e U)
    (horth : ∀ x ∈ U, Orthonormal ℝ (fun i ↦ e i x))
    {x : M} (hx : x ∈ U) : OrthonormalBasis (Fin n) ℝ (TangentSpace I x) :=
  (he.toBasisAt hx).toOrthonormalBasis (by
    have hcoe : (⇑(he.toBasisAt hx) : Fin n → TangentSpace I x) = fun i ↦ e i x :=
      funext (he.toBasisAt_coe hx)
    rw [hcoe]
    exact horth x hx)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Evaluation of `localFrameBasis` at index `i` equals `e i x`. -/
@[simp]
theorem localFrameBasis_apply {n : ℕ} {U : Set M}
    {e : Fin n → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I E ∞ e U)
    (horth : ∀ x ∈ U, Orthonormal ℝ (fun i ↦ e i x))
    {x : M} (hx : x ∈ U) (i : Fin n) :
    localFrameBasis he horth hx i = e i x := by
  simp [localFrameBasis, Module.Basis.coe_toOrthonormalBasis, IsLocalFrameOn.toBasisAt_coe]

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- The image under `extChartAt I y₀` of an open subset of its source is open. -/
theorem isOpen_chartImage_of_isOpen (y₀ : M) {W₀ : Set M}
    (hW₀_open : IsOpen W₀) (hW₀_src : W₀ ⊆ (extChartAt I y₀).source) :
    IsOpen (extChartAt I y₀ '' W₀) := by
  let c := extChartAt I y₀
  have hc_img_eq : c '' W₀ = c.target ∩ c.symm ⁻¹' W₀ := by
    ext z
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨c.map_source (hW₀_src hq),
        by simpa only [mem_preimage, c.left_inv (hW₀_src hq)] using hq⟩
    · rintro ⟨hz_tgt, hz_pre⟩
      exact ⟨c.symm z, hz_pre, c.right_inv hz_tgt⟩
  rw [hc_img_eq]
  exact (continuousOn_extChartAt_symm y₀).isOpen_inter_preimage
    (isOpen_extChartAt_target y₀) hW₀_open

private lemma contMDiffOn_chartExpM {y₀ : M} {W₀ : Set M}
    (hW₀_src : W₀ ⊆ (extChartAt I y₀).source)
    {toV : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    {e : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x}
    (he_W₀ : IsLocalFrameOn I E ∞ e W₀) (he_orth_W₀ : ∀ x ∈ W₀, Orthonormal ℝ (fun i ↦ e i x))
    {r₀ : ℝ} (hW₀_norm : ∀ q ∈ W₀, IsNormalDomain I M q (Metric.ball 0 r₀)) :
    let n := Module.finrank ℝ E
    let V := EuclideanSpace ℝ (Fin n)
    let U_coord : Set V := toV '' (extChartAt I y₀ '' W₀)
    let cFromV : V → M := fun u ↦ (extChartAt I y₀).symm (toV.symm u)
    let expM : V × V → M := fun p ↦
      riemannianExp I M (cFromV p.1) (∑ i : Fin n, p.2 i • e i (cFromV p.1))
    ContMDiffOn 𝓘(ℝ, V × V) I ∞ expM (U_coord ×ˢ Metric.ball (0 : V) r₀) := by
  let n := Module.finrank ℝ E
  let V := EuclideanSpace ℝ (Fin n)
  let _ : IsManifold I (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let c := extChartAt I y₀
  let U_coord : Set V := toV '' (c '' W₀)
  let cFromV : V → M := fun u ↦ c.symm (toV.symm u)
  have hcFromV_mem : ∀ u ∈ U_coord, cFromV u ∈ W₀ := by
    rintro u ⟨z, ⟨q, hq, rfl⟩, rfl⟩
    simpa only [cFromV, ContinuousLinearEquiv.symm_apply_apply, c.left_inv (hW₀_src hq)] using hq
  have hcFromV_cd : ContMDiffOn 𝓘(ℝ, V) I ∞ cFromV U_coord := by
    have hmaps : MapsTo toV.symm U_coord c.target := by
      rintro u ⟨z, ⟨q, hq, rfl⟩, rfl⟩
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact c.map_source (hW₀_src hq)
    exact (contMDiffOn_extChartAt_symm (I := I) y₀).comp
      toV.symm.contDiff.contMDiff.contMDiffOn hmaps
  have hb : ContMDiffOn 𝓘(ℝ, V × V) I ∞ (fun p : V × V ↦ cFromV p.1)
      (U_coord ×ˢ Metric.ball (0 : V) r₀) :=
    hcFromV_cd.comp contDiff_fst.contMDiff.contMDiffOn fun _ hp ↦ hp.1
  have hlift : ContMDiffOn 𝓘(ℝ, V × V) I.tangent ∞
      (fun p : V × V ↦ TotalSpace.mk' E (cFromV p.1) (∑ i : Fin n, p.2 i • e i (cFromV p.1)))
      (U_coord ×ˢ Metric.ball (0 : V) r₀) := by
    refine ContMDiffOn.sum_sectionAlong (F := E) (V := fun x : M ↦ TangentSpace I x)
      Finset.univ (fun i p ↦ p.2 i • e i (cFromV p.1)) hb fun i _ ↦ ?_
    have hsc : ContMDiffOn 𝓘(ℝ, V × V) 𝓘(ℝ) ∞ (fun p : V × V ↦ p.2 i)
        (U_coord ×ˢ Metric.ball (0 : V) r₀) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) i).contDiff.comp
        contDiff_snd).contMDiff.contMDiffOn
    exact hsc.smul_totalSpace ((he_W₀.contMDiffOn i).comp hb fun _ hp ↦ hcFromV_mem _ hp.1)
  refine contMDiffOn_riemannianExp_tangentBundle.comp hlift fun p hp ↦ ?_
  have hq : cFromV p.1 ∈ W₀ := hcFromV_mem p.1 hp.1
  let e_q := localFrameBasis he_W₀ he_orth_W₀ hq
  have hsum : ∑ i : Fin n, p.2 i • e i (cFromV p.1) = e_q.repr.symm p.2 := by
    rw [← e_q.sum_repr_symm p.2]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [localFrameBasis_apply he_W₀ he_orth_W₀ hq i]
  change (∑ i : Fin n, p.2 i • e i (cFromV p.1)) ∈ expDomain I M (cFromV p.1)
  rw [hsum]
  exact (hW₀_norm _ hq).subset_expDomain (by
    simpa only [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map] using hp.2)

omit [I.Boundaryless] [T2Space M] in
private lemma chartExpM_metricMatrix_eq {y₀ : M} {W₀ : Set M}
    (hW₀_src : W₀ ⊆ (extChartAt I y₀).source)
    {toV : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    {e : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x}
    {r₀ : ℝ} (hU_open : IsOpen ((toV '' (extChartAt I y₀ '' W₀)) ×ˢ
      Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) r₀))
    (hexpM_cd : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ×
        EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) I ∞
      (fun p ↦ riemannianExp I M ((extChartAt I y₀).symm (toV.symm p.1))
        (∑ i, p.2 i • e i ((extChartAt I y₀).symm (toV.symm p.1))))
      ((toV '' (extChartAt I y₀ '' W₀)) ×ˢ
        Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) r₀))
    {q : M} (hq : q ∈ W₀) (e_q : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I q))
    (he_q : ∀ i, e_q i = e i q) {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy : y ∈ Metric.ball 0 r₀) :
    let n := Module.finrank ℝ E
    let V := EuclideanSpace ℝ (Fin n)
    let cFromV : V → M := fun u ↦ (extChartAt I y₀).symm (toV.symm u)
    let expM : V × V → M := fun p ↦
      riemannianExp I M (cFromV p.1) (∑ i : Fin n, p.2 i • e i (cFromV p.1))
    Matrix.of (fun i j : Fin n ↦
      ⟪mfderiv 𝓘(ℝ, V × V) I expM (toV (extChartAt I y₀ q), y)
          (0, EuclideanSpace.single i (1 : ℝ)),
        mfderiv 𝓘(ℝ, V × V) I expM (toV (extChartAt I y₀ q), y)
          (0, EuclideanSpace.single j (1 : ℝ))⟫_ℝ) =
      normalMetricMatrix I M q e_q y := by
  let n := Module.finrank ℝ E
  let V := EuclideanSpace ℝ (Fin n)
  let c := extChartAt I y₀
  let cFromV : V → M := fun u ↦ c.symm (toV.symm u)
  let expM : V × V → M := fun p ↦
    riemannianExp I M (cFromV p.1) (∑ i : Fin n, p.2 i • e i (cFromV p.1))
  have hcFrom : cFromV (toV (c q)) = q := by
    simp only [cFromV, ContinuousLinearEquiv.symm_apply_apply]; exact c.left_inv (hW₀_src hq)
  have hslice : (expM ∘ fun z : V ↦ (toV (c q), z)) = normalMap I M q e_q := by
    funext z
    change riemannianExp I M (cFromV (toV (c q))) (∑ i : Fin n, z i • e i (cFromV (toV (c q)))) =
      riemannianExp I M q (∑ i : Fin n, z i • e_q i)
    rw [hcFrom]; exact congrArg (riemannianExp I M q)
      (Finset.sum_congr rfl fun i _ ↦ by rw [he_q i])
  have hpt_nhds : (toV (c q), y) ∈ (toV '' (c '' W₀)) ×ˢ Metric.ball (0 : V) r₀ :=
    ⟨⟨c q, ⟨q, hq, rfl⟩, rfl⟩, hy⟩
  have hexp_md : MDifferentiableAt 𝓘(ℝ, V × V) I expM (toV (c q), y) :=
    ((hexpM_cd _ hpt_nhds).contMDiffAt (hU_open.mem_nhds hpt_nhds)).mdifferentiableAt (by simp)
  have hι_fderiv := (hasFDerivAt_const (𝕜 := ℝ) (toV (c q)) y).prodMk (hasFDerivAt_id y)
  have hmf_eq : ∀ w : V,
      mfderiv 𝓘(ℝ, V × V) I expM (toV (c q), y) (0, w) =
        mfderiv 𝓘(ℝ, V) I (normalMap I M q e_q) y w := fun w ↦ by
    have hcomp := mfderiv_comp_apply y hexp_md hι_fderiv.differentiableAt.mdifferentiableAt w
    rw [hslice] at hcomp
    have hι_mf : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V × V) (fun z : V ↦ (toV (c q), z)) y w = (0, w) := by
      change (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V × V) (fun x : V ↦ (toV (c q), id x)) y) w = (0, w)
      rw [hι_fderiv.hasMFDerivAt.mfderiv]; rfl
    rw [hι_mf] at hcomp; exact hcomp.symm
  ext i j
  have hinner_eq : ∀ (p₁ p₂ : M) (hp : p₁ = p₂)
      (u₁ v₁ : TangentSpace I p₁) (u₂ v₂ : TangentSpace I p₂),
      HEq u₁ u₂ → HEq v₁ v₂ →
        @inner ℝ (TangentSpace I p₁) _ u₁ v₁ = @inner ℝ (TangentSpace I p₂) _ u₂ v₂ := by
    intro p₁ p₂ hp u₁ v₁ u₂ v₂ hu₁ hv₁; subst hp; rw [eq_of_heq hu₁, eq_of_heq hv₁]
  exact hinner_eq _ _ (congrFun hslice y) _ _ _ _
    (heq_of_eq (hmf_eq (EuclideanSpace.single i (1 : ℝ))))
    (heq_of_eq (hmf_eq (EuclideanSpace.single j (1 : ℝ))))

/-- Around every point `y₀` of a boundaryless smooth Riemannian manifold, there exist a smooth
local orthonormal frame `e` on an open chart neighborhood `W₀` of `y₀` and a uniform normal
radius `r₀ > 0` such that the normal-coordinate metric matrix, inverse metric matrix, and volume
density depend jointly `C^∞` on basepoint chart coordinates and normal coordinates. -/
theorem exists_local_orthonormalFrame_normalMetric_contDiffOn (y₀ : M) :
    let n := Module.finrank ℝ E
    let V := EuclideanSpace ℝ (Fin n)
    ∃ (toV : E ≃L[ℝ] V) (W₀ : Set M)
      (e : Fin n → (x : M) → TangentSpace I x) (r₀ : ℝ)
      (GMat GInv : V × V → Matrix (Fin n) (Fin n) ℝ) (GVol : V × V → ℝ),
      IsOpen W₀ ∧ y₀ ∈ W₀ ∧ W₀ ⊆ (extChartAt I y₀).source ∧
      IsLocalFrameOn I E ∞ e W₀ ∧ (∀ x ∈ W₀, Orthonormal ℝ (fun i ↦ e i x)) ∧
      0 < r₀ ∧ (∀ q ∈ W₀, IsNormalDomain I M q (Metric.ball 0 r₀)) ∧
      IsOpen (toV '' (extChartAt I y₀ '' W₀)) ∧
      (∀ i j : Fin n,
        ContDiffOn ℝ ∞ (fun p ↦ GMat p i j)
          ((toV '' (extChartAt I y₀ '' W₀)) ×ˢ Metric.ball 0 r₀)) ∧
      (∀ i j : Fin n,
        ContDiffOn ℝ ∞ (fun p ↦ GInv p i j)
          ((toV '' (extChartAt I y₀ '' W₀)) ×ˢ Metric.ball 0 r₀)) ∧
      ContDiffOn ℝ ∞ GVol ((toV '' (extChartAt I y₀ '' W₀)) ×ˢ Metric.ball 0 r₀) ∧
      ∀ (q : M) (_ : q ∈ W₀) (e_q : OrthonormalBasis (Fin n) ℝ (TangentSpace I q)),
        (∀ i : Fin n, e_q i = e i q) →
        ∀ y ∈ Metric.ball (0 : V) r₀,
          GMat (toV (extChartAt I y₀ q), y) = normalMetricMatrix I M q e_q y ∧
          GInv (toV (extChartAt I y₀ q), y) = normalInvMetricMatrix I M q e_q y ∧
          GVol (toV (extChartAt I y₀ q), y) = normalCoordVolDensity I M q e_q y := by
  let n := Module.finrank ℝ E
  let V := EuclideanSpace ℝ (Fin n)
  let toV : E ≃L[ℝ] V :=
    (LinearEquiv.ofFinrankEq E V (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm).toContinuousLinearEquiv
  obtain ⟨U_fr, hU_fr_open, hy₀_fr, e, he_frame, he_orth⟩ :=
    TauCeti.exists_isLocalFrameOn_orthonormal (I := I) (n := ∞) (F := E)
      (V := fun x : M ↦ TangentSpace I x) y₀
  obtain ⟨r₀, hr₀, W_unif, hW_unif_nhds, hW_unif_norm⟩ :=
    exists_mem_nhds_forall_isNormalDomain_ball (I := I) (M := M) y₀
  obtain ⟨W_u, hW_u_sub, hW_u_open, hy₀_u⟩ := mem_nhds_iff.1 hW_unif_nhds
  let c := extChartAt I y₀
  let W₀ : Set M := U_fr ∩ W_u ∩ c.source
  have hW₀_open : IsOpen W₀ :=
    (hU_fr_open.inter hW_u_open).inter (isOpen_extChartAt_source y₀)
  have hy₀_W₀ : y₀ ∈ W₀ := ⟨⟨hy₀_fr, hy₀_u⟩, mem_extChartAt_source y₀⟩
  have hW₀_src : W₀ ⊆ c.source := inter_subset_right
  have he_W₀ : IsLocalFrameOn I E ∞ e W₀ :=
    he_frame.mono (inter_subset_left.trans inter_subset_left)
  have he_orth_W₀ : ∀ x ∈ W₀, Orthonormal ℝ (fun i ↦ e i x) :=
    fun x hx ↦ he_orth x (inter_subset_left.trans inter_subset_left hx)
  have hW₀_norm : ∀ q ∈ W₀, IsNormalDomain I M q (Metric.ball 0 r₀) :=
    fun q hq ↦ (hW_unif_norm q (hW_u_sub (inter_subset_left.trans inter_subset_right hq))).1
  let U_coord : Set V := toV '' (c '' W₀)
  have hU_coord_open : IsOpen U_coord :=
    toV.toHomeomorph.isOpenMap _ (isOpen_chartImage_of_isOpen y₀ hW₀_open hW₀_src)
  let cFromV : V → M := fun u ↦ c.symm (toV.symm u)
  let expM : V × V → M := fun p ↦
    riemannianExp I M (cFromV p.1) (∑ i : Fin n, p.2 i • e i (cFromV p.1))
  have hexpM_cd := contMDiffOn_chartExpM (I := I) hW₀_src (toV := toV) he_W₀ he_orth_W₀ hW₀_norm
  let GMat : V × V → Matrix (Fin n) (Fin n) ℝ := fun p ↦ Matrix.of fun i j ↦
    ⟪mfderiv 𝓘(ℝ, V × V) I expM p (0, EuclideanSpace.single i (1 : ℝ)),
      mfderiv 𝓘(ℝ, V × V) I expM p (0, EuclideanSpace.single j (1 : ℝ))⟫_ℝ
  let GInv : V × V → Matrix (Fin n) (Fin n) ℝ := fun p ↦ (GMat p)⁻¹
  let GVol : V × V → ℝ := fun p ↦ Real.sqrt (GMat p).det
  have hGMat_entry_cd : ∀ i j : Fin n,
      ContDiffOn ℝ ∞ (fun p ↦ GMat p i j) (U_coord ×ˢ Metric.ball (0 : V) r₀) := fun i j ↦
    hexpM_cd.contDiffOn_inner_mfderiv (m := ∞) (by simp)
      (hU_coord_open.prod Metric.isOpen_ball)
      (0, EuclideanSpace.single i (1 : ℝ)) (0, EuclideanSpace.single j (1 : ℝ))
  have hGMat_eq_pt : ∀ (q : M) (hq : q ∈ W₀)
      (e_q : OrthonormalBasis (Fin n) ℝ (TangentSpace I q)),
      (∀ i : Fin n, e_q i = e i q) →
      ∀ y ∈ Metric.ball (0 : V) r₀,
        GMat (toV (c q), y) = normalMetricMatrix I M q e_q y :=
    fun q hq e_q he_q y hy ↦ chartExpM_metricMatrix_eq hW₀_src (toV := toV)
      (hU_coord_open.prod Metric.isOpen_ball) hexpM_cd hq e_q he_q hy
  have hGMat_det_pos : ∀ p ∈ U_coord ×ˢ Metric.ball (0 : V) r₀, 0 < (GMat p).det := by
    rintro ⟨u, y⟩ ⟨⟨z, ⟨q, hq, rfl⟩, rfl⟩, hy⟩
    rw [hGMat_eq_pt q hq (localFrameBasis he_W₀ he_orth_W₀ hq)
      (localFrameBasis_apply he_W₀ he_orth_W₀ hq) y hy]
    exact det_normalMetricMatrix_pos (hW₀_norm q hq) (localFrameBasis he_W₀ he_orth_W₀ hq) hy
  have hGInv_entry_cd : ∀ i j : Fin n,
      ContDiffOn ℝ ∞ (fun p ↦ GInv p i j) (U_coord ×ˢ Metric.ball (0 : V) r₀) := fun i j ↦
    contDiffOn_inv_entry_of_entries_general hGMat_entry_cd
      (fun p hp ↦ (hGMat_det_pos p hp).ne') i j
  have hGVol_cd : ContDiffOn ℝ ∞ GVol (U_coord ×ˢ Metric.ball (0 : V) r₀) := fun p hp ↦
    (Real.contDiffAt_sqrt (hGMat_det_pos p hp).ne').comp_contDiffWithinAt p
      (contDiffOn_det_of_entries_general hGMat_entry_cd p hp)
  refine ⟨toV, W₀, e, r₀, GMat, GInv, GVol, hW₀_open, hy₀_W₀, hW₀_src, he_W₀, he_orth_W₀,
    hr₀, hW₀_norm, hU_coord_open, hGMat_entry_cd, hGInv_entry_cd, hGVol_cd, ?_⟩
  intro q hq e_q he_q y hy
  have hM := hGMat_eq_pt q hq e_q he_q y hy
  exact ⟨hM, by change (GMat (toV (c q), y))⁻¹ = _; rw [hM]; rfl,
    by change Real.sqrt (GMat (toV (c q), y)).det = _; rw [hM]; rfl⟩

end LocalSmoothFamily

/-! ### 4. Basis-independent uniform `C^L` bounds on compact manifolds -/

section CompactUniformBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private lemma exists_local_normalCoordVolDensity_lower_bound {n : ℕ} {y₀ : M} {W₀ : Set M}
    {toV : E ≃L[ℝ] EuclideanSpace ℝ (Fin n)}
    {e_fr : Fin n → (x : M) → TangentSpace I x}
    (he_W₀ : IsLocalFrameOn I E ∞ e_fr W₀) (he_orth_W₀ : ∀ x ∈ W₀, Orthonormal ℝ (fun i ↦ e_fr i x))
    {r₀ : ℝ} (hW₀_norm : ∀ q ∈ W₀, IsNormalDomain I M q (Metric.ball 0 r₀))
    {GVol : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    (hGVol_cd : ContDiffOn ℝ ∞ GVol
      ((toV '' (extChartAt I y₀ '' W₀)) ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₀))
    (hGVol_eq : ∀ (q : M), q ∈ W₀ →
      ∀ (e_q : OrthonormalBasis (Fin n) ℝ (TangentSpace I q)), (∀ i : Fin n, e_q i = e_fr i q) →
      ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₀,
        GVol (toV (extChartAt I y₀ q), y) = normalCoordVolDensity I M q e_q y)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK_compact : IsCompact K)
    (hK_sub : K ⊆ toV '' (extChartAt I y₀ '' W₀)) {W : Set M}
    (hW_W₀ : W ⊆ W₀) (hW_K : ∀ q ∈ W, toV (extChartAt I y₀ q) ∈ K)
    {r' : ℝ} (hr'_pos : 0 < r') (hr'_lt : r' < r₀)
    (hu₀ : ∃ u₀ ∈ K, True) :
    ∃ c > 0, ∀ (q : M), q ∈ W →
      ∀ (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I q)),
      ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r',
        c ≤ normalCoordVolDensity I M q e y := by
  let V := EuclideanSpace ℝ (Fin n)
  let c := extChartAt I y₀
  have hB_sub : Metric.closedBall (0 : V) r' ⊆ Metric.ball (0 : V) r₀ :=
    Metric.closedBall_subset_ball hr'_lt
  have hGVol_cont : ContinuousOn GVol (K ×ˢ Metric.closedBall (0 : V) r') :=
    hGVol_cd.continuousOn.mono (Set.prod_mono hK_sub hB_sub)
  obtain ⟨u₀, hu₀K, -⟩ := hu₀
  have hne : (K ×ˢ Metric.closedBall (0 : V) r').Nonempty :=
    ⟨(u₀, 0), hu₀K, Metric.mem_closedBall_self hr'_pos.le⟩
  obtain ⟨p_min, hp_min_mem, hp_min_le⟩ :=
    (hK_compact.prod (isCompact_closedBall 0 r')).exists_isMinOn hne hGVol_cont
  have hmin_pos : 0 < GVol p_min := by
    rcases hK_sub hp_min_mem.1 with ⟨z, ⟨q, hq, rfl⟩, hu_eq⟩
    have hpm : p_min = (toV (c q), p_min.2) := Prod.ext hu_eq.symm rfl
    rw [hpm, hGVol_eq q hq (localFrameBasis he_W₀ he_orth_W₀ hq)
      (localFrameBasis_apply he_W₀ he_orth_W₀ hq) p_min.2 (hB_sub hp_min_mem.2)]
    exact normalCoordVolDensity_pos (hW₀_norm q hq)
      (localFrameBasis he_W₀ he_orth_W₀ hq) (hB_sub hp_min_mem.2)
  refine ⟨GVol p_min, hmin_pos, fun q hq e y hy ↦ ?_⟩
  let e_ref := localFrameBasis he_W₀ he_orth_W₀ (hW_W₀ hq)
  let y' : V := e_ref.repr (e.repr.symm y)
  have hy' : y' ∈ Metric.closedBall (0 : V) r' := by
    simpa only [Metric.mem_closedBall, dist_zero_right, y', LinearIsometryEquiv.norm_map] using hy
  rw [normalCoordVolDensity_changeBasis q e e_ref y,
    ← hGVol_eq q (hW_W₀ hq) e_ref (localFrameBasis_apply he_W₀ he_orth_W₀ (hW_W₀ hq))
      y' (hB_sub hy')]
  exact hp_min_le ⟨hW_K q hq, hy'⟩

/-- Local precompact patch bounds around a single point `y₀ : M`. -/
private lemma exists_precompact_local_normalGeometry_bounds (y₀ : M) :
    let n := Module.finrank ℝ E
    let V := EuclideanSpace ℝ (Fin n)
    ∃ (W : Set M) (r₀ : ℝ),
      IsOpen W ∧ y₀ ∈ W ∧ 0 < r₀ ∧
      (∀ q ∈ W, IsNormalDomain I M q (Metric.ball 0 r₀)) ∧
      (∀ r' : ℝ, 0 < r' → r' < r₀ →
        (∃ c > 0, ∀ (q : M), q ∈ W →
          ∀ (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I q)),
          ∀ y ∈ Metric.closedBall (0 : V) r', c ≤ normalCoordVolDensity I M q e y) ∧
        ∀ L : ℕ, ∃ C > 0, ∀ (q : M), q ∈ W →
          ∀ (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I q)),
          ∀ y ∈ Metric.closedBall (0 : V) r', ∀ l ≤ L,
            (∀ i j : Fin n,
              ‖iteratedFDeriv ℝ l (fun z ↦ normalMetricMatrix I M q e z i j) y‖ ≤ C) ∧
            (∀ i j : Fin n,
              ‖iteratedFDeriv ℝ l (fun z ↦ normalInvMetricMatrix I M q e z i j) y‖ ≤ C) ∧
            ‖iteratedFDeriv ℝ l (normalCoordVolDensity I M q e) y‖ ≤ C) := by
  let n := Module.finrank ℝ E
  let V := EuclideanSpace ℝ (Fin n)
  obtain ⟨toV, W₀, e_fr, r₀, GMat, GInv, GVol, hW₀_open, hy₀_W₀, hW₀_src, he_W₀, he_orth_W₀,
    hr₀, hW₀_norm, hU_open, hGMat_entry_cd, hGInv_entry_cd, hGVol_cd, hG_eq⟩ :=
    exists_local_orthonormalFrame_normalMetric_contDiffOn (I := I) (M := M) y₀
  let c := extChartAt I y₀
  let U_coord : Set V := toV '' (c '' W₀)
  let u₀ : V := toV (c y₀)
  have hu₀ : u₀ ∈ U_coord := ⟨c y₀, ⟨y₀, hy₀_W₀, rfl⟩, rfl⟩
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.1 hU_open u₀ hu₀
  let K : Set V := Metric.closedBall u₀ (δ / 2)
  have hK_compact : IsCompact K := isCompact_closedBall u₀ (δ / 2)
  have hK_sub : K ⊆ U_coord :=
    (Metric.closedBall_subset_ball (half_lt_self hδ_pos)).trans hδ_sub
  let W : Set M := W₀ ∩ (fun q ↦ toV (c q)) ⁻¹' Metric.ball u₀ (δ / 2)
  have hW_open : IsOpen W := by
    have hcont : ContinuousOn (fun q ↦ toV (c q)) W₀ :=
      toV.continuous.comp_continuousOn ((continuousOn_extChartAt y₀).mono hW₀_src)
    exact hcont.isOpen_inter_preimage hW₀_open Metric.isOpen_ball
  have hy₀_W : y₀ ∈ W := ⟨hy₀_W₀, Metric.mem_ball_self (half_pos hδ_pos)⟩
  have hW_K : ∀ q ∈ W, toV (c q) ∈ K := fun q hq ↦ Metric.ball_subset_closedBall hq.2
  refine ⟨W, r₀, hW_open, hy₀_W, hr₀, fun q hq ↦ hW₀_norm q hq.1, fun r' hr'_pos hr'_lt ↦ ?_⟩
  have hB_sub : Metric.closedBall (0 : V) r' ⊆ Metric.ball (0 : V) r₀ :=
    Metric.closedBall_subset_ball hr'_lt
  have hB_compact : IsCompact (Metric.closedBall (0 : V) r') := isCompact_closedBall 0 r'
  constructor
  · exact exists_local_normalCoordVolDensity_lower_bound I M he_W₀ he_orth_W₀ hW₀_norm hGVol_cd
      (fun q hq e_q he_q y hy ↦ (hG_eq q hq e_q he_q y hy).2.2) hK_compact hK_sub
      (W := W) (fun _ h ↦ h.1) hW_K hr'_pos hr'_lt
      ⟨u₀, Metric.mem_closedBall_self (half_pos hδ_pos).le, trivial⟩
  · intro L
    choose CM hCM_nonneg hCM using fun (i j : Fin n) (l : ℕ) ↦
      exists_compact_slice_iteratedFDeriv_bound hU_open Metric.isOpen_ball (hGMat_entry_cd i j)
        hK_compact hK_sub hB_compact hB_sub l
    choose CI hCI_nonneg hCI using fun (i j : Fin n) (l : ℕ) ↦
      exists_compact_slice_iteratedFDeriv_bound hU_open Metric.isOpen_ball (hGInv_entry_cd i j)
        hK_compact hK_sub hB_compact hB_sub l
    choose CV hCV_nonneg hCV using fun (l : ℕ) ↦
      exists_compact_slice_iteratedFDeriv_bound hU_open Metric.isOpen_ball hGVol_cd
        hK_compact hK_sub hB_compact hB_sub l
    let C : ℝ := 1 + ∑ l ∈ Finset.range (L + 1),
      (CV l + ∑ a : Fin n, ∑ b : Fin n, (CM a b l + CI a b l))
    have hC_pos : 0 < C := by
      have hsum_nonneg : 0 ≤ ∑ l ∈ Finset.range (L + 1),
          (CV l + ∑ a : Fin n, ∑ b : Fin n, (CM a b l + CI a b l)) :=
        Finset.sum_nonneg fun l _ ↦ add_nonneg (hCV_nonneg l)
          (Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦
            add_nonneg (hCM_nonneg a b l) (hCI_nonneg a b l))
      linarith
    refine ⟨C, hC_pos, fun q hq e y hy l hl ↦ ?_⟩
    let e_ref := localFrameBasis he_W₀ he_orth_W₀ hq.1
    let y' : V := e_ref.repr (e.repr.symm y)
    have hy' : y' ∈ Metric.closedBall (0 : V) r' := by
      simpa only [Metric.mem_closedBall, dist_zero_right, y', LinearIsometryEquiv.norm_map] using hy
    have hy'_ball : y' ∈ Metric.ball (0 : V) r₀ := hB_sub hy'
    have hterm_le : CV l + ∑ a : Fin n, ∑ b : Fin n, (CM a b l + CI a b l) ≤ C := by
      have hle := Finset.single_le_sum
        (f := fun k ↦ CV k + ∑ a : Fin n, ∑ b : Fin n, (CM a b k + CI a b k))
        (fun k _ ↦ add_nonneg (hCV_nonneg k)
          (Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦
            add_nonneg (hCM_nonneg a b k) (hCI_nonneg a b k)))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))
      linarith
    have hM_ref : ∀ a b : Fin n,
        ‖iteratedFDeriv ℝ l (fun z ↦ normalMetricMatrix I M q e_ref z a b) y'‖ ≤ CM a b l := by
      intro a b
      have hev : (fun z ↦ normalMetricMatrix I M q e_ref z a b) =ᶠ[𝓝 y']
          fun z ↦ GMat (toV (c q), z) a b := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hy'_ball] with z hz
        exact congrFun (congrFun ((hG_eq q hq.1 e_ref
          (localFrameBasis_apply he_W₀ he_orth_W₀ hq.1) z hz).1).symm a) b
      rw [(hev.iteratedFDeriv ℝ l).eq_of_nhds]
      exact hCM a b l (toV (c q)) (hW_K q hq) y' hy'
    have hI_ref : ∀ a b : Fin n,
        ‖iteratedFDeriv ℝ l (fun z ↦ normalInvMetricMatrix I M q e_ref z a b) y'‖ ≤ CI a b l := by
      intro a b
      have hev : (fun z ↦ normalInvMetricMatrix I M q e_ref z a b) =ᶠ[𝓝 y']
          fun z ↦ GInv (toV (c q), z) a b := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hy'_ball] with z hz
        exact congrFun (congrFun ((hG_eq q hq.1 e_ref
          (localFrameBasis_apply he_W₀ he_orth_W₀ hq.1) z hz).2.1).symm a) b
      rw [(hev.iteratedFDeriv ℝ l).eq_of_nhds]
      exact hCI a b l (toV (c q)) (hW_K q hq) y' hy'
    have hV_ref : ‖iteratedFDeriv ℝ l (normalCoordVolDensity I M q e_ref) y'‖ ≤ CV l := by
      have hev : normalCoordVolDensity I M q e_ref =ᶠ[𝓝 y'] fun z ↦ GVol (toV (c q), z) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hy'_ball] with z hz
        exact (hG_eq q hq.1 e_ref
          (localFrameBasis_apply he_W₀ he_orth_W₀ hq.1) z hz).2.2.symm
      rw [(hev.iteratedFDeriv ℝ l).eq_of_nhds]
      exact hCV l (toV (c q)) (hW_K q hq) y' hy'
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, ?_⟩
    · refine (norm_iteratedFDeriv_normalMetricMatrix_entry_changeBasis_le
        (hW₀_norm q hq.1) e e_ref (hB_sub hy) i j l).trans ?_
      exact (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hM_ref a b).trans
        ((Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
          le_add_of_nonneg_right (hCI_nonneg a b l)).trans
          ((le_add_of_nonneg_left (hCV_nonneg l)).trans hterm_le))
    · refine (norm_iteratedFDeriv_normalInvMetricMatrix_entry_changeBasis_le
        (hW₀_norm q hq.1) e e_ref (hB_sub hy) i j l).trans ?_
      exact (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hI_ref a b).trans
        ((Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
          le_add_of_nonneg_left (hCM_nonneg a b l)).trans
          ((le_add_of_nonneg_left (hCV_nonneg l)).trans hterm_le))
    · rw [norm_iteratedFDeriv_normalCoordVolDensity_changeBasis q e e_ref y l]
      have hsum_nn : 0 ≤ ∑ a : Fin n, ∑ b : Fin n, (CM a b l + CI a b l) :=
        Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦
          add_nonneg (hCM_nonneg a b l) (hCI_nonneg a b l)
      exact hV_ref.trans ((le_add_of_nonneg_right hsum_nn).trans hterm_le)

variable [CompactSpace M]

/-- **Master uniform `C^L` normal-geometry bounds on compact manifolds**: on a compact
boundaryless smooth Riemannian manifold `(M, g)`, there exist a single uniform normal radius
`r > 0` and a uniform positive lower bound `c > 0` for `normalCoordVolDensity` on
`Metric.closedBall 0 (r / 2)` such that for every derivative order `L : ℕ`, there is a constant
`C > 0` independent of basepoint `x₀ : M` and orthonormal basis `e` bounding all iterated Fréchet
derivatives of order `l ≤ L` of `normalMetricMatrix`, `normalInvMetricMatrix`, and
`normalCoordVolDensity` on `Metric.closedBall 0 (r / 2)`. -/
theorem exists_uniform_normalGeometry_bounds :
    let n := Module.finrank ℝ E
    let V := EuclideanSpace ℝ (Fin n)
    ∃ r > 0, (∀ x₀ : M, IsNormalDomain I M x₀ (Metric.ball 0 r)) ∧
      (∃ c > 0, ∀ (x₀ : M) (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀))
        (y : V), y ∈ Metric.closedBall (0 : V) (r / 2) →
        c ≤ normalCoordVolDensity I M x₀ e y) ∧
      ∀ L : ℕ, ∃ C > 0, ∀ (x₀ : M) (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀))
        (y : V), y ∈ Metric.closedBall (0 : V) (r / 2) → ∀ l ≤ L,
        (∀ i j : Fin n,
          ‖iteratedFDeriv ℝ l (fun z ↦ normalMetricMatrix I M x₀ e z i j) y‖ ≤ C) ∧
        (∀ i j : Fin n,
          ‖iteratedFDeriv ℝ l (fun z ↦ normalInvMetricMatrix I M x₀ e z i j) y‖ ≤ C) ∧
        ‖iteratedFDeriv ℝ l (normalCoordVolDensity I M x₀ e) y‖ ≤ C := by
  let n := Module.finrank ℝ E
  let V := EuclideanSpace ℝ (Fin n)
  choose W r₀ hW_open hy_W hr₀ hW_norm hW_bnds using
    exists_precompact_local_normalGeometry_bounds (I := I) (M := M)
  obtain ⟨t, ht_cov⟩ := isCompact_univ.elim_finite_subcover W hW_open fun x _ ↦
    Set.mem_iUnion.mpr ⟨x, hy_W x⟩
  rcases t.eq_empty_or_nonempty with rfl | ht
  · refine ⟨1, one_pos, fun x₀ ↦ by simpa using ht_cov (Set.mem_univ x₀),
      ⟨1, one_pos, fun x₀ ↦ by simpa using ht_cov (Set.mem_univ x₀)⟩,
      fun _ ↦ ⟨1, one_pos, fun x₀ ↦ by simpa using ht_cov (Set.mem_univ x₀)⟩⟩
  let r : ℝ := t.inf' ht r₀
  have hr_pos : 0 < r := (Finset.lt_inf'_iff ht).2 fun p _ ↦ hr₀ p
  have hr_le : ∀ p ∈ t, r ≤ r₀ p := fun p hp ↦ Finset.inf'_le r₀ hp
  have hr_half_pos : 0 < r / 2 := half_pos hr_pos
  have hr_half_lt : ∀ p ∈ t, r / 2 < r₀ p := fun p hp ↦ (half_lt_self hr_pos).trans_le (hr_le p hp)
  have hnorm_all : ∀ x₀ : M, IsNormalDomain I M x₀ (Metric.ball 0 r) := by
    intro x₀
    obtain ⟨p, hp, hx₀p⟩ := Set.mem_iUnion₂.1 (ht_cov (Set.mem_univ x₀))
    exact (hW_norm p x₀ hx₀p).ball (Metric.ball_subset_ball (hr_le p hp)) hr_pos
  have hlow_all : ∃ c > 0, ∀ (x₀ : M) (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀))
      (y : V), y ∈ Metric.closedBall (0 : V) (r / 2) → c ≤ normalCoordVolDensity I M x₀ e y := by
    choose c_loc hc_pos hc_le using fun (p : t) ↦
      (hW_bnds p.1 (r / 2) hr_half_pos (hr_half_lt p.1 p.2)).1
    let c : ℝ := t.attach.inf' (Finset.attach_nonempty_iff.mpr ht) c_loc
    have hc : 0 < c := (Finset.lt_inf'_iff _).2 fun p _ ↦ hc_pos p
    refine ⟨c, hc, fun x₀ e y hy ↦ ?_⟩
    obtain ⟨p, hp, hx₀p⟩ := Set.mem_iUnion₂.1 (ht_cov (Set.mem_univ x₀))
    exact (Finset.inf'_le c_loc (Finset.mem_attach t ⟨p, hp⟩)).trans
      (hc_le ⟨p, hp⟩ x₀ hx₀p e y hy)
  refine ⟨r, hr_pos, hnorm_all, hlow_all, fun L ↦ ?_⟩
  choose C_loc hC_pos hC_le using fun (p : t) ↦
    (hW_bnds p.1 (r / 2) hr_half_pos (hr_half_lt p.1 p.2)).2 L
  let C : ℝ := t.attach.sup' (Finset.attach_nonempty_iff.mpr ht) C_loc
  have hC : 0 < C := by
    obtain ⟨p, hp⟩ := ht
    exact (hC_pos ⟨p, hp⟩).trans_le (Finset.le_sup' C_loc (Finset.mem_attach t ⟨p, hp⟩))
  refine ⟨C, hC, fun x₀ e y hy l hl ↦ ?_⟩
  obtain ⟨p, hp, hx₀p⟩ := Set.mem_iUnion₂.1 (ht_cov (Set.mem_univ x₀))
  have hle_C : C_loc ⟨p, hp⟩ ≤ C := Finset.le_sup' C_loc (Finset.mem_attach t ⟨p, hp⟩)
  obtain ⟨hM, hI, hV⟩ := hC_le ⟨p, hp⟩ x₀ hx₀p e y hy l hl
  exact ⟨fun i j ↦ (hM i j).trans hle_C, fun i j ↦ (hI i j).trans hle_C, hV.trans hle_C⟩

/-- **Uniform `C^L` bounds on the normal-coordinate metric matrix**: on a compact boundaryless
smooth Riemannian manifold, there is a uniform normal radius `r > 0` such that all iterated
Fréchet derivatives of `normalMetricMatrix` of order `l ≤ L` are uniformly bounded on
`Metric.closedBall 0 (r / 2)`, independently of basepoint `x₀` and orthonormal basis `e`. -/
theorem exists_uniform_normalMetricMatrix_iteratedFDeriv_bound :
    ∃ r > 0, (∀ x₀ : M, IsNormalDomain I M x₀ (Metric.ball 0 r)) ∧
      ∀ L : ℕ, ∃ C : ℝ, 0 < C ∧
        ∀ (x₀ : M) (e : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x₀))
          (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))),
          y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (r / 2) →
          ∀ (i j : Fin (Module.finrank ℝ E)), ∀ l ≤ L,
          ‖iteratedFDeriv ℝ l (fun z ↦ normalMetricMatrix I M x₀ e z i j) y‖ ≤ C := by
  obtain ⟨r, hr, hnorm, -, hderiv⟩ := exists_uniform_normalGeometry_bounds I M
  refine ⟨r, hr, hnorm, fun L ↦ ?_⟩
  obtain ⟨C, hC, hbd⟩ := hderiv L
  exact ⟨C, hC, fun x₀ e y hy i j l hl ↦ (hbd x₀ e y hy l hl).1 i j⟩

/-- **Uniform `C^L` bounds on the normal-coordinate inverse metric matrix**: on a compact
boundaryless smooth Riemannian manifold, there is a uniform normal radius `r > 0` such that all
iterated Fréchet derivatives of `normalInvMetricMatrix` of order `l ≤ L` are uniformly bounded on
`Metric.closedBall 0 (r / 2)`, independently of basepoint `x₀` and orthonormal basis `e`. -/
theorem exists_uniform_normalInvMetricMatrix_iteratedFDeriv_bound :
    ∃ r > 0, (∀ x₀ : M, IsNormalDomain I M x₀ (Metric.ball 0 r)) ∧
      ∀ L : ℕ, ∃ C : ℝ, 0 < C ∧
        ∀ (x₀ : M) (e : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x₀))
          (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))),
          y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (r / 2) →
          ∀ (i j : Fin (Module.finrank ℝ E)), ∀ l ≤ L,
          ‖iteratedFDeriv ℝ l (fun z ↦ normalInvMetricMatrix I M x₀ e z i j) y‖ ≤ C := by
  obtain ⟨r, hr, hnorm, -, hderiv⟩ := exists_uniform_normalGeometry_bounds I M
  refine ⟨r, hr, hnorm, fun L ↦ ?_⟩
  obtain ⟨C, hC, hbd⟩ := hderiv L
  exact ⟨C, hC, fun x₀ e y hy i j l hl ↦ (hbd x₀ e y hy l hl).2.1 i j⟩

/-- **Uniform `C^L` bounds on the normal-coordinate volume density**: on a compact boundaryless
smooth Riemannian manifold, there is a uniform normal radius `r > 0` such that all iterated
Fréchet derivatives of `normalCoordVolDensity` of order `l ≤ L` are uniformly bounded on
`Metric.closedBall 0 (r / 2)`, independently of basepoint `x₀` and orthonormal basis `e`. -/
theorem exists_uniform_normalCoordVolDensity_iteratedFDeriv_bound :
    ∃ r > 0, (∀ x₀ : M, IsNormalDomain I M x₀ (Metric.ball 0 r)) ∧
      ∀ L : ℕ, ∃ C : ℝ, 0 < C ∧
        ∀ (x₀ : M) (e : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x₀))
          (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))),
          y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (r / 2) →
          ∀ l ≤ L,
          ‖iteratedFDeriv ℝ l (normalCoordVolDensity I M x₀ e) y‖ ≤ C := by
  obtain ⟨r, hr, hnorm, -, hderiv⟩ := exists_uniform_normalGeometry_bounds I M
  refine ⟨r, hr, hnorm, fun L ↦ ?_⟩
  obtain ⟨C, hC, hbd⟩ := hderiv L
  exact ⟨C, hC, fun x₀ e y hy l hl ↦ (hbd x₀ e y hy l hl).2.2⟩

/-- Bundled uniform normal-coordinate inverse-metric theorem on a compact boundaryless smooth
Riemannian manifold, combining uniform normal domains, canonical 0-jet (`g⁻¹(0) = 1`), vanishing
1-jet (`dg⁻¹(0) = 0`), and basis-independent uniform `C^L` derivative bounds. -/
theorem normalInvMetricMatrix_uniform_bounds :
    ∃ r > 0,
      (∀ x₀ : M, IsNormalDomain I M x₀ (Metric.ball 0 r) ∧
        ∀ (e : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x₀)),
          normalInvMetricMatrix I M x₀ e 0 = 1 ∧
          fderiv ℝ (normalInvMetricMatrix I M x₀ e) 0 = 0) ∧
      ∀ L : ℕ, ∃ C : ℝ, 0 < C ∧
        ∀ (x₀ : M) (e : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x₀))
          (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))),
          y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (r / 2) →
          ∀ (i j : Fin (Module.finrank ℝ E)), ∀ l ≤ L,
          ‖iteratedFDeriv ℝ l (fun z ↦ normalInvMetricMatrix I M x₀ e z i j) y‖ ≤ C := by
  obtain ⟨r, hr, hnorm, hderiv⟩ :=
    exists_uniform_normalInvMetricMatrix_iteratedFDeriv_bound I M
  exact ⟨r, hr, fun x₀ ↦ ⟨hnorm x₀, fun e ↦
    ⟨normalInvMetricMatrix_zero x₀ e, fderiv_normalInvMetricMatrix_zero x₀ e⟩⟩, hderiv⟩

/-- Bundled uniform normal-coordinate volume-density theorem on a compact boundaryless smooth
Riemannian manifold, combining uniform normal domains, canonical 0-jet (`J(0) = 1`), vanishing
1-jet (`dJ(0) = 0`), a uniform positive lower bound on `Metric.closedBall 0 (r / 2)`, and
basis-independent uniform `C^L` derivative bounds. -/
theorem normalCoordVolDensity_uniform_bounds :
    ∃ r > 0,
      (∀ x₀ : M, IsNormalDomain I M x₀ (Metric.ball 0 r) ∧
        ∀ (e : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x₀)),
          normalCoordVolDensity I M x₀ e 0 = 1 ∧
          fderiv ℝ (normalCoordVolDensity I M x₀ e) 0 = 0) ∧
      (∃ c > 0, ∀ (x₀ : M)
        (e : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x₀))
        (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))),
        y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (r / 2) →
        c ≤ normalCoordVolDensity I M x₀ e y) ∧
      ∀ L : ℕ, ∃ C : ℝ, 0 < C ∧
        ∀ (x₀ : M) (e : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x₀))
          (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))),
          y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (r / 2) →
          ∀ l ≤ L,
          ‖iteratedFDeriv ℝ l (normalCoordVolDensity I M x₀ e) y‖ ≤ C := by
  obtain ⟨r, hr, hnorm, hlow, hderiv⟩ := exists_uniform_normalGeometry_bounds I M
  refine ⟨r, hr, fun x₀ ↦ ⟨hnorm x₀, fun e ↦
    ⟨normalCoordVolDensity_zero x₀ e, fderiv_normalCoordVolDensity_zero x₀ e⟩⟩, hlow, fun L ↦ ?_⟩
  obtain ⟨C, hC, hbd⟩ := hderiv L
  exact ⟨C, hC, fun x₀ e y hy l hl ↦ (hbd x₀ e y hy l hl).2.2⟩

end CompactUniformBounds

/-! ### 5. Non-vacuity witness on the round 2-sphere -/

section SphereWitness

/-- Non-vacuity witness instantiating the compact-manifold uniform normal-coordinate inverse-metric
and volume-density `C^L` bounds on the nontrivial compact boundaryless round 2-sphere
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`. -/
theorem uniformBounds_sphere_fin2_witness :
    let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
      ⟨by rw [finrank_euclideanSpace_fin]⟩
    let _ : IsManifold (𝓡 2) ∞ S := IsManifold.of_le (n := ω) (by simp)
    let _ : IsContMDiffRiemannianBundle (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
        (fun x : S ↦ TangentSpace (𝓡 2) x) :=
      IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
    Nontrivial S ∧
      ∃ r > 0, (∀ x₀ : S, IsNormalDomain (𝓡 2) S x₀ (Metric.ball 0 r)) ∧
        ∀ L : ℕ, ∃ C : ℝ, 0 < C ∧
          ∀ (x₀ : S) (e : OrthonormalBasis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ
              (TangentSpace (𝓡 2) x₀))
            (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))))),
            y ∈ Metric.closedBall
              (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))))) (r / 2) →
            ∀ l ≤ L,
            (∀ i j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))),
              ‖iteratedFDeriv ℝ l (fun z ↦ normalInvMetricMatrix (𝓡 2) S x₀ e z i j) y‖ ≤ C) ∧
            ‖iteratedFDeriv ℝ l (normalCoordVolDensity (𝓡 2) S x₀ e) y‖ ≤ C := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨by rw [finrank_euclideanSpace_fin]⟩
  let _ : IsManifold (𝓡 2) ∞ S := IsManifold.of_le (n := ω) (by simp)
  let _ : IsContMDiffRiemannianBundle (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : S ↦ TangentSpace (𝓡 2) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  have hnt : Nontrivial S := by
    let p₁ : S := ⟨EuclideanSpace.single 0 (1 : ℝ),
      mem_sphere_zero_iff_norm.mpr (by simp)⟩
    let p₂ : S := ⟨EuclideanSpace.single 1 (1 : ℝ),
      mem_sphere_zero_iff_norm.mpr (by simp)⟩
    refine ⟨⟨p₁, p₂, fun h ↦ ?_⟩⟩
    have h0 := congrArg (fun x : S ↦ x.1.ofLp 0) h
    norm_num [p₁, p₂] at h0
  obtain ⟨r, hr, hnorm, -, hderiv⟩ := exists_uniform_normalGeometry_bounds (𝓡 2) S
  refine ⟨hnt, r, hr, hnorm, fun L ↦ ?_⟩
  obtain ⟨C, hC, hbd⟩ := hderiv L
  exact ⟨C, hC, fun x₀ e y hy l hl ↦ ⟨(hbd x₀ e y hy l hl).2.1, (hbd x₀ e y hy l hl).2.2⟩⟩

end SphereWitness

end TauCeti

end
