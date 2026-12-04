/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.IntermediateRicci

import Mathlib.Data.Finset.Powerset
import Mathlib.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt

/-!
# Positive Intermediate Ricci Curvature and Curvature Diagonalization

Subspace intermediate Ricci trace `CovariantDerivative.intermediateRicci`, pointwise,
subspace-restricted, and global strict positivity (`Ric_k > 0`), orthonormal frame
characterizations, monotonicity in `k`, endpoint equivalences (`K > 0` for `k = 1`, `Ric > 0` for
`k = n - 1`), local and global Riemannian isometry invariance, openness of the `Ric_k > 0` locus on
smooth Riemannian manifolds, a diagonal-curvature criterion, and examples on round spheres and
flat Euclidean space.

## Main declarations

* `CovariantDerivative.intermediateRicci` (`intermediateRicci_def`,
  `intermediateRicci_eq_sum_inner`, `intermediateRicci_eq_sum_sectionalCurvature`,
  `intermediateRicci_top_eq_ricciTensor`, `intermediateRicci_span_pair_eq_sectionalCurvature`,
  `intermediateRicci_sub_eq_sum_sectionalCurvature`): trace of the projected Jacobi operator on a
  tangent subspace.
* `CovariantDerivative.HasPosIntermediateRicciOnSubspaceAt`,
  `CovariantDerivative.HasPosIntermediateRicciAt`, `CovariantDerivative.HasPosIntermediateRicci`:
  subspace-restricted, pointwise, and global strict `k`-intermediate Ricci positivity (`Ric_k > 0`).
* `CovariantDerivative.hasPosIntermediateRicciOnSubspaceAt_iff_orthonormal`,
  `CovariantDerivative.hasPosIntermediateRicciAt_iff_orthonormal`,
  `CovariantDerivative.HasPosIntermediateRicciOnSubspaceAt.mono`,
  `CovariantDerivative.HasPosIntermediateRicciAt.mono`,
  `CovariantDerivative.HasPosIntermediateRicci.mono`,
  `CovariantDerivative.HasPosIntermediateRicciAt.hasNonnegIntermediateRicciAt`,
  `CovariantDerivative.HasPosIntermediateRicci.hasNonnegIntermediateRicci`: frame
  characterizations, monotonicity, and nonnegativity implications.
* `CovariantDerivative.hasPosIntermediateRicciAt_one_iff`,
  `CovariantDerivative.hasPosIntermediateRicciAt_finrank_sub_one_iff`,
  `CovariantDerivative.HasPosIntermediateRicciAt.ricciTensor_pos`: endpoint equivalences and Ricci
  positivity.
* `CovariantDerivative.hasPosIntermediateRicciOnSubspaceAt_map_of_isLocalRiemannianIsometry`,
  `CovariantDerivative.hasPosIntermediateRicciAt_iff_of_isLocalRiemannianIsometry`,
  `CovariantDerivative.hasPosIntermediateRicci_iff_of_riemannianIsometry`: local and global
  isometry transfer and invariance.
* `CovariantDerivative.isOpen_setOf_hasPosIntermediateRicciAt`: openness of `{x | Ric_k(x) > 0}`.
* `CovariantDerivative.hasPosIntermediateRicciOnSubspaceAt_of_diagonal_curvature`:
  diagonal-curvature criterion for positive `k`-intermediate Ricci curvature on a subspace.
* `CovariantDerivative.hasPosIntermediateRicci_sphere`,
  `CovariantDerivative.not_hasPosIntermediateRicci_euclideanSpace`: positivity on round spheres
  and failure on flat Euclidean space.
-/

public noncomputable section

open Bundle CovariantDerivative Function Manifold Metric Module Set
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

namespace CovariantDerivative

private theorem orthonormal_pair {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {u v : V} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 0) : Orthonormal ℝ ![u, v] := by
  have hvu : ⟪v, u⟫_ℝ = 0 := by rw [real_inner_comm, huv]
  exact orthonormal_iff_ite.mpr fun a b ↦ by fin_cases a <;> fin_cases b <;> simp [hu, hv, huv, hvu]

private theorem orthonormal_fin_cons {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {k : ℕ} {u : V} {e : Fin k → V} (hu : ‖u‖ = 1) (he : Orthonormal ℝ e)
    (hue : ∀ i, ⟪u, e i⟫_ℝ = 0) : Orthonormal ℝ (Fin.cons u e) :=
  orthonormal_iff_ite.mpr <| Fin.cases
    (Fin.cases (by simp [hu]) fun j ↦ by simp [hue j, (Fin.succ_ne_zero j).symm]) fun i ↦
    Fin.cases (by simp [real_inner_comm, hue i, Fin.succ_ne_zero i]) fun j ↦
      by simp [(orthonormal_iff_ite.mp he) i j, Fin.succ_inj]

private theorem range_fin_cons {α : Type*} {k : ℕ} (u : α) (e : Fin k → α) :
    Set.range (Fin.cons (α := fun _ ↦ α) u e) = {u} ∪ Set.range e := by
  ext y; simp only [Set.mem_range, Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ,
    Set.mem_union, Set.mem_singleton_iff]; tauto

private def orthonormalBasisOfSpanCons {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {K : Submodule ℝ V} {u : V} (hu : ‖u‖ = 1) (huK : u ∈ K)
    {k : ℕ} {e : Fin k → V} (he : Orthonormal ℝ e) (heK : ∀ i, e i ∈ K)
    (hue : ∀ i, ⟪u, e i⟫_ℝ = 0) (hspan : Submodule.span ℝ ({u} ∪ Set.range e) = K) :
    OrthonormalBasis (Fin (k + 1)) ℝ K :=
  let f : Fin (k + 1) → K := Fin.cons ⟨u, huK⟩ (fun i ↦ ⟨e i, heK i⟩)
  have hf : Orthonormal ℝ f := orthonormal_fin_cons (V := K) (show ‖(⟨u, huK⟩ : K)‖ = 1 from hu)
    (orthonormal_iff_ite.mpr fun i j ↦ by
      simpa [Submodule.coe_inner] using orthonormal_iff_ite.mp he i j)
    (fun i ↦ by simpa [Submodule.coe_inner] using hue i)
  OrthonormalBasis.mk hf <| by
    rintro ⟨y, hy⟩ -
    have hy' : y ∈ Submodule.span ℝ ({u} ∪ Set.range e) := hspan.symm ▸ hy
    rw [← range_fin_cons, Submodule.mem_span_range_iff_exists_fun] at hy'
    obtain ⟨c, rfl⟩ := hy'
    rw [Submodule.mem_span_range_iff_exists_fun]
    exact ⟨c, Subtype.ext <| by
      simp only [Submodule.coe_sum, SetLike.val_smul]
      exact Finset.sum_congr rfl fun j _ ↦ by cases j using Fin.cases <;> simp [f]⟩

private theorem coe_orthonormalBasisOfSpanCons {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {K : Submodule ℝ V} {u : V} (hu : ‖u‖ = 1) (huK : u ∈ K)
    {k : ℕ} {e : Fin k → V} (he : Orthonormal ℝ e) (heK : ∀ i, e i ∈ K)
    (hue : ∀ i, ⟪u, e i⟫_ℝ = 0) (hspan : Submodule.span ℝ ({u} ∪ Set.range e) = K)
    (j : Fin (k + 1)) :
    ((orthonormalBasisOfSpanCons hu huK he heK hue hspan j : K) : V) =
      (Fin.cons (α := fun _ ↦ V) u e) j := by
  dsimp only [orthonormalBasisOfSpanCons]; rw [OrthonormalBasis.coe_mk]
  cases j using Fin.cases <;> simp

private theorem span_eq_of_orthonormal_mem_finrank {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {K : Submodule ℝ V}
    {m : ℕ} {f : Fin m → V} (hf : Orthonormal ℝ f) (hfK : ∀ i, f i ∈ K)
    (hdim : Module.finrank ℝ K = m) : Submodule.span ℝ (Set.range f) = K :=
  Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.range_subset_iff.mpr hfK)) <| by
    rw [finrank_span_eq_card hf.linearIndependent, Fintype.card_fin, hdim]

private theorem exists_orthonormal_extension_of_subspace {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {W K : Submodule ℝ V} (hWK : W ≤ K)
    {u : V} (hu : ‖u‖ = 1) (huW : u ∈ W) {d k : ℕ} (hd : Module.finrank ℝ K = d)
    (hk : Module.finrank ℝ W = k + 1) :
    ∃ e : Fin (d - 1) → V, Orthonormal ℝ e ∧ (∀ j, e j ∈ K) ∧ (∀ j, ⟪u, e j⟫_ℝ = 0) ∧
      (∀ j : Fin (d - 1), (j : ℕ) < k → e j ∈ W) := by
  classical
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  have hd_pos : 1 ≤ d := by
    have h1 : 1 ≤ Module.finrank ℝ (ℝ ∙ u) := by rw [finrank_span_singleton hu_ne]
    exact hd ▸ h1.trans (Submodule.finrank_mono
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (hWK huW))))
  have hk_le : k + 1 ≤ d := hk ▸ hd ▸ Submodule.finrank_mono hWK
  let uW : W := ⟨u, huW⟩
  have huW_orth : Orthonormal ℝ (({0} : Set (Fin (k + 1))).domRestrict fun _ ↦ uW) :=
    orthonormal_iff_ite.mpr fun ⟨i, hi⟩ ⟨j, hj⟩ ↦ by
      cases hi; cases hj; have hun : ‖uW‖ = 1 := hu; simp [hun]
  obtain ⟨bW, hbW⟩ := huW_orth.exists_orthonormalBasis_extension_of_card_eq
    (by rw [Fintype.card_fin, hk])
  let sK : Set (Fin d) := {j : Fin d | (j : ℕ) < k + 1}
  let v₀ : Fin d → K := fun j ↦
    if hj : (j : ℕ) < k + 1 then ⟨(bW ⟨j.1, hj⟩ : V), hWK (bW ⟨j.1, hj⟩).2⟩ else 0
  have hv₀_orth : Orthonormal ℝ (sK.domRestrict v₀) :=
    orthonormal_iff_ite.mpr fun ⟨i, hi⟩ ⟨j, hj⟩ ↦ by
      change (i : ℕ) < k + 1 at hi; change (j : ℕ) < k + 1 at hj
      simp only [Set.domRestrict_apply, v₀, hi, hj, ↓reduceDIte, Submodule.coe_inner,
        Subtype.ext_iff]
      simpa only [Submodule.coe_inner, Fin.ext_iff] using
        orthonormal_iff_ite.mp bW.orthonormal ⟨i.1, hi⟩ ⟨j.1, hj⟩
  obtain ⟨bK, hbK⟩ := hv₀_orth.exists_orthonormalBasis_extension_of_card_eq
    (by rw [Fintype.card_fin, hd])
  have hbK0 : bK ⟨0, by omega⟩ = ⟨u, hWK huW⟩ := by
    rw [hbK ⟨0, by omega⟩ (show (0 : ℕ) < k + 1 by omega)]
    simp only [v₀, show (0 : ℕ) < k + 1 by omega, ↓reduceDIte]
    rw [show (⟨0, show (0 : ℕ) < k + 1 by omega⟩ : Fin (k + 1)) = 0 from rfl, hbW 0 rfl]
  refine ⟨fun j ↦ (bK ⟨j.1 + 1, by omega⟩ : V), orthonormal_iff_ite.mpr fun a b ↦ by
      simpa [Submodule.coe_inner, Fin.ext_iff] using
        orthonormal_iff_ite.mp bK.orthonormal ⟨a.1 + 1, by omega⟩ ⟨b.1 + 1, by omega⟩,
    fun j ↦ (bK ⟨j.1 + 1, by omega⟩).2, fun j ↦ ?_, fun j hj ↦ ?_⟩
  · have h0 : ⟪bK ⟨0, by omega⟩, bK ⟨j.1 + 1, by omega⟩⟫_ℝ = 0 :=
      bK.orthonormal.2 (by simp [Fin.ext_iff])
    rwa [hbK0] at h0
  · have hval := congrArg Subtype.val (hbK ⟨j.1 + 1, by omega⟩ (show j.1 + 1 < k + 1 by omega))
    simp only [v₀, show j.1 + 1 < k + 1 by omega, ↓reduceDIte] at hval
    change (bK ⟨j.1 + 1, by omega⟩ : V) ∈ W
    rw [hval]; exact (bW ⟨j.1 + 1, by omega⟩).2

/-! ### 1. Subspace intermediate Ricci trace -/

section IntermediateRicciTrace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)]
  (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
  [ContMDiffCovariantDerivative cov ∞]

/-- The **subspace intermediate Ricci curvature** `Ric(u, V)` at `x : M` for a tangent vector
`u : TangentSpace I x` and linear subspace `V ≤ TangentSpace I x`, defined as the trace on `V` of
the projected Jacobi operator `w ↦ pr_V(R(w, u) u)`. -/
@[expose] def intermediateRicci
    (_hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (x : M) (u : TangentSpace I x) (V : Submodule ℝ (TangentSpace I x)) : ℝ :=
  LinearMap.trace ℝ V
    { toFun := fun w ↦ ⟨V.starProjection (cov.curvatureTensor x (w : TangentSpace I x) u u),
        Submodule.starProjection_apply_mem _ _⟩
      map_add' := fun w₁ w₂ ↦ Subtype.ext (by simp)
      map_smul' := fun c w ↦ Subtype.ext (by simp) }

/-- Definitional unfolding lemma for `CovariantDerivative.intermediateRicci`. -/
theorem intermediateRicci_def
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (x : M) (u : TangentSpace I x) (V : Submodule ℝ (TangentSpace I x)) :
    cov.intermediateRicci hcov x u V = LinearMap.trace ℝ V
      { toFun := fun w ↦ ⟨V.starProjection (cov.curvatureTensor x (w : TangentSpace I x) u u),
          Submodule.starProjection_apply_mem _ _⟩
        map_add' := fun w₁ w₂ ↦ Subtype.ext (by simp)
        map_smul' := fun c w ↦ Subtype.ext (by simp) } := rfl

/-- Evaluation of `intermediateRicci` in any orthonormal basis `b` of `V`. -/
theorem intermediateRicci_eq_sum_inner {ι : Type*} [Fintype ι]
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (x : M) (u : TangentSpace I x) {V : Submodule ℝ (TangentSpace I x)}
    (b : OrthonormalBasis ι ℝ V) :
    cov.intermediateRicci hcov x u V =
      ∑ i : ι, ⟪cov.curvatureTensor x (b i : TangentSpace I x) u u,
        (b i : TangentSpace I x)⟫_ℝ := by
  rw [intermediateRicci_def, LinearMap.trace_eq_sum_inner _ b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ⟪(b i : TangentSpace I x),
      V.starProjection (cov.curvatureTensor x (b i : TangentSpace I x) u u)⟫_ℝ = _
  rw [real_inner_comm, V.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr (b i).2]

@[simp] theorem intermediateRicci_bot
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (x : M) (u : TangentSpace I x) :
    cov.intermediateRicci hcov x u ⊥ = 0 := by
  rw [intermediateRicci_def, ← (LinearMap.trace ℝ (⊥ : Submodule ℝ (TangentSpace I x))).map_zero]
  exact congrArg (LinearMap.trace ℝ _) (LinearMap.ext fun w ↦ Subsingleton.elim _ _)

@[simp] theorem intermediateRicci_zero
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (x : M) (V : Submodule ℝ (TangentSpace I x)) :
    cov.intermediateRicci hcov x 0 V = 0 := by
  rw [intermediateRicci_def]; convert (LinearMap.trace ℝ V).map_zero using 2; ext w; simp

theorem intermediateRicci_smul
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (x : M) (c : ℝ) (u : TangentSpace I x) (V : Submodule ℝ (TangentSpace I x)) :
    cov.intermediateRicci hcov x (c • u) V = c ^ 2 * cov.intermediateRicci hcov x u V := by
  let b := stdOrthonormalBasis ℝ V
  rw [cov.intermediateRicci_eq_sum_inner hcov x (c • u) b,
    cov.intermediateRicci_eq_sum_inner hcov x u b, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp only [map_smul, LinearMap.smul_apply, real_inner_smul_left]; ring

@[simp] theorem intermediateRicci_neg
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (x : M) (u : TangentSpace I x) (V : Submodule ℝ (TangentSpace I x)) :
    cov.intermediateRicci hcov x (-u) V = cov.intermediateRicci hcov x u V := by
  simpa using cov.intermediateRicci_smul hcov x (-1) u V

/-- For a unit vector `u ∈ V` and an orthonormal basis `e` of `V ∩ (ℝ ∙ u)ᗮ`, `Ric(u, V)` equals
the sum of sectional curvatures `∑ i, K(u, e i)`. -/
theorem intermediateRicci_eq_sum_sectionalCurvature
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (x : M) {u : TangentSpace I x} {V : Submodule ℝ (TangentSpace I x)}
    (hu : ‖u‖ = 1) (huV : u ∈ V) {k : ℕ} {e : Fin k → TangentSpace I x}
    (heV : ∀ i, e i ∈ V) (he : Orthonormal ℝ e) (hue : ∀ i, ⟪u, e i⟫_ℝ = 0)
    (hspan : Submodule.span ℝ ({u} ∪ Set.range e) = V) :
    cov.intermediateRicci hcov x u V =
      ∑ i : Fin k, cov.sectionalCurvature hcov x u (e i) := by
  rw [cov.intermediateRicci_eq_sum_inner hcov x u
    (orthonormalBasisOfSpanCons hu huV he heV hue hspan)]
  simp_rw [coe_orthonormalBasisOfSpanCons hu huV he heV hue hspan]
  rw [Fin.sum_univ_succ, Fin.cons_zero, cov.curvatureTensor_self, LinearMap.zero_apply,
    inner_zero_left, zero_add]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.cons_succ, cov.sectionalCurvature_eq_of_orthonormal hcov x u (e i)
    (orthonormal_pair hu (he.1 i) (hue i)), cov.curvatureTensor_antisymm x (e i) u,
    LinearMap.neg_apply, inner_neg_left, hcov.inner_curvatureTensor_eq_neg x u (e i) u (e i),
    real_inner_comm]
  ring

/-- On the full tangent space `⊤`, `intermediateRicci` coincides with `cov.ricciTensor x u u`. -/
@[simp] theorem intermediateRicci_top_eq_ricciTensor
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (x : M) (u : TangentSpace I x) :
    cov.intermediateRicci hcov x u ⊤ = cov.ricciTensor x u u := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [cov.intermediateRicci_eq_sum_inner hcov x u
    (b.map (LinearEquiv.isometryOfInner Submodule.topEquiv.symm fun _ _ ↦ rfl)),
    cov.ricciTensor_eq_sum_inner x b u u]
  exact Finset.sum_congr rfl fun _ _ ↦ real_inner_comm _ _

/-- On a two-plane `Submodule.span ℝ {u, v}` spanned by an orthonormal pair `(u, v)`,
`intermediateRicci` equals the sectional curvature `K(u, v)`. -/
theorem intermediateRicci_span_pair_eq_sectionalCurvature
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (x : M) {u v : TangentSpace I x} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 0) :
    cov.intermediateRicci hcov x u (Submodule.span ℝ {u, v}) =
      cov.sectionalCurvature hcov x u v := by
  have he : Orthonormal ℝ (fun _ : Fin 1 ↦ v) := orthonormal_iff_ite.mpr fun i j ↦ by
    simp [Subsingleton.elim i j, hv]
  have hspan : Submodule.span ℝ ({u} ∪ Set.range (fun _ : Fin 1 ↦ v)) =
      Submodule.span ℝ {u, v} := by congr 1; ext z; simp; tauto
  simpa using cov.intermediateRicci_eq_sum_sectionalCurvature hcov x hu
    (Submodule.subset_span (Set.mem_insert u {v}))
    (fun _ ↦ Submodule.subset_span (Set.mem_insert_of_mem u rfl)) he (fun _ ↦ huv) hspan

/-- **Subspace–super-subspace splitting for intermediate Ricci curvature.** If `V ≤ K`, `‖u‖ = 1`,
`u ∈ V`, and `e : Fin (d - 1) → TangentSpace I x` extends an orthonormal basis of `V ∩ (ℝ ∙ u)ᗮ`
to `K ∩ (ℝ ∙ u)ᗮ`, then `Ric(u, V) = Ric(u, K) - ∑_{j ≥ k} K(u, e j)`. -/
theorem intermediateRicci_sub_eq_sum_sectionalCurvature
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (x : M) {V K : Submodule ℝ (TangentSpace I x)} (hVK : V ≤ K)
    {u : TangentSpace I x} (hu : ‖u‖ = 1) (huV : u ∈ V)
    {d k : ℕ} (hd : Module.finrank ℝ K = d) (hk : Module.finrank ℝ V = k + 1)
    {e : Fin (d - 1) → TangentSpace I x} (he : Orthonormal ℝ e) (heK : ∀ j, e j ∈ K)
    (hue : ∀ j, ⟪u, e j⟫_ℝ = 0) (heV : ∀ j : Fin (d - 1), (j : ℕ) < k → e j ∈ V) :
    cov.intermediateRicci hcov x u V = cov.intermediateRicci hcov x u K -
      ∑ j ∈ Finset.univ.filter (fun j : Fin (d - 1) ↦ k ≤ (j : ℕ)),
        cov.sectionalCurvature hcov x u (e j) := by
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  have hd_pos : 1 ≤ d := by
    have h1 : 1 ≤ Module.finrank ℝ (ℝ ∙ u) := by rw [finrank_span_singleton hu_ne]
    exact hd ▸ h1.trans (Submodule.finrank_mono
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (hVK huV))))
  have hk_le : k ≤ d - 1 := by
    have hle := hk ▸ hd ▸ Submodule.finrank_mono hVK
    omega
  have hKspan : Submodule.span ℝ ({u} ∪ Set.range e) = K := by
    rw [← range_fin_cons]
    refine span_eq_of_orthonormal_mem_finrank (orthonormal_fin_cons hu he hue)
      (Fin.cases (hVK huV) heK) (by omega)
  let eV : Fin k → TangentSpace I x := fun i ↦ e ⟨i.1, by omega⟩
  have heV' : Orthonormal ℝ eV := he.comp _ fun a b h ↦ Fin.ext (by
    simp only [Fin.ext_iff] at h; exact h)
  have hVspan : Submodule.span ℝ ({u} ∪ Set.range eV) = V := by
    rw [← range_fin_cons]
    exact span_eq_of_orthonormal_mem_finrank (orthonormal_fin_cons hu heV' fun i ↦ hue _)
      (Fin.cases huV fun i ↦ heV ⟨i.1, by omega⟩ i.2) hk
  rw [cov.intermediateRicci_eq_sum_sectionalCurvature hcov x hu huV
      (fun i ↦ heV ⟨i.1, by omega⟩ i.2) heV' (fun i ↦ hue _) hVspan,
    cov.intermediateRicci_eq_sum_sectionalCurvature hcov x hu (hVK huV) heK he hue hKspan]
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (d - 1)))
    (fun j : Fin (d - 1) ↦ (j : ℕ) < k) (fun j ↦ cov.sectionalCurvature hcov x u (e j))).symm
  have hhead : (∑ j ∈ Finset.univ.filter (fun j : Fin (d - 1) ↦ (j : ℕ) < k),
      cov.sectionalCurvature hcov x u (e j)) =
      ∑ i : Fin k, cov.sectionalCurvature hcov x u (eV i) := by
    symm
    refine Finset.sum_nbij (fun i : Fin k ↦ (⟨i.1, by omega⟩ : Fin (d - 1)))
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
      (fun a _ b _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h))
      (fun j hj ↦ ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)
  simp only [not_lt] at hsplit
  linarith

end IntermediateRicciTrace

/-! ### 2. Strict positivity predicates, characterizations, and monotonicity -/

section Positivity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)]
  (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
  [ContMDiffCovariantDerivative cov ∞]

/-- A smooth metric-compatible connection `cov` has **positive `k`-intermediate Ricci curvature
on the subspace `K` at `x`** (`Ric_k|_K(x) > 0`) when `0 < cov.intermediateRicci hcov x u V` for
every `(k + 1)`-dimensional subspace `V ≤ K` and every unit vector `u ∈ V`. -/
@[expose] def HasPosIntermediateRicciOnSubspaceAt
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (x : M) (K : Submodule ℝ (TangentSpace I x)) (k : ℕ) : Prop :=
  ∀ (V : Submodule ℝ (TangentSpace I x)), V ≤ K → Module.finrank ℝ V = k + 1 →
    ∀ u ∈ V, ‖u‖ = 1 → 0 < cov.intermediateRicci hcov x u V

/-- Definitional unfolding lemma for `CovariantDerivative.HasPosIntermediateRicciOnSubspaceAt`. -/
theorem hasPosIntermediateRicciOnSubspaceAt_def
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (x : M) (K : Submodule ℝ (TangentSpace I x)) (k : ℕ) :
    cov.HasPosIntermediateRicciOnSubspaceAt hcov x K k =
      (∀ (V : Submodule ℝ (TangentSpace I x)), V ≤ K → Module.finrank ℝ V = k + 1 →
        ∀ u ∈ V, ‖u‖ = 1 → 0 < cov.intermediateRicci hcov x u V) := rfl

theorem hasPosIntermediateRicciOnSubspaceAt_iff
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (x : M) (K : Submodule ℝ (TangentSpace I x)) (k : ℕ) :
    cov.HasPosIntermediateRicciOnSubspaceAt hcov x K k ↔
      ∀ (V : Submodule ℝ (TangentSpace I x)), V ≤ K → Module.finrank ℝ V = k + 1 →
        ∀ u ∈ V, ‖u‖ = 1 → 0 < cov.intermediateRicci hcov x u V := Iff.rfl

/-- A smooth metric-compatible connection `cov` has **positive `k`-intermediate Ricci curvature at
`x`** (`Ric_k(x) > 0`) when it has positive `k`-intermediate Ricci curvature on `⊤` at `x`. -/
@[expose] def HasPosIntermediateRicciAt
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (x : M) (k : ℕ) : Prop :=
  cov.HasPosIntermediateRicciOnSubspaceAt hcov x ⊤ k

/-- Definitional unfolding lemma for `CovariantDerivative.HasPosIntermediateRicciAt`. -/
theorem hasPosIntermediateRicciAt_def
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (x : M) (k : ℕ) :
    cov.HasPosIntermediateRicciAt hcov x k =
      cov.HasPosIntermediateRicciOnSubspaceAt hcov x ⊤ k := rfl

theorem hasPosIntermediateRicciAt_iff
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (x : M) (k : ℕ) :
    cov.HasPosIntermediateRicciAt hcov x k ↔
      ∀ (V : Submodule ℝ (TangentSpace I x)), Module.finrank ℝ V = k + 1 →
        ∀ u ∈ V, ‖u‖ = 1 → 0 < cov.intermediateRicci hcov x u V := by
  simp only [HasPosIntermediateRicciAt, HasPosIntermediateRicciOnSubspaceAt, le_top, true_implies]

/-- A smooth metric-compatible connection `cov` has **positive `k`-intermediate Ricci curvature**
(`Ric_k > 0`) on `M` when it has positive `k`-intermediate Ricci curvature at every point. -/
@[expose] def HasPosIntermediateRicci
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (k : ℕ) : Prop :=
  ∀ x : M, cov.HasPosIntermediateRicciAt hcov x k

/-- Definitional unfolding lemma for `CovariantDerivative.HasPosIntermediateRicci`. -/
theorem hasPosIntermediateRicci_def
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (k : ℕ) :
    cov.HasPosIntermediateRicci hcov k =
      ∀ x : M, cov.HasPosIntermediateRicciAt hcov x k := rfl

theorem hasPosIntermediateRicci_iff
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (k : ℕ) :
    cov.HasPosIntermediateRicci hcov k ↔
      ∀ x : M, cov.HasPosIntermediateRicciAt hcov x k := Iff.rfl

variable {cov} in
/-- Specialize global `Ric_k > 0` to a point `x : M`. -/
theorem HasPosIntermediateRicci.hasPosIntermediateRicciAt
    {hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov}
    {k : ℕ} (h : cov.HasPosIntermediateRicci hcov k) (x : M) :
    cov.HasPosIntermediateRicciAt hcov x k := h x

variable {cov} in
/-- Subspace monotonicity of `HasPosIntermediateRicciOnSubspaceAt`. -/
theorem HasPosIntermediateRicciOnSubspaceAt.mono_subspace
    {hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov}
    {x : M} {K₁ K₂ : Submodule ℝ (TangentSpace I x)} {k : ℕ} (hK : K₁ ≤ K₂)
    (h : cov.HasPosIntermediateRicciOnSubspaceAt hcov x K₂ k) :
    cov.HasPosIntermediateRicciOnSubspaceAt hcov x K₁ k :=
  fun V hV hdim u huV hu ↦ h V (hV.trans hK) hdim u huV hu

/-- **Orthonormal frame characterization of `Ric_k|_K(x) > 0`.** -/
theorem hasPosIntermediateRicciOnSubspaceAt_iff_orthonormal
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (x : M) (K : Submodule ℝ (TangentSpace I x)) (k : ℕ) :
    cov.HasPosIntermediateRicciOnSubspaceAt hcov x K k ↔
      ∀ (u : TangentSpace I x) (e : Fin k → TangentSpace I x),
        ‖u‖ = 1 → Orthonormal ℝ e → (∀ i, ⟪u, e i⟫_ℝ = 0) → u ∈ K → (∀ i, e i ∈ K) →
          0 < ∑ i : Fin k, cov.sectionalCurvature hcov x u (e i) := by
  rw [hasPosIntermediateRicciOnSubspaceAt_iff]
  refine ⟨fun h u e hu he hue huK heK ↦ ?_, fun h V hVK hVdim u huV hu ↦ ?_⟩
  · let f : Fin (k + 1) → TangentSpace I x := Fin.cons u e
    have hf : Orthonormal ℝ f := orthonormal_fin_cons hu he hue
    let V : Submodule ℝ (TangentSpace I x) := Submodule.span ℝ (Set.range f)
    have hVK : V ≤ K := Submodule.span_le.mpr (Set.range_subset_iff.mpr (Fin.cases huK heK))
    have hVdim : Module.finrank ℝ V = k + 1 := by
      rw [finrank_span_eq_card hf.linearIndependent, Fintype.card_fin]
    have huV : u ∈ V := Submodule.subset_span ⟨0, rfl⟩
    have heV : ∀ i, e i ∈ V := fun i ↦ Submodule.subset_span ⟨i.succ, rfl⟩
    have hspan : Submodule.span ℝ ({u} ∪ Set.range e) = V := by
      rw [← range_fin_cons]
    rw [← cov.intermediateRicci_eq_sum_sectionalCurvature hcov x hu huV heV he hue hspan]
    exact h V hVK hVdim u huV hu
  · obtain ⟨e, he, heV, hue, -⟩ := exists_orthonormal_extension_of_subspace
      (le_refl V) hu huV hVdim hVdim
    have hspan : Submodule.span ℝ ({u} ∪ Set.range e) = V := by
      rw [← range_fin_cons]
      exact span_eq_of_orthonormal_mem_finrank (orthonormal_fin_cons hu he hue)
        (Fin.cases huV heV) (by omega)
    rw [cov.intermediateRicci_eq_sum_sectionalCurvature hcov x hu huV heV he hue hspan]
    exact h u e hu he hue (hVK huV) (fun i ↦ hVK (heV i))

/-- **Orthonormal frame characterization of `Ric_k(x) > 0`.** -/
theorem hasPosIntermediateRicciAt_iff_orthonormal
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (x : M) (k : ℕ) :
    cov.HasPosIntermediateRicciAt hcov x k ↔
      ∀ (u : TangentSpace I x) (e : Fin k → TangentSpace I x),
        ‖u‖ = 1 → Orthonormal ℝ e → (∀ i, ⟪u, e i⟫_ℝ = 0) →
          0 < ∑ i : Fin k, cov.sectionalCurvature hcov x u (e i) := by
  rw [HasPosIntermediateRicciAt, cov.hasPosIntermediateRicciOnSubspaceAt_iff_orthonormal]
  simp only [Submodule.mem_top, forall_const, implies_true]

/-- **Characterization of `Ric_k(x) > 0` via orthonormal `(k + 1)`-frames.** -/
theorem hasPosIntermediateRicciAt_iff_orthonormal_succ
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (x : M) (k : ℕ) :
    cov.HasPosIntermediateRicciAt hcov x k ↔
      ∀ f : Fin (k + 1) → TangentSpace I x, Orthonormal ℝ f →
        0 < ∑ i : Fin k, cov.sectionalCurvature hcov x (f 0) (f i.succ) := by
  rw [cov.hasPosIntermediateRicciAt_iff_orthonormal]
  refine ⟨fun h f hf ↦ h (f 0) (fun i ↦ f i.succ) (hf.1 0)
    (hf.comp Fin.succ (Fin.succ_injective k)) (fun i ↦ hf.2 (Fin.succ_ne_zero i).symm),
    fun h u e hu he hue ↦ ?_⟩
  simpa using h (Fin.cons u e) (orthonormal_fin_cons hu he hue)

/-- **Inner-product `(k + 1)`-frame characterization of `Ric_k(x) > 0`.** -/
theorem hasPosIntermediateRicciAt_iff_sum_inner_orthonormal_succ
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (x : M) (k : ℕ) :
    cov.HasPosIntermediateRicciAt hcov x k ↔
      ∀ f : Fin (k + 1) → TangentSpace I x, Orthonormal ℝ f →
        0 < ∑ i : Fin k, ⟪cov.curvatureTensor x (f 0) (f i.succ) (f i.succ), f 0⟫_ℝ := by
  rw [cov.hasPosIntermediateRicciAt_iff_orthonormal_succ]
  refine forall_congr' fun f ↦ imp_congr_right fun hf ↦ ?_
  rw [show (∑ i : Fin k, cov.sectionalCurvature hcov x (f 0) (f i.succ)) =
      ∑ i : Fin k, ⟪cov.curvatureTensor x (f 0) (f i.succ) (f i.succ), f 0⟫_ℝ from
    Finset.sum_congr rfl fun i _ ↦ cov.sectionalCurvature_eq_of_orthonormal hcov x _ _
      (orthonormal_pair (hf.1 0) (hf.1 i.succ) (hf.2 (Fin.succ_ne_zero i).symm))]

/-- When `Module.finrank ℝ K ≤ k`, `Ric_k|_K(x) > 0` holds vacuously. -/
theorem hasPosIntermediateRicciOnSubspaceAt_of_finrank_le
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (x : M) {K : Submodule ℝ (TangentSpace I x)} {k : ℕ} (hk : Module.finrank ℝ K ≤ k) :
    cov.HasPosIntermediateRicciOnSubspaceAt hcov x K k := by
  intro V hVK hVdim
  have hle := Submodule.finrank_mono hVK
  omega

/-- In dimensions `k + 1 > finrank ℝ E`, `Ric_k(x) > 0` holds vacuously. -/
theorem hasPosIntermediateRicciAt_of_finrank_le
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (x : M) {k : ℕ} (hk : Module.finrank ℝ E ≤ k) : cov.HasPosIntermediateRicciAt hcov x k :=
  cov.hasPosIntermediateRicciOnSubspaceAt_of_finrank_le hcov x
    (by simpa [TauCeti.finrank_tangentSpace] using hk)

variable {cov} in
/-- **Subspace monotonicity of `Ric_k > 0` in `k`.** If `1 ≤ k₁ ≤ k₂`, then `Ric_{k₁}|_K > 0`
implies `Ric_{k₂}|_K > 0`. -/
theorem HasPosIntermediateRicciOnSubspaceAt.mono
    {hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov}
    {x : M} {K : Submodule ℝ (TangentSpace I x)} {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk : k₁ ≤ k₂)
    (h : cov.HasPosIntermediateRicciOnSubspaceAt hcov x K k₁) :
    cov.HasPosIntermediateRicciOnSubspaceAt hcov x K k₂ := by
  rw [cov.hasPosIntermediateRicciOnSubspaceAt_iff_orthonormal] at h ⊢
  intro u e hu he hue huK heK
  let κ : Fin k₂ → ℝ := fun j ↦ cov.sectionalCurvature hcov x u (e j)
  let S : Finset (Finset (Fin k₂)) := (Finset.univ : Finset (Fin k₂)).powersetCard k₁
  have hS_ne : S.Nonempty := Finset.powersetCard_nonempty.mpr
    (by simpa only [Finset.card_univ, Fintype.card_fin] using hk)
  have htotal_pos : 0 < ∑ s ∈ S, ∑ j ∈ s, κ j := Finset.sum_pos (fun s hs ↦ by
    have hscard : s.card = k₁ := (Finset.mem_powersetCard.mp hs).2
    let emb : Fin k₁ ↪o Fin k₂ := s.orderEmbOfFin hscard
    have hval := h u (e ∘ emb) hu (he.comp emb emb.injective) (fun i ↦ hue (emb i))
      huK (fun i ↦ heK (emb i))
    rwa [← s.image_orderEmbOfFin_univ hscard,
      Finset.sum_image (fun a _ b _ hab ↦ emb.injective hab)]) hS_ne
  have hdouble : (∑ s ∈ S, ∑ j ∈ s, κ j) =
      (Nat.choose (k₂ - 1) (k₁ - 1) : ℝ) * ∑ j : Fin k₂, κ j := by
    have hswap : (∑ s ∈ S, ∑ j ∈ s, κ j) =
        ∑ j : Fin k₂, ∑ s ∈ S.filter (fun s ↦ j ∈ s), κ j := by
      rw [show (∑ s ∈ S, ∑ j ∈ s, κ j) = ∑ s ∈ S, ∑ j : Fin k₂, if j ∈ s then κ j else 0 from
        Finset.sum_congr rfl fun s _ ↦ by rw [← Finset.sum_filter]; congr 1; ext j; simp,
        Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_filter _ _).symm
    rw [hswap, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_const, nsmul_eq_mul, show S.filter (fun s ↦ j ∈ s) = S.filter ({j} ⊆ ·) by
      ext s; simp only [Finset.mem_filter, Finset.singleton_subset_iff]]
    congr 1; simpa [S] using congrArg (Nat.cast (R := ℝ))
      (Finset.card_filter_powersetCard_subset ({j} : Finset (Fin k₂)) Finset.univ k₁
        (Finset.subset_univ _) (by simpa using hk₁))
  rw [hdouble] at htotal_pos
  exact pos_of_mul_pos_right htotal_pos (Nat.cast_nonneg _)

variable {cov} in
/-- **Pointwise monotonicity of `Ric_k > 0` in `k`.** If `1 ≤ k₁ ≤ k₂`, then `Ric_{k₁}(x) > 0`
implies `Ric_{k₂}(x) > 0`. -/
theorem HasPosIntermediateRicciAt.mono
    {hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov}
    {x : M} {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk : k₁ ≤ k₂)
    (h : cov.HasPosIntermediateRicciAt hcov x k₁) :
    cov.HasPosIntermediateRicciAt hcov x k₂ :=
  HasPosIntermediateRicciOnSubspaceAt.mono hk₁ hk h

variable {cov} in
/-- **Global monotonicity of `Ric_k > 0` in `k`.** If `1 ≤ k₁ ≤ k₂`, then `Ric_{k₁} > 0` implies
`Ric_{k₂} > 0`. -/
theorem HasPosIntermediateRicci.mono
    {hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov}
    {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk : k₁ ≤ k₂)
    (h : cov.HasPosIntermediateRicci hcov k₁) :
    cov.HasPosIntermediateRicci hcov k₂ := fun x ↦ (h x).mono hk₁ hk

variable {cov} in
/-- Pointwise strict `Ric_k > 0` implies `Ric_k ≥ 0`. -/
theorem HasPosIntermediateRicciAt.hasNonnegIntermediateRicciAt
    {hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov}
    {x : M} {k : ℕ} (h : cov.HasPosIntermediateRicciAt hcov x k) :
    cov.HasNonnegIntermediateRicciAt hcov x k := by
  rw [cov.hasNonnegIntermediateRicciAt_iff]
  rw [cov.hasPosIntermediateRicciAt_iff_orthonormal] at h
  exact fun v e hv he horth ↦ (h v e hv he horth).le

variable {cov} in
/-- Global strict `Ric_k > 0` implies `Ric_k ≥ 0`. -/
theorem HasPosIntermediateRicci.hasNonnegIntermediateRicci
    {hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov}
    {k : ℕ} (h : cov.HasPosIntermediateRicci hcov k) :
    cov.HasNonnegIntermediateRicci hcov k :=
  (cov.hasNonnegIntermediateRicci_iff hcov k).mpr fun x ↦ (h x).hasNonnegIntermediateRicciAt

/-- **`Ric_1(x) > 0` is equivalent to strictly positive sectional curvature at `x`.** -/
theorem hasPosIntermediateRicciAt_one_iff
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (x : M) :
    cov.HasPosIntermediateRicciAt hcov x 1 ↔
      ∀ u v : TangentSpace I x, LinearIndependent ℝ ![u, v] →
        0 < cov.sectionalCurvature hcov x u v := by
  rw [cov.hasPosIntermediateRicciAt_iff_orthonormal]
  refine ⟨fun h u v huv ↦ ?_, fun h u e hu he hue ↦ ?_⟩
  · have hu0 : u ≠ 0 := huv.ne_zero 0
    have hu_sq : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu0)
    let w' : TangentSpace I x := v - (⟪u, v⟫_ℝ / ‖u‖ ^ 2) • u
    have hw0 : w' ≠ 0 := fun hzero ↦
      (LinearIndependent.pair_iff' hu0).mp huv _ (sub_eq_zero.mp hzero).symm
    have huw' : ⟪u, w'⟫_ℝ = 0 := by
      dsimp only [w']; rw [inner_sub_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hu_sq, sub_self]
    have hsec_eq : cov.sectionalCurvature hcov x u v = cov.sectionalCurvature hcov x u w' := by
      simpa [w', sub_eq_add_neg, neg_smul] using
        (cov.sectionalCurvature_add_smul_right hcov x u v (-(⟪u, v⟫_ℝ / ‖u‖ ^ 2))).symm
    rw [hsec_eq, ← cov.sectionalCurvature_smul_smul hcov x u w' ‖u‖⁻¹ ‖w'‖⁻¹
      (inv_ne_zero (norm_ne_zero_iff.mpr hu0)) (inv_ne_zero (norm_ne_zero_iff.mpr hw0))]
    have hz : ‖‖w'‖⁻¹ • w'‖ = 1 := norm_smul_inv_norm hw0
    simpa using h (‖u‖⁻¹ • u) (fun _ ↦ ‖w'‖⁻¹ • w') (norm_smul_inv_norm hu0)
      (orthonormal_iff_ite.mpr fun i j ↦ by simp [Subsingleton.elim i j, hz])
      (fun _ ↦ by simp [real_inner_smul_left, real_inner_smul_right, huw'])
  · simpa using h u (e 0) (orthonormal_pair hu (he.1 0) (hue 0)).linearIndependent

/-- For `2 ≤ finrank ℝ E`, **`Ric_{n-1}(x) > 0` is equivalent to positive Ricci curvature at
`x`** (`∀ u ≠ 0, 0 < Ric(u, u)`). -/
theorem hasPosIntermediateRicciAt_finrank_sub_one_iff
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (x : M) (hdim : 2 ≤ Module.finrank ℝ E) :
    cov.HasPosIntermediateRicciAt hcov x (Module.finrank ℝ E - 1) ↔
      ∀ u : TangentSpace I x, u ≠ 0 → 0 < cov.ricciTensor x u u := by
  have hsub_add :
      Module.finrank ℝ E - 1 + 1 = Module.finrank ℝ (⊤ : Submodule ℝ (TangentSpace I x)) := by
    rw [finrank_top, TauCeti.finrank_tangentSpace]; omega
  rw [cov.hasPosIntermediateRicciAt_iff]
  refine ⟨fun h u hu ↦ ?_, fun h V hVdim u huV hu ↦ ?_⟩
  · let u₀ : TangentSpace I x := ‖u‖⁻¹ • u
    have htop := cov.intermediateRicci_top_eq_ricciTensor hcov x u₀ ▸
      h ⊤ hsub_add.symm u₀ trivial (norm_smul_inv_norm hu)
    have hu_eq : u = ‖u‖ • u₀ := by
      dsimp only [u₀]; rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu), one_smul]
    rw [show cov.ricciTensor x u u = ‖u‖ ^ 2 * cov.ricciTensor x u₀ u₀ by
      conv_lhs => rw [hu_eq]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring]
    exact mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hu)) htop
  · have hVtop : V = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [hVdim, hsub_add, finrank_top])
    subst hVtop; rw [cov.intermediateRicci_top_eq_ricciTensor]
    exact h u (norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero))

variable {cov} in
/-- **`Ric_k(x) > 0` for `1 ≤ k ≤ n - 1` implies strictly positive Ricci curvature at `x`** (no
torsion-free hypothesis is needed). -/
theorem HasPosIntermediateRicciAt.ricciTensor_pos
    {hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov}
    {x : M} {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ Module.finrank ℝ E - 1)
    (h : cov.HasPosIntermediateRicciAt hcov x k) {u : TangentSpace I x} (hu : u ≠ 0) :
    0 < cov.ricciTensor x u u :=
  (cov.hasPosIntermediateRicciAt_finrank_sub_one_iff hcov x (by omega)).mp (h.mono hk hkn) u hu

end Positivity

/-! ### 3. Invariance under local and global Riemannian isometries -/

section IsometryInvariance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [T2Space N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

/-- **Subspace equivalence of `Ric_k > 0` under a local Riemannian isometry.** A subspace
`K ≤ T_x M` satisfies `Ric_k|_K(x) > 0` if and only if its pushforward `df_x(K) ≤ T_{f x} N`
satisfies `Ric_k|_{df_x(K)}(f x) > 0`. -/
theorem hasPosIntermediateRicciOnSubspaceAt_map_iff_of_isLocalRiemannianIsometry
    {f : M → N} (hf : TauCeti.IsLocalRiemannianIsometry I J f)
    (x : M) (K : Submodule ℝ (TangentSpace I x)) (k : ℕ) :
    (leviCivitaConnection J N).HasPosIntermediateRicciOnSubspaceAt
        (isMetricCompatible_leviCivitaConnection J) (f x)
        (K.map (mfderiv I J f x).toLinearMap) k ↔
      (leviCivitaConnection I M).HasPosIntermediateRicciOnSubspaceAt
        (isMetricCompatible_leviCivitaConnection I) x K k := by
  obtain ⟨L, hL⟩ := hf.exists_linearIsometryEquiv_eq_mfderiv x
  rw [hasPosIntermediateRicciOnSubspaceAt_iff_orthonormal,
    hasPosIntermediateRicciOnSubspaceAt_iff_orthonormal]
  have hmem_iff (v : TangentSpace J (f x)) :
      v ∈ K.map (mfderiv I J f x).toLinearMap ↔ L.symm v ∈ K := by
    rw [Submodule.mem_map]; refine ⟨fun ⟨w, hwK, hw⟩ ↦ ?_, fun hK ↦ ⟨L.symm v, hK, ?_⟩⟩
    · have hw_eq : w = L.symm v := by
        rw [← (show mfderiv I J f x w = v from hw), ← hL, L.symm_apply_apply]
      rwa [← hw_eq]
    · change mfderiv I J f x (L.symm v) = v; rw [← hL, L.apply_symm_apply]
  refine ⟨fun h u e hu he hue huK heK ↦ ?_, fun h u e hu he hue huK heK ↦ ?_⟩
  · have hval := h (L u) (fun i ↦ L (e i)) (by simpa using hu)
      (L.toLinearIsometry.orthonormal_comp_iff.mpr he)
      (fun i ↦ by simpa [L.inner_map_map] using hue i)
      ((hmem_iff _).mpr (by simpa using huK)) (fun i ↦ (hmem_iff _).mpr (by simpa using heK i))
    rwa [show (∑ i : Fin k, (leviCivitaConnection J N).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection J) (f x) (L u) (L (e i))) =
        ∑ i : Fin k, (leviCivitaConnection I M).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection I) x u (e i) from
      Finset.sum_congr rfl fun i _ ↦ by rw [hL, hL, hf.sectionalCurvature_mfderiv]] at hval
  · have hval := h (L.symm u) (fun i ↦ L.symm (e i)) (by simpa using hu)
      (L.symm.toLinearIsometry.orthonormal_comp_iff.mpr he)
      (fun i ↦ by simpa [L.symm.inner_map_map] using hue i)
      ((hmem_iff u).mp huK) (fun i ↦ (hmem_iff (e i)).mp (heK i))
    rwa [show (∑ i : Fin k, (leviCivitaConnection I M).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection I) x (L.symm u) (L.symm (e i))) =
        ∑ i : Fin k, (leviCivitaConnection J N).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection J) (f x) u (e i) from
      Finset.sum_congr rfl fun i _ ↦ by
        rw [← hf.sectionalCurvature_mfderiv x (L.symm u) (L.symm (e i)), ← hL, ← hL]
        simp] at hval

/-- **Pushforward of subspace `Ric_k|_K(x) > 0` along a local Riemannian isometry.** -/
theorem hasPosIntermediateRicciOnSubspaceAt_map_of_isLocalRiemannianIsometry
    {f : M → N} (hf : TauCeti.IsLocalRiemannianIsometry I J f)
    {x : M} {K : Submodule ℝ (TangentSpace I x)} {k : ℕ}
    (h : (leviCivitaConnection I M).HasPosIntermediateRicciOnSubspaceAt
      (isMetricCompatible_leviCivitaConnection I) x K k) :
    (leviCivitaConnection J N).HasPosIntermediateRicciOnSubspaceAt
      (isMetricCompatible_leviCivitaConnection J) (f x)
      (K.map (mfderiv I J f x).toLinearMap) k :=
  (hasPosIntermediateRicciOnSubspaceAt_map_iff_of_isLocalRiemannianIsometry hf x K k).mpr h

/-- **Pointwise equivalence of `Ric_k > 0` under a local Riemannian isometry.** -/
theorem hasPosIntermediateRicciAt_iff_of_isLocalRiemannianIsometry
    {f : M → N} (hf : TauCeti.IsLocalRiemannianIsometry I J f) (x : M) (k : ℕ) :
    (leviCivitaConnection I M).HasPosIntermediateRicciAt
        (isMetricCompatible_leviCivitaConnection I) x k ↔
      (leviCivitaConnection J N).HasPosIntermediateRicciAt
        (isMetricCompatible_leviCivitaConnection J) (f x) k := by
  have htop : (⊤ : Submodule ℝ (TangentSpace I x)).map (mfderiv I J f x).toLinearMap = ⊤ :=
    Submodule.map_top (mfderiv I J f x).toLinearMap ▸
      LinearMap.range_eq_top.mpr (hf.mfderiv_surjective x)
  rw [HasPosIntermediateRicciAt, HasPosIntermediateRicciAt,
    ← hasPosIntermediateRicciOnSubspaceAt_map_iff_of_isLocalRiemannianIsometry hf x ⊤ k, htop]

/-- Pulling back `Ric_k > 0` at `f x` along a local Riemannian isometry `f : M → N`. -/
theorem hasPosIntermediateRicciAt_of_isLocalRiemannianIsometry
    {f : M → N} (hf : TauCeti.IsLocalRiemannianIsometry I J f) {x : M} {k : ℕ}
    (h : (leviCivitaConnection J N).HasPosIntermediateRicciAt
      (isMetricCompatible_leviCivitaConnection J) (f x) k) :
    (leviCivitaConnection I M).HasPosIntermediateRicciAt
      (isMetricCompatible_leviCivitaConnection I) x k :=
  (hasPosIntermediateRicciAt_iff_of_isLocalRiemannianIsometry hf x k).mpr h

/-- **Pullback of global `Ric_k > 0` along a local Riemannian isometry.** -/
theorem hasPosIntermediateRicci_of_isLocalRiemannianIsometry
    {f : M → N} (hf : TauCeti.IsLocalRiemannianIsometry I J f) {k : ℕ}
    (h : (leviCivitaConnection J N).HasPosIntermediateRicci
      (isMetricCompatible_leviCivitaConnection J) k) :
    (leviCivitaConnection I M).HasPosIntermediateRicci
      (isMetricCompatible_leviCivitaConnection I) k :=
  fun x ↦ hasPosIntermediateRicciAt_of_isLocalRiemannianIsometry hf (h (f x))

/-- **Equivalence of global `Ric_k > 0` along a surjective local Riemannian isometry.** -/
theorem hasPosIntermediateRicci_iff_of_isLocalRiemannianIsometry
    {f : M → N} (hf : TauCeti.IsLocalRiemannianIsometry I J f) (hsurj : Surjective f) (k : ℕ) :
    (leviCivitaConnection I M).HasPosIntermediateRicci
        (isMetricCompatible_leviCivitaConnection I) k ↔
      (leviCivitaConnection J N).HasPosIntermediateRicci
        (isMetricCompatible_leviCivitaConnection J) k := by
  refine ⟨fun h y ↦ ?_, hasPosIntermediateRicci_of_isLocalRiemannianIsometry hf⟩
  obtain ⟨x, rfl⟩ := hsurj y
  exact (hasPosIntermediateRicciAt_iff_of_isLocalRiemannianIsometry hf x k).mp (h x)

/-- **Global Riemannian isometry invariance of `Ric_k > 0`.** -/
theorem hasPosIntermediateRicci_iff_of_riemannianIsometry
    (Φ : TauCeti.RiemannianIsometry I J M N) (k : ℕ) :
    (leviCivitaConnection I M).HasPosIntermediateRicci
        (isMetricCompatible_leviCivitaConnection I) k ↔
      (leviCivitaConnection J N).HasPosIntermediateRicci
        (isMetricCompatible_leviCivitaConnection J) k :=
  hasPosIntermediateRicci_iff_of_isLocalRiemannianIsometry Φ.isLocalRiemannianIsometry
    (EquivLike.surjective Φ) k

end IsometryInvariance

/-! ### 4. Openness of the positive intermediate Ricci locus -/

section Openness

private theorem isCompact_orthonormalCoords (d m : ℕ) :
    IsCompact {c : Fin m → Fin d → ℝ |
      ∀ r s, (∑ a : Fin d, c r a * c s a) = if r = s then 1 else 0} := by
  let S : Set (Fin m → Fin d → ℝ) :=
    {c | ∀ r s, (∑ a : Fin d, c r a * c s a) = if r = s then 1 else 0}
  have hclosed : IsClosed S := by
    classical
    rw [show S = ⋂ r : Fin m, ⋂ s : Fin m,
        {c : Fin m → Fin d → ℝ | (∑ a : Fin d, c r a * c s a) = if r = s then 1 else 0} by
      ext c; simp [S]]
    exact isClosed_iInter fun r ↦ isClosed_iInter fun s ↦
      isClosed_eq (by fun_prop) continuous_const
  refine (isCompact_closedBall (0 : Fin m → Fin d → ℝ) 1).of_isClosed_subset hclosed fun c hc ↦ ?_
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]; intro r
  rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro a
  have hsum := hc r r; simp only [↓reduceIte] at hsum
  have hsq : c r a * c r a ≤ 1 := hsum ▸ Finset.single_le_sum (fun b _ ↦ mul_self_nonneg (c r b))
    (Finset.mem_univ a)
  simpa only [Real.norm_eq_abs, ← sq_abs, sq] using abs_le_one_iff_mul_self_le_one.mpr hsq

private theorem inner_curvatureTensor_sum_smul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (x : M) {d : ℕ}
    (u : Fin d → TangentSpace I x) (a b c : Fin d → ℝ) :
    ⟪cov.curvatureTensor x (∑ r : Fin d, a r • u r) (∑ s : Fin d, b s • u s)
        (∑ t : Fin d, b t • u t), ∑ m : Fin d, c m • u m⟫_ℝ =
      ∑ r : Fin d, ∑ s : Fin d, ∑ t : Fin d, ∑ m : Fin d,
        a r * b s * b t * c m * ⟪cov.curvatureTensor x (u r) (u s) (u t), u m⟫_ℝ := by
  have h1 : cov.curvatureTensor x (∑ r : Fin d, a r • u r) =
      ∑ r : Fin d, a r • cov.curvatureTensor x (u r) := by simp
  rw [h1, LinearMap.sum_apply, LinearMap.sum_apply, sum_inner]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have h2 : cov.curvatureTensor x (u r) (∑ s : Fin d, b s • u s) =
      ∑ s : Fin d, b s • cov.curvatureTensor x (u r) (u s) := by simp
  rw [LinearMap.smul_apply, LinearMap.smul_apply, real_inner_smul_left, h2,
    LinearMap.sum_apply, sum_inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have h3 : cov.curvatureTensor x (u r) (u s) (∑ t : Fin d, b t • u t) =
      ∑ t : Fin d, b t • cov.curvatureTensor x (u r) (u s) (u t) := by
    rw [map_sum]; exact Finset.sum_congr rfl fun t _ ↦ LinearMap.map_smul _ _ _
  have h4 : ⟪b s • cov.curvatureTensor x (u r) (u s) (∑ t : Fin d, b t • u t),
      ∑ m : Fin d, c m • u m⟫_ℝ =
      ∑ t : Fin d, b s * ⟪b t • cov.curvatureTensor x (u r) (u s) (u t),
        ∑ m : Fin d, c m • u m⟫_ℝ := by
    rw [real_inner_smul_left, h3, sum_inner, Finset.mul_sum]
  rw [LinearMap.smul_apply, h4, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have h5 : ⟪b t • cov.curvatureTensor x (u r) (u s) (u t), ∑ m : Fin d, c m • u m⟫_ℝ =
      ∑ m : Fin d, b t * (c m * ⟪cov.curvatureTensor x (u r) (u s) (u t), u m⟫_ℝ) := by
    rw [real_inner_smul_left, inner_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [real_inner_smul_right]
  rw [h5, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by ring

private theorem continuousAt_frameCurvatureCoeff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] {d : ℕ} {U : Set M} (hU : IsOpen U) {x₀ : M}
    (hx₀ : x₀ ∈ U) {u : Fin d → Π x : M, TangentSpace I x}
    (hu_frame : IsLocalFrameOn I E ∞ u U) (a b c m : Fin d) :
    ContinuousAt (fun y ↦ ⟪cov.curvatureTensor y (u a y) (u b y) (u c y), u m y⟫_ℝ) x₀ := by
  have _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  obtain ⟨ρ, hρ, -⟩ := (SmoothBumpFunction.nhds_basis_support (I := I)
    (hU.mem_nhds hx₀)).mem_iff.mp (hU.mem_nhds hx₀)
  let X (i : Fin d) : Π y : M, TangentSpace I y := (ρ : M → ℝ) • u i
  have hX (i : Fin d) : CMDiff ∞ (T% (X i)) :=
    ρ.contMDiff.contMDiffOn.smul_section_of_tsupport hU hρ (hu_frame.contMDiffOn i)
  have hcurv : ContMDiffAt I I.tangent ∞
      (fun y ↦ TotalSpace.mk' E y (cov.curvatureTensor y (u a y) (u b y) (u c y))) x₀ := by
    refine (cov.contMDiff_curvatureOperator (hX a) (hX b) (hX c) x₀).congr_of_eventuallyEq ?_
    filter_upwards [ρ.eventuallyEq_one] with y hρy
    have hXy (i : Fin d) : X i y = u i y := by
      simp only [X, Pi.smul_apply', hρy, Pi.one_apply, one_smul]
    refine congrArg (TotalSpace.mk' E y) ?_
    rw [← cov.curvatureTensor_apply y (hX a) (hX b) (hX c), hXy a, hXy b, hXy c]
  exact ContinuousAt.inner_bundle (F := E) (E := fun z : M ↦ TangentSpace I z)
    hcurv.continuousAt (hu_frame.contMDiffAt hU hx₀ m).continuousAt

private def coeffCurvatureSum {d : ℕ} (R : Fin d → Fin d → Fin d → Fin d → ℝ) (k : ℕ)
    (f : Fin (k + 1) → Fin d → ℝ) : ℝ :=
  ∑ i : Fin k, ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ m : Fin d,
    f 0 a * f i.succ b * f i.succ c * f 0 m * R a b c m

private theorem coeffCurvatureSum_sub_le {d k : ℕ}
    (R R₀ : Fin d → Fin d → Fin d → Fin d → ℝ) {f : Fin (k + 1) → Fin d → ℝ}
    (hf : ∀ r s, (∑ a : Fin d, f r a * f s a) = if r = s then 1 else 0) :
    coeffCurvatureSum R₀ k f - coeffCurvatureSum R k f ≤
      (k : ℝ) * ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ m : Fin d,
        |R₀ a b c m - R a b c m| := by
  have hcoord (r : Fin (k + 1)) (a : Fin d) : |f r a| ≤ 1 := by
    have hsum := hf r r; simp only [↓reduceIte] at hsum
    exact abs_le_one_iff_mul_self_le_one.mpr <| hsum ▸
      Finset.single_le_sum (fun b _ ↦ mul_self_nonneg (f r b)) (Finset.mem_univ a)
  have hm1 (x y : ℝ) (hx1 : x ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ 1) : x * y ≤ 1 :=
    (mul_le_mul hx1 hy1 hy zero_le_one).trans_eq (one_mul 1)
  have hterm (i : Fin k) (a b c m : Fin d) :
      f 0 a * f i.succ b * f i.succ c * f 0 m * (R₀ a b c m - R a b c m) ≤
        |R₀ a b c m - R a b c m| := by
    have hprod : |(f 0 a * f i.succ b) * (f i.succ c * f 0 m)| ≤ 1 := by
      rw [abs_mul, abs_mul, abs_mul]
      exact hm1 _ _ (hm1 _ _ (hcoord 0 a) (abs_nonneg _) (hcoord i.succ b))
        (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (hm1 _ _ (hcoord i.succ c) (abs_nonneg _) (hcoord 0 m))
    refine (le_abs_self _).trans ?_
    rw [show f 0 a * f i.succ b * f i.succ c * f 0 m * (R₀ a b c m - R a b c m) =
        ((f 0 a * f i.succ b) * (f i.succ c * f 0 m)) * (R₀ a b c m - R a b c m) by ring, abs_mul]
    exact (mul_le_mul_of_nonneg_right hprod (abs_nonneg _)).trans_eq (one_mul _)
  rw [show coeffCurvatureSum R₀ k f - coeffCurvatureSum R k f =
      ∑ i : Fin k, ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ m : Fin d,
        f 0 a * f i.succ b * f i.succ c * f 0 m * (R₀ a b c m - R a b c m) by
    dsimp only [coeffCurvatureSum]; simp_rw [← Finset.sum_sub_distrib, ← mul_sub]]
  refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun a _ ↦
    Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun c _ ↦
    Finset.sum_le_sum fun m _ ↦ hterm i a b c m).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private theorem hasPosIntermediateRicciAt_iff_coeffCurvatureSum
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)]
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞]
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    {d : ℕ} {y : M} {u : Fin d → TangentSpace I y}
    (hu_orth : Orthonormal ℝ u) (hu_span : ⊤ ≤ Submodule.span ℝ (Set.range u)) (k : ℕ) :
    cov.HasPosIntermediateRicciAt hcov y k ↔
      ∀ c : Fin (k + 1) → Fin d → ℝ,
        (∀ r s, (∑ a : Fin d, c r a * c s a) = if r = s then 1 else 0) →
        0 < coeffCurvatureSum
          (fun a b c' m ↦ ⟪cov.curvatureTensor y (u a) (u b) (u c'), u m⟫_ℝ) k c := by
  have horth_vec (c : Fin (k + 1) → Fin d → ℝ) :
      Orthonormal ℝ (fun r ↦ ∑ a : Fin d, c r a • u a) ↔
        ∀ r s, (∑ a : Fin d, c r a * c s a) = if r = s then 1 else 0 := by
    rw [orthonormal_iff_ite]; refine forall₂_congr fun r s ↦ ?_
    have hsum : ⟪∑ a : Fin d, c r a • u a, ∑ b : Fin d, c s b • u b⟫_ℝ =
        ∑ a : Fin d, c r a * c s a := by
      simp_rw [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
        orthonormal_iff_ite.mp hu_orth]
      exact Finset.sum_congr rfl fun a _ ↦ by
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hsum]
  rw [cov.hasPosIntermediateRicciAt_iff_sum_inner_orthonormal_succ]
  refine ⟨fun h c hc ↦ ?_, fun h g hg ↦ ?_⟩
  · exact (h _ ((horth_vec c).mpr hc)).trans_eq (Finset.sum_congr rfl fun i _ ↦
      inner_curvatureTensor_sum_smul cov y u (c 0) (c i.succ) (c 0))
  · let b : OrthonormalBasis (Fin d) ℝ (TangentSpace I y) := OrthonormalBasis.mk hu_orth hu_span
    have hb (a : Fin d) : b a = u a := congrFun (OrthonormalBasis.coe_mk hu_orth hu_span) a
    let c : Fin (k + 1) → Fin d → ℝ := fun r a ↦ ⟪u a, g r⟫_ℝ
    have hg_eq (r : Fin (k + 1)) : (∑ a : Fin d, c r a • u a) = g r := by
      dsimp only [c]; simp_rw [← hb]; exact b.sum_repr' (g r)
    have hc : ∀ r s, (∑ a : Fin d, c r a * c s a) = if r = s then 1 else 0 :=
      (horth_vec c).mp (by rwa [show (fun r ↦ ∑ a : Fin d, c r a • u a) = g from funext hg_eq])
    refine (h c hc).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [← inner_curvatureTensor_sum_smul cov y u (c 0) (c i.succ) (c 0), hg_eq 0, hg_eq i.succ]

/-- **Openness of the `Ric_k > 0` locus for any smooth metric-compatible connection.** -/
theorem IsMetricCompatible.isOpen_setOf_hasPosIntermediateRicciAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞]
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (k : ℕ) :
    IsOpen {x : M | cov.HasPosIntermediateRicciAt hcov x k} := by
  have _ : IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  by_cases hkn : Module.finrank ℝ E ≤ k
  · convert isOpen_univ using 1
    ext x; simp [cov.hasPosIntermediateRicciAt_of_finrank_le hcov x hkn]
  by_cases hk0 : k = 0
  · subst hk0
    have hemp : {x : M | cov.HasPosIntermediateRicciAt hcov x 0} = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rw [cov.hasPosIntermediateRicciAt_iff_orthonormal_succ]; push Not
      let b := (stdOrthonormalBasis ℝ (TangentSpace I x)).reindex
        (finCongr (TauCeti.finrank_tangentSpace (I := I) (x := x)))
      exact ⟨fun _ ↦ b ⟨0, by omega⟩, orthonormal_iff_ite.mpr fun i j ↦ by
        fin_cases i; fin_cases j; simp [b.orthonormal.1], by simp⟩
    rw [hemp]; exact isOpen_empty
  rw [isOpen_iff_mem_nhds]; intro x₀ hx₀
  obtain ⟨U, hU, hx₀U, u, hu_frame, hu_orth⟩ := TauCeti.exists_isLocalFrameOn_orthonormal
    (I := I) (F := E) (V := fun x : M ↦ TangentSpace I x) (n := ∞) x₀
  let Rmat (y : M) (a b c m : Fin (Module.finrank ℝ E)) : ℝ :=
    ⟪cov.curvatureTensor y (u a y) (u b y) (u c y), u m y⟫_ℝ
  let S : Set (Fin (k + 1) → Fin (Module.finrank ℝ E) → ℝ) :=
    {c | ∀ r s, (∑ a, c r a * c s a) = if r = s then 1 else 0}
  have hk_le_d : k + 1 ≤ Module.finrank ℝ E := by omega
  have hS_ne : S.Nonempty := by
    classical
    refine ⟨fun r a ↦ if a = Fin.castLE hk_le_d r then 1 else 0, fun r s ↦ ?_⟩
    simp [mul_ite, (Fin.castLE_injective hk_le_d).eq_iff, eq_comm]
  have hcont : Continuous (coeffCurvatureSum (Rmat x₀) k) := by unfold coeffCurvatureSum; fun_prop
  obtain ⟨f_min, hf_minS, hf_min⟩ := (isCompact_orthonormalCoords (Module.finrank ℝ E)
    (k + 1)).exists_isMinOn hS_ne hcont.continuousOn
  have hc_pos : 0 < coeffCurvatureSum (Rmat x₀) k f_min :=
    (hasPosIntermediateRicciAt_iff_coeffCurvatureSum cov hcov
      (hu_orth x₀ hx₀U) (hu_frame.generating hx₀U).ge k).mp hx₀ f_min hf_minS
  let err (y : M) : ℝ := (k : ℝ) * ∑ a, ∑ b, ∑ c, ∑ m, |Rmat x₀ a b c m - Rmat y a b c m|
  have herr_cont : ContinuousAt err x₀ := by
    have hc (a b c m : Fin (Module.finrank ℝ E)) : ContinuousAt (fun y ↦ Rmat y a b c m) x₀ :=
      continuousAt_frameCurvatureCoeff cov hU hx₀U hu_frame a b c m
    unfold err; fun_prop
  have herr0 : err x₀ = 0 := by simp [err]
  filter_upwards [Filter.inter_mem (hU.mem_nhds hx₀U)
    (herr_cont.eventually (gt_mem_nhds (herr0.symm ▸ hc_pos)))] with y ⟨hyU, hy_err⟩
  exact (hasPosIntermediateRicciAt_iff_coeffCurvatureSum cov hcov
    (hu_orth y hyU) (hu_frame.generating hyU).ge k).mpr fun c hc ↦ by
      have hy_err' : err y < coeffCurvatureSum (Rmat x₀) k f_min := hy_err
      have hmin : coeffCurvatureSum (Rmat x₀) k f_min ≤ coeffCurvatureSum (Rmat x₀) k c :=
        hf_min hc
      have hlip : coeffCurvatureSum (Rmat x₀) k c - coeffCurvatureSum (Rmat y) k c ≤ err y :=
        coeffCurvatureSum_sub_le (Rmat y) (Rmat x₀) hc
      linarith

/-- **Openness of the `Ric_k > 0` locus on a smooth Hausdorff Riemannian manifold.** -/
theorem isOpen_setOf_hasPosIntermediateRicciAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] (k : ℕ) :
    IsOpen {x : M | (leviCivitaConnection I M).HasPosIntermediateRicciAt
      (isMetricCompatible_leviCivitaConnection I) x k} :=
  (isMetricCompatible_leviCivitaConnection I).isOpen_setOf_hasPosIntermediateRicciAt
    (leviCivitaConnection I M) k

end Openness

/-! ### 5. Diagonal curvature criterion (Mouillé Lemma 3.2) -/

section DiagonalCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)]
  (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
  [ContMDiffCovariantDerivative cov ∞]

private theorem sum_sum_ite_eq_pair {d : ℕ} (j i : Fin d) (f : Fin d → Fin d → ℝ) :
    (∑ l : Fin d, ∑ m : Fin d, if l = j ∧ m = i then f l m else 0) = f j i := by
  have h1 (l : Fin d) : (∑ m : Fin d, if l = j ∧ m = i then f l m else 0) =
      if l = j then f l i else 0 := by
    by_cases h : l = j <;> simp [h]
  simp [h1]

private theorem diagonal_curvature_basis_matrix
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    {p : M} {d : ℕ} {e : Fin d → TangentSpace I p} (he : Orthonormal ℝ e)
    (hA : ∀ i j l : Fin d, i ≠ j → j ≠ l → i ≠ l →
      cov.curvatureTensor p (e i) (e j) (e l) = 0) (i j l m : Fin d) :
    let κ : Fin d → Fin d → ℝ := fun a b ↦
      if a = b then 0 else cov.sectionalCurvature hcov p (e a) (e b)
    ⟪cov.curvatureTensor p (e i) (e j) (e l), e m⟫_ℝ =
      (if l = j ∧ m = i then κ i j else 0) - (if l = i ∧ m = j then κ i j else 0) := by
  intro κ
  by_cases hij : i = j
  · subst hij; simp [κ, cov.curvatureTensor_self]
  by_cases hlm : l = m
  · subst hlm
    have hzero : ⟪cov.curvatureTensor p (e i) (e j) (e l), e l⟫_ℝ = 0 :=
      CharZero.eq_neg_self_iff.mp (by
        simpa only [real_inner_comm] using
          hcov.inner_curvatureTensor_eq_neg p (e i) (e j) (e l) (e l))
    rw [hzero]
    have hnot : ¬ (l = j ∧ l = i) := fun ⟨h1, h2⟩ ↦ hij (h2.symm.trans h1)
    have hnot' : ¬ (l = i ∧ l = j) := fun ⟨h1, h2⟩ ↦ hij (h1.symm.trans h2)
    simp [hnot, hnot']
  by_cases hl_ij : l = i ∨ l = j
  · by_cases hm_ij : m = i ∨ m = j
    · rcases hl_ij with rfl | rfl <;> rcases hm_ij with rfl | rfl
      · exact absurd rfl hlm
      · have hne : l ≠ m := hlm
        have hsec : ⟪cov.curvatureTensor p (e l) (e m) (e m), e l⟫_ℝ = κ l m := by
          dsimp only [κ]; rw [ite_eq_right hne]
          exact (cov.sectionalCurvature_eq_of_orthonormal hcov p (e l) (e m)
            (orthonormal_pair (he.1 l) (he.1 m) (he.2 hne))).symm
        have hswap : ⟪cov.curvatureTensor p (e l) (e m) (e l), e m⟫_ℝ =
            -⟪cov.curvatureTensor p (e l) (e m) (e m), e l⟫_ℝ := by
          rw [hcov.inner_curvatureTensor_eq_neg, real_inner_comm]
        rw [hswap, hsec]; simp [hne, hne.symm]
      · have hne : m ≠ l := Ne.symm hlm
        have hsec : ⟪cov.curvatureTensor p (e m) (e l) (e l), e m⟫_ℝ = κ m l := by
          dsimp only [κ]; rw [ite_eq_right hne]
          exact (cov.sectionalCurvature_eq_of_orthonormal hcov p (e m) (e l)
            (orthonormal_pair (he.1 m) (he.1 l) (he.2 hne))).symm
        rw [hsec]; simp [hne, hne.symm]
      · exact absurd rfl hlm
    · push Not at hm_ij
      have hAm := hA i j m hij (Ne.symm hm_ij.2) (Ne.symm hm_ij.1)
      have hzero : ⟪cov.curvatureTensor p (e i) (e j) (e l), e m⟫_ℝ = 0 := by
        rw [hcov.inner_curvatureTensor_eq_neg, hAm, inner_zero_right, neg_zero]
      rw [hzero]; simp [hm_ij.1, hm_ij.2]
  · push Not at hl_ij
    have hAl := hA i j l hij (Ne.symm hl_ij.2) (Ne.symm hl_ij.1)
    rw [hAl, inner_zero_left]; simp [hl_ij.1, hl_ij.2]

private theorem diagonal_curvature_sec_le
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    {p : M} {d : ℕ} {e : Fin d → TangentSpace I p} {μ : ℝ}
    (hκ_symm : ∀ i j : Fin d,
      (if i = j then (0 : ℝ) else cov.sectionalCurvature hcov p (e i) (e j)) =
        if j = i then 0 else cov.sectionalCurvature hcov p (e j) (e i))
    (hκ_le : ∀ i j : Fin d,
      (if i = j then (0 : ℝ) else cov.sectionalCurvature hcov p (e i) (e j)) ≤ μ)
    (hR : ∀ i j l m : Fin d,
      ⟪cov.curvatureTensor p (e i) (e j) (e l), e m⟫_ℝ =
        (if l = j ∧ m = i then
          (if i = j then 0 else cov.sectionalCurvature hcov p (e i) (e j)) else 0) -
        (if l = i ∧ m = j then
          (if i = j then 0 else cov.sectionalCurvature hcov p (e i) (e j)) else 0))
    {a b : Fin d → ℝ} (ha : ∑ i : Fin d, a i ^ 2 = 1) (hb : ∑ i : Fin d, b i ^ 2 = 1)
    (hab : ∑ i : Fin d, a i * b i = 0)
    (hu : ‖∑ i : Fin d, a i • e i‖ = 1) (hv : ‖∑ i : Fin d, b i • e i‖ = 1)
    (huv : ⟪∑ i : Fin d, a i • e i, ∑ i : Fin d, b i • e i⟫_ℝ = 0) :
    cov.sectionalCurvature hcov p (∑ i : Fin d, a i • e i) (∑ i : Fin d, b i • e i) ≤ μ := by
  let κ : Fin d → Fin d → ℝ := fun i j ↦
    if i = j then 0 else cov.sectionalCurvature hcov p (e i) (e j)
  rw [cov.sectionalCurvature_eq_of_orthonormal hcov p _ _ (orthonormal_pair hu hv huv)]
  have hcurv_eq :
      ⟪cov.curvatureTensor p (∑ i, a i • e i) (∑ j, b j • e j) (∑ l, b l • e l),
        ∑ m, a m • e m⟫_ℝ =
        (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d, (a i * b j - a j * b i) ^ 2 * κ i j := by
    rw [inner_curvatureTensor_sum_smul]
    have hsplit : (∑ i : Fin d, ∑ j : Fin d, ∑ l : Fin d, ∑ m : Fin d,
        a i * b j * b l * a m * ⟪cov.curvatureTensor p (e i) (e j) (e l), e m⟫_ℝ) =
        ∑ i : Fin d, ∑ j : Fin d, (a i ^ 2 * b j ^ 2 - a i * b i * (a j * b j)) * κ i j := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hterm (l m : Fin d) :
          a i * b j * b l * a m * ⟪cov.curvatureTensor p (e i) (e j) (e l), e m⟫_ℝ =
            (if l = j ∧ m = i then a i * b j * b l * a m * κ i j else 0) -
              if l = i ∧ m = j then a i * b j * b l * a m * κ i j else 0 := by
        rw [hR i j l m]; dsimp only [κ]; split_ifs <;> ring
      simp_rw [hterm, Finset.sum_sub_distrib,
        sum_sum_ite_eq_pair j i (fun l m ↦ a i * b j * b l * a m * κ i j),
        sum_sum_ite_eq_pair i j (fun l m ↦ a i * b j * b l * a m * κ i j)]
      ring
    rw [hsplit]
    have hsymm : ∑ i : Fin d, ∑ j : Fin d, a j ^ 2 * b i ^ 2 * κ i j =
        ∑ i : Fin d, ∑ j : Fin d, a i ^ 2 * b j ^ 2 * κ i j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        dsimp only [κ]; rw [hκ_symm j i]
    have hsq_exp : ∑ i : Fin d, ∑ j : Fin d, (a i * b j - a j * b i) ^ 2 * κ i j =
        (∑ i : Fin d, ∑ j : Fin d, a i ^ 2 * b j ^ 2 * κ i j) +
        (∑ i : Fin d, ∑ j : Fin d, a j ^ 2 * b i ^ 2 * κ i j) -
        2 * ∑ i : Fin d, ∑ j : Fin d, (a i * b i * (a j * b j)) * κ i j := by
      have hsub_term (i j : Fin d) : (a i * b j - a j * b i) ^ 2 * κ i j =
          (a i ^ 2 * b j ^ 2 * κ i j + a j ^ 2 * b i ^ 2 * κ i j) -
            2 * (a i * b i * (a j * b j) * κ i j) := by ring
      simp_rw [hsub_term, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    rw [hsq_exp, hsymm]
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    ring
  have hnorm_id : (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d, (a i * b j - a j * b i) ^ 2 * μ = μ := by
    have hs1 : ∑ i : Fin d, ∑ j : Fin d, a i ^ 2 * b j ^ 2 = 1 := by
      simp_rw [← Finset.mul_sum, hb, mul_one, ha]
    have hs2 : ∑ i : Fin d, ∑ j : Fin d, a j ^ 2 * b i ^ 2 = 1 := by
      simp_rw [mul_comm (a _ ^ 2), ← Finset.mul_sum, ha, mul_one, hb]
    have hs3 : ∑ i : Fin d, ∑ j : Fin d, a i * b i * (a j * b j) = 0 := by
      simp_rw [← Finset.mul_sum, hab, mul_zero, Finset.sum_const_zero]
    have hsq : ∑ i : Fin d, ∑ j : Fin d, (a i * b j - a j * b i) ^ 2 = 2 := by
      have hterm (i j : Fin d) : (a i * b j - a j * b i) ^ 2 =
          (a i ^ 2 * b j ^ 2 + a j ^ 2 * b i ^ 2) - 2 * (a i * b i * (a j * b j)) := by ring
      have h2sum : (∑ i : Fin d, ∑ j : Fin d, 2 * (a i * b i * (a j * b j))) =
          2 * ∑ i : Fin d, ∑ j : Fin d, a i * b i * (a j * b j) := by
        simp_rw [← Finset.mul_sum]
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [hs1, hs2, h2sum, hs3]; norm_num
    rw [show (∑ i : Fin d, ∑ j : Fin d, (a i * b j - a j * b i) ^ 2 * μ) =
      (∑ i : Fin d, ∑ j : Fin d, (a i * b j - a j * b i) ^ 2) * μ from by simp_rw [Finset.sum_mul],
      hsq]
    ring
  have hle_sum : (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d, (a i * b j - a j * b i) ^ 2 * κ i j ≤
      (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d, (a i * b j - a j * b i) ^ 2 * μ := by
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (hκ_le i j) (sq_nonneg _)
  exact (hcurv_eq.trans_le hle_sum).trans_eq hnorm_id

private theorem diagonal_curvature_row_gt
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    {p : M} {d k : ℕ} {e : Fin d → TangentSpace I p} (hk1 : 1 ≤ k) (hkd : k ≤ d - 1)
    {μ ν : ℝ} (hμ : 0 ≤ μ) (hν : 0 ≤ ν)
    (hB : ∀ i j : Fin d, i ≠ j →
      cov.sectionalCurvature hcov p (e i) (e j) = -ν ∨
        cov.sectionalCurvature hcov p (e i) (e j) = μ)
    (hC : ∀ i : Fin d,
      {j : Fin d | j ≠ i ∧ cov.sectionalCurvature hcov p (e i) (e j) = -ν}.ncard ≤ k - 1)
    (hD : 0 < μ - ((k : ℝ) - 1) * ν) (i : Fin d) :
    ((d : ℝ) - (k : ℝ) - 1) * μ <
      ∑ j : Fin d, if i = j then (0 : ℝ) else cov.sectionalCurvature hcov p (e i) (e j) := by
  classical
  let κ : Fin d → Fin d → ℝ := fun a b ↦
    if a = b then 0 else cov.sectionalCurvature hcov p (e a) (e b)
  let N_i : Finset (Fin d) :=
    Finset.univ.filter fun j : Fin d ↦ j ≠ i ∧ cov.sectionalCurvature hcov p (e i) (e j) = -ν
  let P_i : Finset (Fin d) :=
    Finset.univ.filter fun j : Fin d ↦ j ≠ i ∧ cov.sectionalCurvature hcov p (e i) (e j) ≠ -ν
  have hN_card : N_i.card ≤ k - 1 := by
    have hEq : (N_i : Set (Fin d)) =
        {j : Fin d | j ≠ i ∧ cov.sectionalCurvature hcov p (e i) (e j) = -ν} := by
      ext j; simp [N_i]
    rw [← Set.ncard_coe_finset N_i, hEq]; exact hC i
  have hdisj_NP : Disjoint N_i P_i := Finset.disjoint_left.mpr fun j hjN hjP ↦
    (Finset.mem_filter.mp hjP).2.2 (Finset.mem_filter.mp hjN).2.2
  have hunion_NP : N_i ∪ P_i = Finset.univ.erase i := by
    ext j; simp only [N_i, P_i, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, ne_eq]; tauto
  have hNP_card : N_i.card + P_i.card = d - 1 := by
    rw [← Finset.card_union_of_disjoint hdisj_NP, hunion_NP,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have hsum_erase : ∑ j : Fin d, κ i j = (∑ j ∈ N_i, κ i j) + ∑ j ∈ P_i, κ i j := by
    rw [← Finset.add_sum_erase Finset.univ (κ i) (Finset.mem_univ i),
      show κ i i = 0 from ite_eq_left rfl, zero_add, ← hunion_NP, Finset.sum_union hdisj_NP]
  have hN_sum : ∑ j ∈ N_i, κ i j = (N_i.card : ℝ) * (-ν) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun j hj ↦ by
      have hmem := (Finset.mem_filter.mp hj).2
      dsimp only [κ]; rw [ite_eq_right (Ne.symm hmem.1), hmem.2]
  have hP_sum : ∑ j ∈ P_i, κ i j = (P_i.card : ℝ) * μ := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun j hj ↦ by
      have hmem := (Finset.mem_filter.mp hj).2
      dsimp only [κ]
      rw [ite_eq_right (Ne.symm hmem.1), (hB i j (Ne.symm hmem.1)).resolve_left hmem.2]
  have hN_le_real : (N_i.card : ℝ) ≤ (k : ℝ) - 1 := by
    rw [← Nat.cast_one, ← Nat.cast_sub hk1]; exact_mod_cast hN_card
  have hP_ge_real : (d : ℝ) - (k : ℝ) ≤ (P_i.card : ℝ) := by
    rw [← Nat.cast_sub (by omega : k ≤ d)]; exact_mod_cast (show d - k ≤ P_i.card by omega)
  change ∑ j : Fin d, κ i j > _
  rw [hsum_erase, hN_sum, hP_sum]
  linarith [mul_le_mul_of_nonneg_right hP_ge_real hμ, mul_le_mul_of_nonneg_right hN_le_real hν]

/-- **Diagonal curvature criterion for `Ric_k|_K > 0`.** If `e : Fin d → TangentSpace I p` is an
orthonormal basis of `K ≤ TangentSpace I p` (`1 ≤ k ≤ d - 1`), `0 ≤ μ, ν`, and:
(A) `R(e_i, e_j) e_l = 0` for pairwise distinct `i, j, l`;
(B) `K(e_i, e_j) ∈ {-ν, μ}` for `i ≠ j`;
(C) for each `i`, at most `k - 1` indices `j ≠ i` satisfy `K(e_i, e_j) = -ν`;
(D) `0 < μ - (k - 1) * ν`;
then `cov.HasPosIntermediateRicciOnSubspaceAt hcov p K k`. -/
theorem hasPosIntermediateRicciOnSubspaceAt_of_diagonal_curvature
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (p : M) (K : Submodule ℝ (TangentSpace I p))
    {d : ℕ} (e : Fin d → TangentSpace I p) (he : Orthonormal ℝ e)
    (hK : Submodule.span ℝ (Set.range e) = K)
    {k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d - 1)
    {μ ν : ℝ} (hμ : 0 ≤ μ) (hν : 0 ≤ ν)
    (hA : ∀ i j l : Fin d, i ≠ j → j ≠ l → i ≠ l →
      cov.curvatureTensor p (e i) (e j) (e l) = 0)
    (hB : ∀ i j : Fin d, i ≠ j →
      cov.sectionalCurvature hcov p (e i) (e j) = -ν ∨
        cov.sectionalCurvature hcov p (e i) (e j) = μ)
    (hC : ∀ i : Fin d,
      {j : Fin d | j ≠ i ∧ cov.sectionalCurvature hcov p (e i) (e j) = -ν}.ncard ≤ k - 1)
    (hD : 0 < μ - ((k : ℝ) - 1) * ν) :
    cov.HasPosIntermediateRicciOnSubspaceAt hcov p K k := by
  classical
  have hd_pos : 2 ≤ d := by omega
  let κ : Fin d → Fin d → ℝ := fun i j ↦
    if i = j then 0 else cov.sectionalCurvature hcov p (e i) (e j)
  have hκ_symm (i j : Fin d) : κ i j = κ j i := by
    dsimp only [κ]; by_cases hij : i = j
    · subst hij; simp
    · rw [ite_eq_right hij, ite_eq_right (Ne.symm hij), hcov.sectionalCurvature_comm]
  have hκ_le (i j : Fin d) : κ i j ≤ μ := by
    dsimp only [κ]; split_ifs with hij
    · exact hμ
    · rcases hB i j hij with hneg | hpos
      · linarith [hν, hμ]
      · exact hpos.le
  have hR := diagonal_curvature_basis_matrix cov hcov he hA
  have hK_dim : Module.finrank ℝ K = d := by
    rw [← hK, finrank_span_eq_card he.linearIndependent, Fintype.card_fin]
  let eSub : Fin d → K := fun i ↦ ⟨e i, hK ▸ Submodule.subset_span ⟨i, rfl⟩⟩
  have heSub_orth : Orthonormal ℝ eSub := orthonormal_iff_ite.mpr fun i j ↦
    orthonormal_iff_ite.mp he i j
  let bK : OrthonormalBasis (Fin d) ℝ K := OrthonormalBasis.mk heSub_orth <| by
    rintro ⟨v, hv⟩ -
    rw [← hK, Submodule.mem_span_range_iff_exists_fun] at hv; obtain ⟨c, rfl⟩ := hv
    rw [Submodule.mem_span_range_iff_exists_fun]; exact ⟨c, Subtype.ext (by simp [eSub])⟩
  have hbK_val (i : Fin d) : (bK i : TangentSpace I p) = e i := by
    dsimp only [bK]; rw [OrthonormalBasis.coe_mk]
  have hrepr {v : TangentSpace I p} (hvK : v ∈ K) :
      ∃ a : Fin d → ℝ, v = ∑ i : Fin d, a i • e i ∧ (∑ i : Fin d, (a i) ^ 2 = ‖v‖ ^ 2) :=
    ⟨fun i ↦ ⟪e i, v⟫_ℝ, by
      simpa only [Submodule.coe_sum, SetLike.val_smul, hbK_val, Submodule.coe_inner] using
        congrArg Subtype.val (bK.sum_repr' ⟨v, hvK⟩).symm, by
      have hnorm_sub : ‖(⟨v, hvK⟩ : K)‖ = ‖v‖ := rfl
      simpa only [Real.norm_eq_abs, sq_abs, Submodule.coe_inner, hnorm_sub, hbK_val]
        using bK.sum_sq_norm_inner_right ⟨v, hvK⟩⟩
  have hsec_bound {u v : TangentSpace I p} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
      (huv : ⟪u, v⟫_ℝ = 0) (huK : u ∈ K) (hvK : v ∈ K) :
      cov.sectionalCurvature hcov p u v ≤ μ := by
    obtain ⟨a, rfl, ha⟩ := hrepr huK; obtain ⟨b, rfl, hb⟩ := hrepr hvK
    rw [hu, one_pow] at ha; rw [hv, one_pow] at hb
    have hab : ∑ i : Fin d, a i * b i = 0 := by
      have horth := huv
      simp_rw [inner_sum, sum_inner, real_inner_smul_left, real_inner_smul_right,
        orthonormal_iff_ite.mp he] at horth
      simpa only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte] using horth
    exact diagonal_curvature_sec_le cov hcov hκ_symm hκ_le hR ha hb hab hu hv huv
  have hrow_gt (i : Fin d) : ((d : ℝ) - (k : ℝ) - 1) * μ < ∑ j : Fin d, κ i j :=
    diagonal_curvature_row_gt cov hcov hk1 hkd hμ hν hB hC hD i
  have hRicK_gt {u : TangentSpace I p} (hu : ‖u‖ = 1) (huK : u ∈ K) :
      ((d : ℝ) - (k : ℝ) - 1) * μ < cov.intermediateRicci hcov p u K := by
    obtain ⟨a, rfl, ha⟩ := hrepr huK
    rw [hu, one_pow] at ha
    rw [cov.intermediateRicci_eq_sum_inner hcov p _ bK]; simp_rw [hbK_val]
    have hterm (j : Fin d) :
        ⟪cov.curvatureTensor p (e j) (∑ i, a i • e i) (∑ l, a l • e l), e j⟫_ℝ =
          ∑ i : Fin d, a i ^ 2 * κ j i := by
      have hlin : cov.curvatureTensor p (e j) (∑ i, a i • e i) =
          ∑ i, a i • cov.curvatureTensor p (e j) (e i) := by simp
      rw [hlin, LinearMap.sum_apply, sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [LinearMap.smul_apply, real_inner_smul_left, map_sum, sum_inner, Finset.mul_sum]
      have hinner (l : Fin d) :
          a i * ⟪cov.curvatureTensor p (e j) (e i) (a l • e l), e j⟫_ℝ =
            if l = i then a i ^ 2 * κ j i else 0 := by
        rw [LinearMap.map_smul, real_inner_smul_left, hR j i l j]
        by_cases hli : l = i
        · subst hli; by_cases hji : j = l
          · subst hji; simp [κ]
          · simp [κ, hji, Ne.symm hji]; ring
        · simp [hli, show ¬ (l = j ∧ j = i) from fun ⟨h1, h2⟩ ↦ hli (h1.trans h2)]
      simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hexp : ∑ j : Fin d, ⟪cov.curvatureTensor p (e j) (∑ i, a i • e i) (∑ l, a l • e l),
        e j⟫_ℝ = ∑ i : Fin d, a i ^ 2 * ∑ j : Fin d, κ i j := by
      simp_rw [hterm]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hκ_symm j i]
    rw [hexp, show ((d : ℝ) - (k : ℝ) - 1) * μ =
      ∑ i : Fin d, a i ^ 2 * (((d : ℝ) - (k : ℝ) - 1) * μ) by rw [← Finset.sum_mul, ha, one_mul]]
    obtain ⟨i₀, hi₀, ha₀⟩ : ∃ i₀ ∈ (Finset.univ : Finset (Fin d)), 0 < a i₀ ^ 2 := by
      by_contra hnot; push Not at hnot
      linarith [Finset.sum_eq_zero fun i hi ↦ le_antisymm (hnot i hi) (sq_nonneg (a i))]
    exact Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hrow_gt i).le (sq_nonneg _))
      ⟨i₀, hi₀, mul_lt_mul_of_pos_left (hrow_gt i₀) ha₀⟩
  intro V hVK hVdim u huV hu
  obtain ⟨f, hf, hfK, huf, hfV⟩ :=
    exists_orthonormal_extension_of_subspace hVK hu huV hK_dim hVdim
  have hsplit := cov.intermediateRicci_sub_eq_sum_sectionalCurvature hcov p hVK hu huV
    hK_dim hVdim hf hfK huf hfV
  let tail : Finset (Fin (d - 1)) := Finset.univ.filter fun j : Fin (d - 1) ↦ k ≤ (j : ℕ)
  have htail_card : tail.card = d - 1 - k := by
    have hcomp : (Finset.univ.filter fun j : Fin (d - 1) ↦ (j : ℕ) < k).card +
        tail.card = d - 1 := by
      simpa [tail, not_lt] using Finset.sum_filter_add_sum_filter_not
        (s := (Finset.univ : Finset (Fin (d - 1)))) (fun j : Fin (d - 1) ↦ (j : ℕ) < k)
        (fun _ ↦ (1 : ℕ))
    have hfront : (Finset.univ.filter fun j : Fin (d - 1) ↦ (j : ℕ) < k).card = k := by
      rw [show Finset.univ.filter (fun j : Fin (d - 1) ↦ (j : ℕ) < k) =
        Finset.image (fun i : Fin k ↦ (⟨i.1, by omega⟩ : Fin (d - 1))) Finset.univ by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, Fin.ext rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.2⟩,
        Finset.card_image_of_injective _ (fun a b h ↦ Fin.ext (by simpa [Fin.ext_iff] using h)),
        Finset.card_univ, Fintype.card_fin]
    omega
  have htail_le : ∑ j ∈ tail, cov.sectionalCurvature hcov p u (f j) ≤
      ((d : ℝ) - (k : ℝ) - 1) * μ :=
    (Finset.sum_le_sum fun j _ ↦ hsec_bound hu (hf.1 j) (huf j) (hVK huV) (hfK j)).trans_eq <| by
      rw [Finset.sum_const, nsmul_eq_mul, htail_card, Nat.cast_sub (by omega),
        Nat.cast_sub (by omega), Nat.cast_one]; ring
  change cov.intermediateRicci hcov p u V = cov.intermediateRicci hcov p u K -
    ∑ j ∈ tail, cov.sectionalCurvature hcov p u (f j) at hsplit
  linarith [hRicK_gt hu (hVK huV)]

end DiagonalCurvature

/-! ### 6. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- **Non-vacuity witness on the round unit `n`-sphere.** For every `1 ≤ k`, the Levi-Civita
connection of `sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1` satisfies
`HasPosIntermediateRicci`. When `k + 1 ≤ n` (in particular `2 ≤ n` and `1 ≤ k ≤ n - 1`), tangent
`(k + 1)`-subspaces exist and every intermediate Ricci curvature evaluates to `k > 0`; when
`n ≤ k` the condition holds vacuously. -/
theorem hasPosIntermediateRicci_sphere (n k : ℕ) (hk : 1 ≤ k) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    (leviCivitaConnection (𝓡 n)
      (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)).HasPosIntermediateRicci
      (isMetricCompatible_leviCivitaConnection (𝓡 n)) k := by
  intro _ x; rw [hasPosIntermediateRicciAt_iff_orthonormal_succ]; intro f hf
  have hsec := (TauCeti.hasConstantSectionalCurvature_sphere
    (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n)).hasSectionalCurvatureAt x
  have hterm (i : Fin k) :
      (leviCivitaConnection (𝓡 n)
        (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection (𝓡 n)) x (f 0) (f i.succ) = 1 :=
    hsec.sectionalCurvature_eq (f 0) (f i.succ)
      (orthonormal_pair (hf.1 0) (hf.1 i.succ) (hf.2 (Fin.succ_ne_zero i).symm)).linearIndependent
  simp_rw [hterm]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact_mod_cast hk

/-- **Sharpness witness on flat Euclidean space.** Flat `EuclideanSpace ℝ (Fin n)` fails
`HasPosIntermediateRicci` whenever `k + 1 ≤ n`. -/
theorem not_hasPosIntermediateRicci_euclideanSpace (n k : ℕ) (hkn : k + 1 ≤ n) :
    ¬ (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n))).HasPosIntermediateRicci
      (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) k := by
  intro hpos
  let x₀ : EuclideanSpace ℝ (Fin n) := 0
  let b := (stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x₀)).reindex
    (finCongr (by rw [TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin]))
  let f : Fin (k + 1) → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x₀ :=
    fun i ↦ b (Fin.castLE hkn i)
  have hlt := ((hasPosIntermediateRicciAt_iff_orthonormal_succ
    (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) x₀ k).mp
    (hpos x₀)) f (b.orthonormal.comp _ (Fin.castLE_injective hkn))
  have hzero : (∑ i : Fin k,
      (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin n))).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
        x₀ (f 0) (f i.succ)) = 0 := Finset.sum_eq_zero fun i _ ↦ by
    rw [sectionalCurvature_apply, TauCeti.Manifold.curvatureTensor_leviCivitaConnection_model_space]
    simp
  linarith

end Witnesses

end CovariantDerivative

end
