module

public import Mathlib.Analysis.LocallyConvex.AbsConvex
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Analysis.Normed.Module.PiTensorProduct.ProjectiveSeminorm
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.Analysis.Normed.Operator.Completion
import Mathlib.Analysis.RCLike.Lemmas

/-!
# Completed Projective Pi-Tensor Products and Compact Multilinear Operators

This module develops the universal isometric linearization of continuous multilinear maps on
completed projective tensor products of finite families of seminormed spaces, together with the
Banach-space theory of compact multilinear operators and Pełczyński's factorization theorem.

Given a nontrivially normed field `𝕜` and a finite family `E : ι → Type*` of seminormed
`𝕜`-modules, `PiTensorProduct.CompletedProjectiveTensor 𝕜 E` is the Hausdorff completion of
`⨂[𝕜] i, E i` under `PiTensorProduct.projectiveSeminorm`. Every continuous multilinear map into a
Banach space `F` corresponds isometrically via `CompletedProjectiveTensor.liftIsometry` to a
unique continuous linear operator on `CompletedProjectiveTensor 𝕜 E` along `tprodL 𝕜 E`.

A continuous multilinear map `T` is compact (`ContinuousMultilinearMap.IsCompact`) if the image of
the closed unit polydisc has compact closure. Compact multilinear maps form a norm-closed submodule
`compactSubmodule 𝕜 E F` stable under bounded linear pre- and post-composition, post-composition
with compact linear operators, and rank-one scalar multilinear constructions over locally compact
fields. Over `ℝ` or `ℂ`, Pełczyński's theorem identifies compact multilinear maps into a Banach
space `F` with compact linear operators on `CompletedProjectiveTensor 𝕜 E`, yielding the
factorization `ℒ_K = 𝒦 ∘ ℒ`. Coordinatewise multiplication on `ℓ¹(ℕ, ℝ)` gives an explicit
norm-`1` bilinear operator that is not compact. All results use standard Lean axioms.

## Main declarations

- `PiTensorProduct.CompletedProjectiveTensor`, `CompletedProjectiveTensor.tprodL`,
  `CompletedProjectiveTensor.liftIsometry`, `CompletedProjectiveTensor.mapL`.
- `ContinuousMultilinearMap.IsCompact`, `ContinuousMultilinearMap.compactSubmodule`,
  `ContinuousMultilinearMap.isClosed_setOf_isCompact`.
- `ContinuousMultilinearMap.isCompact_iff_isCompactOperator_liftIsometry`,
  `ContinuousMultilinearMap.isCompact_iff_exists_isCompactOperator_comp`.
- `ContinuousMultilinearMap.coordMulLpOne`, `ContinuousMultilinearMap.not_isCompact_coordMulLpOne`.
-/

public section

open scoped TensorProduct ENNReal Pointwise
open UniformSpace

namespace PiTensorProduct

/-- The completed projective tensor product `⨂̂_π[𝕜] i, E i` of a finite family of seminormed
`𝕜`-modules, defined as `UniformSpace.Completion (⨂[𝕜] i, E i)`. -/
abbrev CompletedProjectiveTensor (𝕜 : Type*) {ι : Type*} [NormedField 𝕜] [Fintype ι]
    (E : ι → Type*) [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)] :=
  Completion (⨂[𝕜] i, E i)

namespace CompletedProjectiveTensor

section NontriviallyNormedField

variable (𝕜 : Type*) {ι : Type*} [NontriviallyNormedField 𝕜] [Fintype ι]
  (E : ι → Type*) [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]

/-- Canonical norm-contractive continuous multilinear map into `CompletedProjectiveTensor 𝕜 E`. -/
noncomputable def tprodL : ContinuousMultilinearMap 𝕜 E (CompletedProjectiveTensor 𝕜 E) :=
  ((Completion.toComplL :
      (⨂[𝕜] i, E i) →L[𝕜] CompletedProjectiveTensor 𝕜 E)).compContinuousMultilinearMap
    (PiTensorProduct.tprodL 𝕜)

theorem tprodL_def :
    tprodL 𝕜 E = ((Completion.toComplL :
      (⨂[𝕜] i, E i) →L[𝕜] CompletedProjectiveTensor 𝕜 E)).compContinuousMultilinearMap
        (PiTensorProduct.tprodL 𝕜) := by rfl

@[simp]
theorem tprodL_apply (x : ∀ i, E i) :
    tprodL 𝕜 E x = ((⨂ₜ[𝕜] i, x i : ⨂[𝕜] i, E i) : CompletedProjectiveTensor 𝕜 E) := by rfl

/-- Every pure tensor `tprodL 𝕜 E x` has norm bounded by `∏ i, ‖x i‖`. -/
theorem norm_tprodL_apply_le (x : ∀ i, E i) : ‖tprodL 𝕜 E x‖ ≤ ∏ i, ‖x i‖ := by
  rw [tprodL_apply, Completion.norm_coe]; exact PiTensorProduct.projectiveSeminorm_tprod_le x

/-- The canonical multilinear map into `CompletedProjectiveTensor 𝕜 E` has operator norm `≤ 1`. -/
theorem norm_tprodL_le : ‖tprodL 𝕜 E‖ ≤ 1 :=
  (tprodL 𝕜 E).opNorm_le_bound zero_le_one fun x ↦ by
    simpa only [one_mul] using norm_tprodL_apply_le 𝕜 E x

variable {𝕜 E}

/-- Continuous linear maps from `CompletedProjectiveTensor 𝕜 E` into a `T2Space` module agree when
they agree on all pure tensors `tprodL 𝕜 E x`. -/
theorem continuousLinearMap_ext {G : Type*} [AddCommMonoid G] [Module 𝕜 G] [TopologicalSpace G]
    [T2Space G] {L₁ L₂ : CompletedProjectiveTensor 𝕜 E →L[𝕜] G}
    (h : ∀ x : ∀ i, E i, L₁ (tprodL 𝕜 E x) = L₂ (tprodL 𝕜 E x)) : L₁ = L₂ := by
  ext z; induction z using Completion.induction_on with
  | hp => exact isClosed_eq L₁.continuous L₂.continuous
  | ih z =>
    let ιC : (⨂[𝕜] i, E i) →L[𝕜] CompletedProjectiveTensor 𝕜 E := Completion.toComplL
    exact DFunLike.congr_fun (PiTensorProduct.ext (MultilinearMap.ext fun x ↦ h x) :
      (L₁.comp ιC).toLinearMap = (L₂.comp ιC).toLinearMap) z

/-- Pure-tensor extensionality equivalence for continuous linear maps on
`CompletedProjectiveTensor 𝕜 E`. -/
theorem continuousLinearMap_ext_iff {G : Type*} [AddCommMonoid G] [Module 𝕜 G] [TopologicalSpace G]
    [T2Space G] {L₁ L₂ : CompletedProjectiveTensor 𝕜 E →L[𝕜] G} :
    L₁ = L₂ ↔ ∀ x : ∀ i, E i, L₁ (tprodL 𝕜 E x) = L₂ (tprodL 𝕜 E x) :=
  ⟨fun h x ↦ by rw [h], continuousLinearMap_ext⟩

private noncomputable def fromCompletionLinearIsometryEquiv (F : Type*) [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] [CompleteSpace F] :
    ((⨂[𝕜] i, E i) →L[𝕜] F) ≃ₗᵢ[𝕜] (CompletedProjectiveTensor 𝕜 E →L[𝕜] F) where
  toFun f := f.fromCompletion
  invFun g := g.comp Completion.toComplL
  map_add' f₁ f₂ := ContinuousLinearMap.fromCompletion_unique (f₁ + f₂)
    (f₁.fromCompletion + f₂.fromCompletion) fun x ↦ by simp
  map_smul' c f := by
    dsimp; exact ContinuousLinearMap.fromCompletion_unique (c • f) (c • f.fromCompletion)
      fun x ↦ by simp
  left_inv f := by ext x; simp
  right_inv g := (g.comp Completion.toComplL).fromCompletion_unique g fun _ ↦ rfl
  norm_map' f := ContinuousLinearMap.norm_fromCompletion f

variable (𝕜 E)

/-- Universal isometric linear equivalence between `ContinuousMultilinearMap 𝕜 E F` and
`CompletedProjectiveTensor 𝕜 E →L[𝕜] F` for complete `F`. -/
noncomputable def liftIsometry (F : Type*) [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [CompleteSpace F] :
    ContinuousMultilinearMap 𝕜 E F ≃ₗᵢ[𝕜] (CompletedProjectiveTensor 𝕜 E →L[𝕜] F) :=
  (PiTensorProduct.liftIsometry 𝕜 E F).trans (fromCompletionLinearIsometryEquiv F)

variable {𝕜 E}

@[simp]
theorem liftIsometry_apply_coe {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [CompleteSpace F] (T : ContinuousMultilinearMap 𝕜 E F) (z : ⨂[𝕜] i, E i) :
    liftIsometry 𝕜 E F T (z : CompletedProjectiveTensor 𝕜 E) =
      PiTensorProduct.lift T.toMultilinearMap z := by
  simp [liftIsometry, fromCompletionLinearIsometryEquiv]

/-- Evaluating `liftIsometry 𝕜 E F T` on a pure tensor `tprodL 𝕜 E x` recovers `T x`. -/
theorem liftIsometry_tprodL {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [CompleteSpace F] (T : ContinuousMultilinearMap 𝕜 E F) (x : ∀ i, E i) :
    liftIsometry 𝕜 E F T (tprodL 𝕜 E x) = T x := by simp

@[simp]
theorem liftIsometry_symm_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [CompleteSpace F] (L : CompletedProjectiveTensor 𝕜 E →L[𝕜] F) :
    (liftIsometry 𝕜 E F).symm L = L.compContinuousMultilinearMap (tprodL 𝕜 E) := by
  ext x
  change ((PiTensorProduct.liftIsometry 𝕜 E F).symm (L.comp Completion.toComplL)) x =
    (L.compContinuousMultilinearMap (tprodL 𝕜 E)) x
  rfl

/-- Postcomposition with a continuous linear operator between Banach spaces commutes with
`liftIsometry`. -/
theorem liftIsometry_comp_left {F G : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [CompleteSpace F] [NormedAddCommGroup G] [NormedSpace 𝕜 G] [CompleteSpace G]
    (S : F →L[𝕜] G) (T : ContinuousMultilinearMap 𝕜 E F) :
    liftIsometry 𝕜 E G (S.compContinuousMultilinearMap T) = S.comp (liftIsometry 𝕜 E F T) :=
  continuousLinearMap_ext fun x ↦ by simp

section Map

variable {E' : ι → Type*} [∀ i, SeminormedAddCommGroup (E' i)] [∀ i, NormedSpace 𝕜 (E' i)]

/-- Functorial continuous linear operator between completed projective tensor products induced by
`f : ∀ i, E i →L[𝕜] E' i`. -/
noncomputable def mapL (f : ∀ i, E i →L[𝕜] E' i) :
    CompletedProjectiveTensor 𝕜 E →L[𝕜] CompletedProjectiveTensor 𝕜 E' :=
  (PiTensorProduct.mapL f).completion

theorem mapL_def (f : ∀ i, E i →L[𝕜] E' i) : mapL f = (PiTensorProduct.mapL f).completion := by rfl

@[simp]
theorem mapL_coe (f : ∀ i, E i →L[𝕜] E' i) (z : ⨂[𝕜] i, E i) :
    mapL f (z : CompletedProjectiveTensor 𝕜 E) =
      (PiTensorProduct.mapL f z : CompletedProjectiveTensor 𝕜 E') :=
  ContinuousLinearMap.completion_apply_coe (PiTensorProduct.mapL f) z

/-- Functorial action of `CompletedProjectiveTensor.mapL f` on pure tensors `tprodL 𝕜 E x`. -/
theorem mapL_tprodL (f : ∀ i, E i →L[𝕜] E' i) (x : ∀ i, E i) :
    mapL f (tprodL 𝕜 E x) = tprodL 𝕜 E' (fun i ↦ f i (x i)) := by simp

/-- The operator norm of `CompletedProjectiveTensor.mapL f` is at most `∏ i, ‖f i‖`. -/
theorem norm_mapL_le (f : ∀ i, E i →L[𝕜] E' i) : ‖mapL f‖ ≤ ∏ i, ‖f i‖ := by
  rw [mapL_def, ContinuousLinearMap.norm_completion]; exact PiTensorProduct.opNorm_mapL f

/-- Multilinear precomposition with `f` corresponds under `liftIsometry` to precomposition with
`CompletedProjectiveTensor.mapL f`. -/
theorem liftIsometry_comp_mapL {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [CompleteSpace F] (f : ∀ i, E i →L[𝕜] E' i) (T : ContinuousMultilinearMap 𝕜 E' F) :
    (liftIsometry 𝕜 E' F T).comp (mapL f) =
      liftIsometry 𝕜 E F (T.compContinuousLinearMap f) :=
  continuousLinearMap_ext fun x ↦ by simp

end Map

end NontriviallyNormedField

end CompletedProjectiveTensor

end PiTensorProduct

namespace ContinuousMultilinearMap

section Basic

variable {𝕜 : Type*} {ι : Type*} [NontriviallyNormedField 𝕜]
  {E : ι → Type*} [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
  {F : Type*} [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- A continuous multilinear map `T` is compact if the image of the closed unit polydisc
`∏ i, closedBall (0 : E i) 1` has compact closure in `F`. -/
def IsCompact (T : ContinuousMultilinearMap 𝕜 E F) : Prop :=
  _root_.IsCompact (closure (T '' Set.pi Set.univ fun i ↦ Metric.closedBall (0 : E i) 1))

theorem isCompact_def (T : ContinuousMultilinearMap 𝕜 E F) :
    T.IsCompact =
      _root_.IsCompact (closure (T '' Set.pi Set.univ fun i ↦ Metric.closedBall (0 : E i) 1)) := by
  rfl

theorem isCompact_iff {T : ContinuousMultilinearMap 𝕜 E F} :
    T.IsCompact ↔
      _root_.IsCompact (closure (T '' Set.pi Set.univ fun i ↦ Metric.closedBall (0 : E i) 1)) := by
  rfl

private lemma isCompact_closure_of_subset {S K : Set F} (hK : _root_.IsCompact K) (hSK : S ⊆ K) :
    _root_.IsCompact (closure S) :=
  hK.closure.of_isClosed_subset isClosed_closure (closure_mono hSK)

/-- The zero continuous multilinear map is compact. -/
theorem isCompact_zero : (0 : ContinuousMultilinearMap 𝕜 E F).IsCompact := by
  refine isCompact_closure_of_subset (isCompact_singleton (x := (0 : F))) ?_
  rintro _ ⟨_, -, rfl⟩; simp

/-- The sum of two compact continuous multilinear maps is compact. -/
theorem IsCompact.add {T S : ContinuousMultilinearMap 𝕜 E F} (hT : T.IsCompact)
    (hS : S.IsCompact) : (T + S).IsCompact := by
  refine isCompact_closure_of_subset (_root_.IsCompact.add hT hS) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact Set.add_mem_add (subset_closure ⟨x, hx, rfl⟩) (subset_closure ⟨x, hx, rfl⟩)

/-- Scalar multiples of compact continuous multilinear maps are compact. -/
theorem IsCompact.smul {T : ContinuousMultilinearMap 𝕜 E F} (hT : T.IsCompact) (c : 𝕜) :
    (c • T).IsCompact := by
  refine isCompact_closure_of_subset (hT.image (continuous_const_smul c)) ?_
  rintro _ ⟨x, hx, rfl⟩; exact ⟨T x, subset_closure ⟨x, hx, rfl⟩, rfl⟩

/-- The negation of a compact continuous multilinear map is compact. -/
theorem IsCompact.neg {T : ContinuousMultilinearMap 𝕜 E F} (hT : T.IsCompact) :
    (-T).IsCompact := by simpa using hT.smul (-1 : 𝕜)

/-- The difference of two compact continuous multilinear maps is compact. -/
theorem IsCompact.sub {T S : ContinuousMultilinearMap 𝕜 E F} (hT : T.IsCompact)
    (hS : S.IsCompact) : (T - S).IsCompact := by rw [sub_eq_add_neg]; exact hT.add hS.neg

variable (𝕜 E F) in
/-- The `𝕜`-submodule of compact continuous multilinear maps from `E` to `F`. -/
def compactSubmodule : Submodule 𝕜 (ContinuousMultilinearMap 𝕜 E F) where
  carrier := {T | T.IsCompact}
  zero_mem' := isCompact_zero
  add_mem' hT hS := hT.add hS
  smul_mem' c _ hT := hT.smul c

@[simp]
theorem mem_compactSubmodule_iff {T : ContinuousMultilinearMap 𝕜 E F} :
    T ∈ compactSubmodule 𝕜 E F ↔ T.IsCompact := Iff.rfl

/-- Postcomposing a compact multilinear map with a continuous linear operator preserves
compactness. -/
theorem IsCompact.compContinuousLinearMap_left {G : Type*} [SeminormedAddCommGroup G]
    [NormedSpace 𝕜 G] {T : ContinuousMultilinearMap 𝕜 E F} (hT : T.IsCompact) (L : F →L[𝕜] G) :
    (L.compContinuousMultilinearMap T).IsCompact := by
  refine isCompact_closure_of_subset (hT.image L.continuous) ?_
  rintro _ ⟨x, hx, rfl⟩; exact ⟨T x, subset_closure ⟨x, hx, rfl⟩, rfl⟩

end Basic

section Finite

variable {𝕜 : Type*} {ι : Type*} [NontriviallyNormedField 𝕜] [Finite ι]
  {E : ι → Type*} [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
  {F : Type*} [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- A compact multilinear map in finitely many variables sends every product of bounded sets to a
set with compact closure. -/
theorem IsCompact.isCompact_closure_image_pi_of_isBounded {T : ContinuousMultilinearMap 𝕜 E F}
    (hT : T.IsCompact) {B : ∀ i, Set (E i)} (hB : ∀ i, Bornology.IsBounded (B i)) :
    _root_.IsCompact (closure (T '' Set.pi Set.univ B)) := by
  cases nonempty_fintype ι
  have hc : ∀ i, ∃ c : 𝕜, c ≠ 0 ∧ ∀ v ∈ B i, ‖v‖ ≤ ‖c‖ := fun i ↦ by
    obtain ⟨R, hR⟩ := (hB i).subset_closedBall 0
    obtain ⟨c, hc⟩ := NormedField.exists_lt_norm 𝕜 (max R 1)
    exact ⟨c, norm_pos_iff.mp ((lt_max_of_lt_right zero_lt_one).trans hc), fun v hv ↦
      (mem_closedBall_zero_iff.mp (hR hv)).trans ((le_max_left R 1).trans hc.le)⟩
  choose c hc_ne hc_bound using hc
  refine isCompact_closure_of_subset (hT.image (continuous_const_smul (∏ i, c i))) ?_
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨T (fun i ↦ (c i)⁻¹ • x i), subset_closure ⟨fun i ↦ (c i)⁻¹ • x i, ?_, rfl⟩, ?_⟩
  · intro i _; rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv]
    exact inv_mul_le_one_of_le₀ (hc_bound i (x i) (hx i trivial)) (norm_nonneg _)
  · dsimp only; rw [← T.map_smul_univ c]; congr with i; exact smul_inv_smul₀ (hc_ne i) (x i)

/-- A compact multilinear map sends every closed polydisc `∏ i, closedBall 0 (r i)` to a set with
compact closure. -/
theorem IsCompact.isCompact_closure_image_closedBall {T : ContinuousMultilinearMap 𝕜 E F}
    (hT : T.IsCompact) (r : ι → ℝ) :
    _root_.IsCompact (closure (T '' Set.pi Set.univ fun i ↦ Metric.closedBall (0 : E i) (r i))) :=
  hT.isCompact_closure_image_pi_of_isBounded fun _ ↦ Metric.isBounded_closedBall

/-- Precomposing a compact multilinear map with continuous linear maps preserves compactness. -/
theorem IsCompact.compContinuousLinearMap {E' : ι → Type*}
    [∀ i, SeminormedAddCommGroup (E' i)] [∀ i, NormedSpace 𝕜 (E' i)]
    {T : ContinuousMultilinearMap 𝕜 E' F} (hT : T.IsCompact) (u : ∀ i, E i →L[𝕜] E' i) :
    (T.compContinuousLinearMap u).IsCompact := by
  have hsub : (T.compContinuousLinearMap u) ''
      Set.pi Set.univ (fun i ↦ Metric.closedBall (0 : E i) 1) ⊆
      T '' Set.pi Set.univ (fun i ↦ Metric.closedBall (0 : E' i) ‖u i‖) := by
    rintro _ ⟨x, hx, rfl⟩; refine ⟨fun i ↦ u i (x i), fun i _ ↦ ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact ((u i).le_opNorm (x i)).trans
      (mul_le_of_le_one_right (norm_nonneg (u i)) (by simpa using hx i trivial))
  exact (hT.isCompact_closure_image_closedBall fun i ↦ ‖u i‖).of_isClosed_subset isClosed_closure
    (closure_mono hsub)

/-- Postcomposing any bounded multilinear map with a compact linear operator yields a compact
multilinear map. -/
theorem of_isCompactOperator_comp {G : Type*} [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
    {L : F →L[𝕜] G} (hL : IsCompactOperator L) (T : ContinuousMultilinearMap 𝕜 E F) :
    (L.compContinuousMultilinearMap T).IsCompact := by
  cases nonempty_fintype ι
  obtain ⟨K, hK, hLK⟩ := hL.image_closedBall_subset_compact ‖T‖
  refine isCompact_closure_of_subset hK ?_
  rintro _ ⟨x, hx, rfl⟩; refine hLK ⟨T x, ?_, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hx1 : ∀ i, ‖x i‖ ≤ 1 := fun i ↦ by simpa using hx i trivial
  simpa using T.le_opNorm_mul_prod_of_le hx1

/-- Over a locally compact normed field, every rank-one multilinear map `φ.smulRight y` is
compact. -/
theorem isCompact_smulRight [LocallyCompactSpace 𝕜] (φ : ContinuousMultilinearMap 𝕜 E 𝕜) (y : F) :
    (φ.smulRight y).IsCompact := by
  have hL : IsCompactOperator ((ContinuousLinearMap.id 𝕜 𝕜).smulRight y) :=
    isCompactOperator_of_locallyCompactSpace_rng ((ContinuousLinearMap.id 𝕜 𝕜).smulRight y)
  have hcomp : ((ContinuousLinearMap.id 𝕜 𝕜).smulRight y).compContinuousMultilinearMap φ =
      φ.smulRight y := by ext x; simp
  simpa [hcomp] using of_isCompactOperator_comp hL φ

/-- When `F` is complete, the set of compact multilinear maps is closed in operator norm. -/
theorem isClosed_setOf_isCompact [CompleteSpace F] :
    IsClosed {T : ContinuousMultilinearMap 𝕜 E F | T.IsCompact} := by
  cases nonempty_fintype ι
  refine isClosed_of_closure_subset fun T hT ↦ ?_
  change T.IsCompact
  rw [isCompact_iff, isCompact_iff_totallyBounded_isComplete]
  refine ⟨totallyBounded_closure.mpr (Metric.totallyBounded_iff.mpr fun ε hε ↦ ?_),
    isClosed_closure.isComplete⟩
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨S, hS, hTS⟩ := Metric.mem_closure_iff.mp hT (ε / 3) hε3
  obtain ⟨t, ht_fin, ht_cov⟩ :=
    Metric.totallyBounded_iff.mp (hS.totallyBounded.subset subset_closure) (ε / 3) hε3
  refine ⟨t, ht_fin, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hyt, hSy⟩ := Set.mem_iUnion₂.mp (ht_cov ⟨x, hx, rfl⟩)
  refine Set.mem_iUnion₂.mpr ⟨y, hyt, ?_⟩
  rw [Metric.mem_ball] at hSy ⊢
  have hx1 : ∀ i, ‖x i‖ ≤ 1 := fun i ↦ by simpa using hx i trivial
  have hdiff : dist (T x) (S x) ≤ dist T S := by
    rw [dist_eq_norm, dist_eq_norm]; simpa using (T - S).le_opNorm_mul_prod_of_le hx1
  exact (dist_triangle (T x) (S x) y).trans_lt
    ((add_lt_add (hdiff.trans_lt hTS) hSy).trans (by linarith))

/-- When `F` is complete, `compactSubmodule 𝕜 E F` is closed in `ContinuousMultilinearMap 𝕜 E F`. -/
theorem isClosed_compactSubmodule [CompleteSpace F] :
    IsClosed (compactSubmodule 𝕜 E F : Set (ContinuousMultilinearMap 𝕜 E F)) :=
  isClosed_setOf_isCompact

/-- When `F` is complete, `compactSubmodule 𝕜 E F` is a complete space. -/
instance instCompleteSpaceCompactSubmodule [CompleteSpace F] :
    CompleteSpace (compactSubmodule 𝕜 E F) := by
  cases nonempty_fintype ι
  have h_univ : IsComplete (Set.univ : Set (ContinuousMultilinearMap 𝕜 E F)) := by
    rw [← (PiTensorProduct.liftIsometry 𝕜 E F).isometry.isUniformInducing.isComplete_iff,
      Set.image_univ_of_surjective (PiTensorProduct.liftIsometry 𝕜 E F).surjective]
    exact completeSpace_iff_isComplete_univ.mp inferInstance
  have : CompleteSpace (ContinuousMultilinearMap 𝕜 E F) :=
    completeSpace_iff_isComplete_univ.mpr h_univ
  exact isClosed_compactSubmodule.completeSpace_coe

end Finite

section Pelczynski

open PiTensorProduct

private lemma smul_eval_mem_unit_polydisc {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι]
    [Nonempty ι] {E : ι → Type*} [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (T : ContinuousMultilinearMap 𝕜 E F) (c : 𝕜) (m : ∀ i, E i) :
    ∃ u ∈ Set.pi Set.univ (fun i ↦ Metric.closedBall (0 : E i) 1),
      c • T m = (algebraMap ℝ 𝕜 (‖c‖ * ∏ i, ‖m i‖)) • T u := by
  classical
  have h0 : (0 : ∀ i, E i) ∈ Set.pi Set.univ (fun i ↦ Metric.closedBall (0 : E i) 1) :=
    fun _ _ ↦ by simp
  by_cases hc : c = 0
  · subst hc; exact ⟨0, h0, by simp⟩
  by_cases hm : ∃ i, ‖m i‖ = 0
  · obtain ⟨i₀, hi₀⟩ := hm
    have hp : (∏ i, ‖m i‖) = 0 := Finset.prod_eq_zero (Finset.mem_univ i₀) hi₀
    have hTm : T m = 0 := norm_le_zero_iff.mp (by simpa [hp] using T.le_opNorm m)
    exact ⟨0, h0, by simp [hTm, hp]⟩
  push Not at hm; obtain ⟨i₀⟩ := ‹Nonempty ι›
  let v : ∀ i, E i := fun i ↦ (algebraMap ℝ 𝕜 ‖m i‖⁻¹) • m i
  let ζ : 𝕜 := c * algebraMap ℝ 𝕜 ‖c‖⁻¹
  let u : ∀ i, E i := Function.update v i₀ (ζ • v i₀)
  have hv : ∀ i, ‖v i‖ = 1 := fun i ↦ by
    rw [norm_smul, norm_algebraMap', Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (hm i)]
  have hζ : ‖ζ‖ = 1 := by
    rw [norm_mul, norm_algebraMap', Real.norm_eq_abs, abs_inv, abs_norm,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr hc)]
  refine ⟨u, fun i _ ↦ ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right]
    by_cases hi : i = i₀
    · subst hi; simp [u, norm_smul, hζ, hv]
    · simp [u, hi, hv]
  · have hm_eq : m = fun i ↦ (algebraMap ℝ 𝕜 ‖m i‖) • v i := by
      ext i; simp only [v, smul_smul, ← map_mul, mul_inv_cancel₀ (hm i), map_one, one_smul]
    have hc_eq : c = ζ * algebraMap ℝ 𝕜 ‖c‖ := by
      simp only [ζ, mul_assoc, ← map_mul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hc), map_one,
        mul_one]
    calc
      c • T m = (ζ * algebraMap ℝ 𝕜 ‖c‖) • ((∏ i, algebraMap ℝ 𝕜 ‖m i‖) • T v) := by
        rw [← hc_eq, ← T.map_smul_univ, ← hm_eq]
      _ = (algebraMap ℝ 𝕜 (‖c‖ * ∏ i, ‖m i‖)) • (ζ • T v) := by
        rw [← map_prod, smul_smul, smul_smul]; congr 1; rw [map_mul]; ring
      _ = (algebraMap ℝ 𝕜 (‖c‖ * ∏ i, ‖m i‖)) • T u := by simp [u]

private lemma sum_fin_getElem_map {α β : Type*} [AddCommMonoid β] (l : List α) (f : α → β) :
    (∑ j : Fin l.length, f l[j]) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.length_cons, Fin.sum_univ_succ, Fin.getElem_fin, Fin.val_zero,
      List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ, List.map_cons, List.sum_cons]
    exact congrArg (f hd + ·) (by simpa only [Fin.getElem_fin] using ih)

private lemma list_weighted_sum_mem_two_smul_absConvex {F : Type*} [AddCommGroup F] [Module ℝ F]
    {K : Set F} (hK : AbsConvex ℝ K) (h0 : (0 : F) ∈ K) (l : List (ℝ × F))
    (hl : ∀ p ∈ l, 0 ≤ p.1 ∧ p.2 ∈ K) (hsum : (l.map Prod.fst).sum ≤ 2) :
    (l.map fun p ↦ p.1 • p.2).sum ∈ (2 : ℝ) • K := by
  let a : Fin l.length → ℝ := fun j ↦ l[j].1 / 2
  let y : Fin l.length → F := fun j ↦ l[j].2
  have ha : ∀ j, 0 ≤ a j := fun j ↦ by have := (hl l[j] (List.getElem_mem _)).1; positivity
  have hy : ∀ j, y j ∈ K := fun j ↦ (hl l[j] (List.getElem_mem _)).2
  have hasum : ∑ j, a j ≤ 1 := by
    have h1 := sum_fin_getElem_map l Prod.fst
    have h2 : ∑ j, a j = (∑ j : Fin l.length, l[j].1) / 2 := by simp only [a, Finset.sum_div]
    linarith
  have hsub : ∑ j, a j • y j ∈ K := by
    set s : ℝ := ∑ j, a j
    have hs0 : 0 ≤ s := Finset.sum_nonneg fun j _ ↦ ha j
    rcases hs0.eq_or_lt with hs_eq | hs_pos
    · have haj : ∀ j, a j = 0 := fun j ↦ le_antisymm
        ((Finset.single_le_sum (fun k _ ↦ ha k) (Finset.mem_univ j)).trans hs_eq.symm.le) (ha j)
      simpa [haj] using h0
    · have hb_sum : ∑ j, a j / s = 1 := by rw [← Finset.sum_div, div_self hs_pos.ne']
      have hu : ∑ j, (a j / s) • y j ∈ K :=
        hK.2.sum_mem (fun j _ ↦ div_nonneg (ha j) hs_pos.le) hb_sum fun j _ ↦ hy j
      have h_eq : ∑ j, a j • y j = s • ∑ j, (a j / s) • y j := by
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_smul, mul_div_cancel₀ _ hs_pos.ne']
      rw [h_eq]
      exact hK.1 s (by rw [Real.norm_eq_abs, abs_of_nonneg hs0]; exact hasum)
        (Set.smul_mem_smul_set hu)
  refine ⟨∑ j, a j • y j, hsub, ?_⟩
  simp only [Finset.smul_sum]; rw [← sum_fin_getElem_map l fun p ↦ p.1 • p.2]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; simp only [a, y, smul_smul]; ring_nf

/-- **Pełczyński's Linearization Theorem**: Over `ℝ` or `ℂ`, a continuous multilinear map into a
Banach space `F` is compact iff its projective tensor linearization is compact. -/
theorem isCompact_iff_isCompactOperator_liftIsometry {𝕜 : Type*} [RCLike 𝕜] {ι : Type*}
    [Fintype ι] {E : ι → Type*} [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    (T : ContinuousMultilinearMap 𝕜 E F) :
    T.IsCompact ↔ IsCompactOperator (CompletedProjectiveTensor.liftIsometry 𝕜 E F T) := by
  refine ⟨fun hT ↦ ?_, fun hL ↦ ?_⟩
  · by_cases hι : Nonempty ι
    · let instRealF : NormedSpace ℝ F := NormedSpace.restrictScalars ℝ 𝕜 F
      let instTowerF : IsScalarTower ℝ 𝕜 F := ⟨fun r c x ↦ by
        change (r • c) • x = (algebraMap ℝ 𝕜 r) • (c • x); rw [Algebra.smul_def, mul_smul]⟩
      let S : Set F := T '' Set.pi Set.univ fun i ↦ Metric.closedBall (0 : E i) 1
      let K : Set F := closedAbsConvexHull ℝ S
      have hK_c : _root_.IsCompact K :=
        isCompact_closedAbsConvexHull_of_totallyBounded (hT.totallyBounded.subset subset_closure)
      let K₂ : Set F := (2 : ℝ) • K
      have hK₂_c : _root_.IsCompact K₂ := by
        simpa [K₂, Set.image_smul] using hK_c.image (continuous_const_smul (2 : ℝ))
      have h0K : (0 : F) ∈ K := by
        have : Nonempty S := Set.Nonempty.to_subtype ⟨T 0, 0, fun _ _ ↦ by simp, rfl⟩
        exact absConvexHull_subset_closedAbsConvexHull (zero_mem_absConvexHull (𝕜 := ℝ) (s := S))
      let L := CompletedProjectiveTensor.liftIsometry 𝕜 E F T
      have h_alg : ∀ z : ⨂[𝕜] i, E i, ‖z‖ < 2 → L (z : CompletedProjectiveTensor 𝕜 E) ∈ K₂ := by
        intro z hz; rw [PiTensorProduct.norm_def] at hz
        obtain ⟨⟨p, hp⟩, hp_lt⟩ := exists_lt_of_ciInf_lt hz
        have h_eval : L (z : CompletedProjectiveTensor 𝕜 E) =
            (p.toList.map fun y ↦ y.1 • T y.2).sum := by
          rw [CompletedProjectiveTensor.liftIsometry_apply_coe,
            ← (PiTensorProduct.mem_lifts_iff z p).mp hp, map_list_sum, List.map_map]
          exact congrArg List.sum (List.map_congr_left fun y _ ↦ by simp)
        choose u hu_mem hu_eq using fun y : 𝕜 × (∀ i, E i) ↦
          smul_eval_mem_unit_polydisc T y.1 y.2
        let lR : List (ℝ × F) := p.toList.map fun y ↦ (‖y.1‖ * ∏ i, ‖y.2 i‖, T (u y))
        have hlR : ∀ q ∈ lR, 0 ≤ q.1 ∧ q.2 ∈ K := by
          intro q hq; obtain ⟨y, -, rfl⟩ := List.mem_map.mp hq
          exact ⟨by positivity, subset_closedAbsConvexHull ⟨u y, hu_mem y, rfl⟩⟩
        have hsumR : (lR.map Prod.fst).sum ≤ 2 := by
          have heq : (lR.map Prod.fst).sum = projectiveSeminormAux p := by
            simp [lR, projectiveSeminormAux, Function.comp_def]
          exact heq.trans_le hp_lt.le
        convert list_weighted_sum_mem_two_smul_absConvex absConvex_convexClosedHull h0K lR hlR
          hsumR using 1
        rw [h_eval]; simp only [lR, List.map_map, Function.comp_def]
        refine congrArg List.sum (List.map_congr_left fun y _ ↦ ?_)
        rw [hu_eq y]; exact (algebraMap_smul 𝕜 (‖y.1‖ * ∏ i, ‖y.2 i‖) (T (u y))).symm
      have h_ball : Metric.ball (0 : CompletedProjectiveTensor 𝕜 E) 2 ⊆ L ⁻¹' K₂ := by
        have h_cl : IsClosed (L ⁻¹' K₂) := hK₂_c.isClosed.preimage L.continuous
        intro w hw; rw [← h_cl.closure_eq, mem_closure_iff]; intro U hU hwU
        obtain ⟨_, ⟨hw_U, hw_ball⟩, z, rfl⟩ :=
          Completion.denseRange_coe.inter_open_nonempty (U ∩ Metric.ball 0 2)
            (hU.inter Metric.isOpen_ball) ⟨w, hwU, hw⟩
        exact ⟨(z : CompletedProjectiveTensor 𝕜 E), hw_U,
          h_alg z (by simpa [Metric.mem_ball, dist_zero_right] using hw_ball)⟩
      exact ⟨K₂, hK₂_c, Filter.mem_of_superset (Metric.ball_mem_nhds 0 zero_lt_two) h_ball⟩
    · rw [not_nonempty_iff] at hι
      have hT_eq : ((ContinuousLinearMap.id 𝕜 𝕜).smulRight (T 0)).compContinuousMultilinearMap
          (constOfIsEmpty 𝕜 E (1 : 𝕜)) = T := by
        ext x; simpa using congrArg T (Subsingleton.elim 0 x)
      rw [← hT_eq, CompletedProjectiveTensor.liftIsometry_comp_left, ContinuousLinearMap.coe_comp]
      have : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
      exact (isCompactOperator_of_locallyCompactSpace_dom
        (CompletedProjectiveTensor.liftIsometry 𝕜 E 𝕜 (constOfIsEmpty 𝕜 E (1 : 𝕜)))).clm_comp _
  · have hT_eq : T = (CompletedProjectiveTensor.liftIsometry 𝕜 E F).symm
        (CompletedProjectiveTensor.liftIsometry 𝕜 E F T) := by simp
    rw [hT_eq, CompletedProjectiveTensor.liftIsometry_symm_apply]
    exact of_isCompactOperator_comp hL (CompletedProjectiveTensor.tprodL 𝕜 E)

universe u v w

/-- **Pełczyński's Factorization Characterization (`ℒ_K = 𝒦 ∘ ℒ`)**: Over `ℝ` or `ℂ`, a continuous
multilinear map into a Banach space `F` is compact iff it factors through a Banach space `G` via a
compact linear operator `L : G →L[𝕜] F`. -/
theorem isCompact_iff_exists_isCompactOperator_comp {𝕜 : Type u} [RCLike 𝕜] {ι : Type v}
    [Finite ι] {E : ι → Type w} [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    (T : ContinuousMultilinearMap 𝕜 E F) :
    T.IsCompact ↔
      ∃ (G : Type (max u v w)) (_ : NormedAddCommGroup G) (_ : NormedSpace 𝕜 G)
        (_ : CompleteSpace G) (A : ContinuousMultilinearMap 𝕜 E G) (L : G →L[𝕜] F),
        IsCompactOperator L ∧ T = L.compContinuousMultilinearMap A := by
  cases nonempty_fintype ι
  refine ⟨fun hT ↦ ⟨CompletedProjectiveTensor 𝕜 E, inferInstance, inferInstance, inferInstance,
    CompletedProjectiveTensor.tprodL 𝕜 E, CompletedProjectiveTensor.liftIsometry 𝕜 E F T,
    (isCompact_iff_isCompactOperator_liftIsometry T).mp hT, ?_⟩, ?_⟩
  · rw [← CompletedProjectiveTensor.liftIsometry_symm_apply]; simp
  · rintro ⟨G, _, _, _, A, L, hL, rfl⟩; exact of_isCompactOperator_comp hL A

end Pelczynski

section Counterexample

/-- Over a locally compact normed field, scalar algebra multiplication tensored with `y : F` is
compact. -/
theorem isCompact_mkPiAlgebra_smulRight {𝕜 ι F : Type*} [NontriviallyNormedField 𝕜]
    [LocallyCompactSpace 𝕜] [Fintype ι] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] (y : F) :
    ((ContinuousMultilinearMap.mkPiAlgebra 𝕜 ι 𝕜).smulRight y).IsCompact :=
  isCompact_smulRight (ContinuousMultilinearMap.mkPiAlgebra 𝕜 ι 𝕜) y

private lemma memℓp_coordMul_one (x y : lp (fun _ : ℕ ↦ ℝ) 1) :
    Memℓp (fun n ↦ x n * y n) 1 := by
  have h1 : (0 : ℝ) < (1 : ℝ≥0∞).toReal := by simp
  refine memℓp_gen (Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    ((‖y‖ • x).2.summable h1))
  simp only [ENNReal.toReal_one, Real.rpow_one, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    norm_mul, Real.norm_of_nonneg (norm_nonneg y)]
  rw [mul_comm ‖x n‖ ‖y n‖]
  exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm one_ne_zero y n) (norm_nonneg (x n))

private def coordMulLpOneBilin :
    (Fin 2 → lp (fun _ : ℕ ↦ ℝ) 1) →ₘₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 1 where
  toFun m := ⟨fun n ↦ m 0 n * m 1 n, memℓp_coordMul_one (m 0) (m 1)⟩
  map_update_add' m i u v := by
    ext n; rw [lp.coeFn_add, Pi.add_apply]; fin_cases i <;> simp [add_mul, mul_add]
  map_update_smul' m i c u := by
    ext n; fin_cases i <;> simp [mul_assoc, mul_left_comm]

/-- Coordinatewise multiplication `(x, y) ↦ (n ↦ x n * y n)` on `ℓ¹(ℕ, ℝ)` as a continuous
bilinear map of norm `1`. -/
noncomputable def coordMulLpOne :
    ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ lp (fun _ : ℕ ↦ ℝ) 1) (lp (fun _ : ℕ ↦ ℝ) 1) :=
  coordMulLpOneBilin.mkContinuous 1 fun m ↦ by
    have hle : ‖coordMulLpOneBilin m‖ ≤ ‖‖m 1‖ • m 0‖ := lp.norm_mono one_ne_zero fun n ↦ by
      simp only [coordMulLpOneBilin, MultilinearMap.coe_mk, lp.coeFn_smul, Pi.smul_apply,
        smul_eq_mul, norm_mul, Real.norm_of_nonneg (norm_nonneg (m 1))]
      rw [mul_comm ‖m 0 n‖ ‖m 1 n‖]
      exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm one_ne_zero (m 1) n)
        (norm_nonneg (m 0 n))
    calc
      ‖coordMulLpOneBilin m‖ ≤ ‖‖m 1‖ • m 0‖ := hle
      _ ≤ ‖m 1‖ * ‖m 0‖ := by simpa [Real.norm_eq_abs, abs_norm] using norm_smul_le ‖m 1‖ (m 0)
      _ = 1 * ∏ i : Fin 2, ‖m i‖ := by rw [Fin.prod_univ_two]; ring

@[simp]
theorem coordMulLpOne_apply (m : Fin 2 → lp (fun _ : ℕ ↦ ℝ) 1) (n : ℕ) :
    coordMulLpOne m n = m 0 n * m 1 n := by rfl

/-- Coordinatewise multiplication on `ℓ¹(ℕ, ℝ)` has operator norm `1`. -/
theorem norm_coordMulLpOne : ‖coordMulLpOne‖ = 1 := by
  refine le_antisymm (MultilinearMap.mkContinuous_norm_le _ zero_le_one _) ?_
  let e0 : lp (fun _ : ℕ ↦ ℝ) 1 := lp.single 1 0 (1 : ℝ)
  have he0 : coordMulLpOne (fun _ ↦ e0) = e0 := by ext n; by_cases hn : n = 0 <;> simp [e0, hn]
  simpa [he0, e0] using coordMulLpOne.le_opNorm (fun _ ↦ e0)

/-- Coordinatewise multiplication on `ℓ¹(ℕ, ℝ)` is bounded of norm `1` yet not compact. -/
theorem not_isCompact_coordMulLpOne : ¬ coordMulLpOne.IsCompact := by
  intro hK
  let e : ℕ → lp (fun _ : ℕ ↦ ℝ) 1 := fun n ↦ lp.single 1 n (1 : ℝ)
  have he_mem : ∀ n : ℕ, e n ∈ closure
      (coordMulLpOne '' Set.pi Set.univ fun _ ↦ Metric.closedBall 0 1) := fun n ↦ by
    refine subset_closure ⟨fun _ ↦ e n, fun _ _ ↦ by simp [e], ?_⟩
    ext k; by_cases hk : k = n <;> simp [e, hk]
  obtain ⟨_, -, φ, hφ, h_tendsto⟩ := hK.isSeqCompact he_mem
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp h_tendsto.cauchySeq 1 zero_lt_one
  have hdist_lt : dist (e (φ N)) (e (φ (N + 1))) < 1 := hN N le_rfl (N + 1) (Nat.le_succ N)
  have hne : φ N ≠ φ (N + 1) := (hφ (Nat.lt_succ_self N)).ne
  have hdist_ge : (1 : ℝ) ≤ dist (e (φ N)) (e (φ (N + 1))) := by
    rw [dist_eq_norm]
    have heval : ‖(e (φ N) - e (φ (N + 1))) (φ N)‖ = 1 := by simp [e, Pi.single_eq_of_ne hne]
    rw [← heval]; exact lp.norm_apply_le_norm one_ne_zero (e (φ N) - e (φ (N + 1))) (φ N)
  linarith

end Counterexample

end ContinuousMultilinearMap
