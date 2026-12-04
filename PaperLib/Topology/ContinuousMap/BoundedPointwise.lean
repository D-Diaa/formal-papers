module

public import PaperLib.Topology.ContinuousMap.PointwiseConvergence
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Topology.UniformSpace.Equiv

import Mathlib.LinearAlgebra.Lagrange

/-!
# Bounded Continuous Functions and Continuous Linear Functionals in Pointwise Convergence

This module develops the linear subspace $C_p^*(X)$ of bounded continuous real-valued functions
inside $C_p(X, \mathbb{R})$, density properties of subspaces in $C_p(X, \mathbb{R})$ and
$\mathbb{R}^X$, supports and finite-support representations of continuous linear functionals,
continuous linear extensions to $\mathbb{R}^X$, and extensions of continuous linear surjections
and uniform equivalences.

## Main declarations

* `PointwiseContinuousMap.boundedSubmodule`, `PointwiseContinuousMap.boundedSubmodule_def`,
  `PointwiseContinuousMap.mem_boundedSubmodule_iff`,
  `PointwiseContinuousMap.mem_boundedSubmodule_iff_exists_abs_le`,
  `PointwiseContinuousMap.const_mem_boundedSubmodule`: the linear subspace
  $C_p^*(X) \le C_p(X, \mathbb{R})$ of bounded continuous real-valued functions.
* `PointwiseContinuousMap.FunctionSpaceChoice`,
  `PointwiseContinuousMap.functionSpaceSubmodule`,
  `PointwiseContinuousMap.functionSpaceSubmodule_continuous`,
  `PointwiseContinuousMap.functionSpaceSubmodule_boundedContinuous`: selector between
  $C_p(X, \mathbb{R})$ and $C_p^*(X)$.
* `PointwiseContinuousMap.dense_boundedSubmodule`,
  `PointwiseContinuousMap.dense_functionSpaceSubmodule`,
  `PointwiseContinuousMap.denseRange_coeFn`,
  `PointwiseContinuousMap.denseRange_coeFn_of_dense`: density of $C_p^*(X)$ in $C_p(X, \mathbb{R})$
  and density in $\mathbb{R}^X$ of dense subspaces of $C_p(X, \mathbb{R})$ and $C_p^*(X)$ for
  Tychonoff spaces.
* `PointwiseContinuousMap.functionalSupport`, `PointwiseContinuousMap.functionalSupport_def`,
  `PointwiseContinuousMap.mem_functionalSupport_iff`,
  `PointwiseContinuousMap.mem_functionalSupport_iff_nhds`: support of a functional on a linear
  subspace of $C_p(X, \mathbb{R})$.
* `PointwiseContinuousMap.exists_finset_linear_representation`,
  `PointwiseContinuousMap.exists_finset_linear_representation_of_bump`,
  `PointwiseContinuousMap.exists_finset_linear_representation_functionSpaceSubmodule`,
  `PointwiseContinuousMap.not_forall_functionalSupport_eq_of_denseRange`,
  `PointwiseContinuousMap.eq_of_sum_eq_on_dense`: finite-support representation, support
  identities and sharpness counterexample on polynomials, and uniqueness on dense subspaces.
* `PointwiseContinuousMap.continuousLinearExtension`,
  `PointwiseContinuousMap.continuousLinearExtension_apply_coe`,
  `PointwiseContinuousMap.continuousLinearExtension_unique`,
  `PointwiseContinuousMap.exists_finset_continuousLinearExtension`,
  `PointwiseContinuousMap.functionalSupport_continuousLinearExtension`,
  `PointwiseContinuousMap.functionalSupport_continuousLinearExtension_eq_of_bump`,
  `PointwiseContinuousMap.functionalSupport_continuousLinearExtension_functionSpaceSubmodule`,
  `PointwiseContinuousMap.exists_continuousLinear_surjective_extension`,
  `PointwiseContinuousMap.exists_uniformEquiv_extension`: continuous linear extensions to
  $\mathbb{R}^X$ with preserved finite support, surjective continuous linear extensions, and
  uniform equivalence extensions.
-/

@[expose] public section

open Filter Function Set Topology
open scoped Topology Uniformity

namespace PointwiseContinuousMap

lemma continuous_finset_sum_eval {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert i s hi ih =>
    have hEq : (fun a ↦ ∑ j ∈ insert i s, f j a) = fun a ↦ f i a + ∑ j ∈ s, f j a := by
      ext a
      rw [Finset.sum_insert hi]
    rw [hEq]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

section BoundedSubmodule

variable (X : Type*) [TopologicalSpace X]

/-- The linear subspace $C_p^*(X) \le C_p(X, \mathbb{R})$ of bounded continuous real-valued
functions on $X$. -/
def boundedSubmodule : Submodule ℝ (PointwiseContinuousMap X ℝ) where
  carrier := {f : PointwiseContinuousMap X ℝ | Bornology.IsBounded (Set.range f)}
  zero_mem' := by
    change Bornology.IsBounded (Set.range (0 : PointwiseContinuousMap X ℝ))
    exact Bornology.isBounded_singleton.subset (by rintro _ ⟨x, rfl⟩; rfl)
  add_mem' {f g} hf hg := by
    change Bornology.IsBounded (Set.range f) at hf
    change Bornology.IsBounded (Set.range g) at hg
    change Bornology.IsBounded (Set.range (f + g))
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ)] at hf hg ⊢
    obtain ⟨Cf, hCf⟩ := hf
    obtain ⟨Cg, hCg⟩ := hg
    refine ⟨Cf + Cg, ?_⟩
    rintro _ ⟨x, rfl⟩
    have hfx : |f x| ≤ Cf := by simpa [Real.dist_eq] using hCf ⟨x, rfl⟩
    have hgx : |g x| ≤ Cg := by simpa [Real.dist_eq] using hCg ⟨x, rfl⟩
    simpa [Real.dist_eq] using (abs_add_le (f x) (g x)).trans (add_le_add hfx hgx)
  smul_mem' r {f} hf := by
    change Bornology.IsBounded (Set.range f) at hf
    change Bornology.IsBounded (Set.range (r • f))
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ)] at hf ⊢
    obtain ⟨Cf, hCf⟩ := hf
    refine ⟨|r| * Cf, ?_⟩
    rintro _ ⟨x, rfl⟩
    have hfx : |f x| ≤ Cf := by simpa [Real.dist_eq] using hCf ⟨x, rfl⟩
    simpa [Real.dist_eq, abs_mul] using mul_le_mul_of_nonneg_left hfx (abs_nonneg r)

/-- Definitional unfolding of `PointwiseContinuousMap.boundedSubmodule`. -/
theorem boundedSubmodule_def :
    (boundedSubmodule X : Set (PointwiseContinuousMap X ℝ)) =
      {f : PointwiseContinuousMap X ℝ | Bornology.IsBounded (Set.range f)} :=
  rfl

variable {X} in
/-- Membership characterization for `PointwiseContinuousMap.boundedSubmodule`. -/
@[simp, grind =]
theorem mem_boundedSubmodule_iff {f : PointwiseContinuousMap X ℝ} :
    f ∈ boundedSubmodule X ↔ Bornology.IsBounded (Set.range f) :=
  Iff.rfl

variable {X} in
/-- Uniform-bound characterization of membership in `PointwiseContinuousMap.boundedSubmodule`. -/
theorem mem_boundedSubmodule_iff_exists_abs_le {f : PointwiseContinuousMap X ℝ} :
    f ∈ boundedSubmodule X ↔ ∃ C : ℝ, ∀ x : X, |f x| ≤ C := by
  rw [mem_boundedSubmodule_iff, Metric.isBounded_iff_subset_closedBall (0 : ℝ)]
  refine ⟨fun ⟨C, hC⟩ ↦ ⟨C, fun x ↦ ?_⟩, fun ⟨C, hC⟩ ↦ ⟨C, ?_⟩⟩
  · simpa [Real.dist_eq] using hC ⟨x, rfl⟩
  · rintro _ ⟨x, rfl⟩
    simpa [Real.dist_eq] using hC x

/-- Every constant function belongs to `PointwiseContinuousMap.boundedSubmodule X`. -/
theorem const_mem_boundedSubmodule (r : ℝ) : const X r ∈ boundedSubmodule X :=
  mem_boundedSubmodule_iff_exists_abs_le.mpr ⟨|r|, fun _ ↦ le_rfl⟩

/-- Choice between the full space $C_p(X, \mathbb{R})$ and the bounded subspace $C_p^*(X)$. -/
inductive FunctionSpaceChoice
  | continuous
  | boundedContinuous
  deriving DecidableEq, Repr, Inhabited

/-- The submodule of $C_p(X, \mathbb{R})$ selected by `FunctionSpaceChoice`. -/
def functionSpaceSubmodule : FunctionSpaceChoice → Submodule ℝ (PointwiseContinuousMap X ℝ)
  | .continuous => ⊤
  | .boundedContinuous => boundedSubmodule X

/-- Definitional equation for `functionSpaceSubmodule X .continuous`. -/
@[simp, grind =]
theorem functionSpaceSubmodule_continuous :
    functionSpaceSubmodule X .continuous = ⊤ :=
  rfl

/-- Definitional equation for `functionSpaceSubmodule X .boundedContinuous`. -/
@[simp, grind =]
theorem functionSpaceSubmodule_boundedContinuous :
    functionSpaceSubmodule X .boundedContinuous = boundedSubmodule X :=
  rfl

end BoundedSubmodule

section Density

private lemma exists_mem_boundedSubmodule_bump {X : Type*} [TopologicalSpace X] [T35Space X]
    (x : X) {K : Set X} (hK : IsClosed K) (hxK : x ∉ K) :
    ∃ f : PointwiseContinuousMap X ℝ,
      f ∈ boundedSubmodule X ∧ f x = 1 ∧ ∀ z ∈ K, f z = 0 := by
  obtain ⟨g, hg_cont, hgx, hgK⟩ := CompletelyRegularSpace.completely_regular x K hK hxK
  refine ⟨ofContinuousMap ⟨fun z ↦ 1 - (g z : ℝ),
    continuous_const.sub (continuous_subtype_val.comp hg_cont)⟩, ?_, ?_, ?_⟩
  · rw [mem_boundedSubmodule_iff, Metric.isBounded_iff_subset_closedBall (0 : ℝ)]
    refine ⟨1, ?_⟩
    rintro _ ⟨z, rfl⟩
    simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero, ofContinuousMap_apply,
      ContinuousMap.coe_mk]
    have h0 : (0 : ℝ) ≤ (g z : ℝ) := (g z).2.1
    have h1 : (g z : ℝ) ≤ 1 := (g z).2.2
    rw [abs_le]
    constructor <;> linarith
  · simp [hgx]
  · intro z hz
    have hgz : g z = 1 := hgK hz
    simp [hgz]

private lemma exists_mem_boundedSubmodule_eqOn_finset {X : Type*} [TopologicalSpace X] [T35Space X]
    (S : Finset X) (φ : X → ℝ) :
    ∃ f : PointwiseContinuousMap X ℝ, f ∈ boundedSubmodule X ∧ ∀ x ∈ S, f x = φ x := by
  classical
  have hBump : ∀ x : X, ∃ b : PointwiseContinuousMap X ℝ,
      b ∈ boundedSubmodule X ∧ b x = 1 ∧ ∀ y ∈ S, y ≠ x → b y = 0 := by
    intro x
    obtain ⟨b, hb_mem, hbx, hbK⟩ :=
      exists_mem_boundedSubmodule_bump x (S.erase x).finite_toSet.isClosed (by simp)
    exact ⟨b, hb_mem, hbx, fun y hy hyx ↦
      hbK y (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hyx, hy⟩))⟩
  choose b hb_mem hbx hby using hBump
  let term : X → PointwiseContinuousMap X ℝ := fun x ↦ φ x • b x
  let sumT : Finset X → PointwiseContinuousMap X ℝ := fun T ↦ ∑ x ∈ T, term x
  refine ⟨sumT S, (boundedSubmodule X).sum_mem fun x _ ↦
    (boundedSubmodule X).smul_mem (φ x) (hb_mem x), fun y hy ↦ ?_⟩
  have hEval : ∀ (T : Finset X) (z : X), sumT T z = ∑ x ∈ T, φ x * b x z := by
    intro T z
    induction T using Finset.induction_on with
    | empty => simp [sumT]
    | @insert a T ha ih =>
      have hIns1 : ∑ x ∈ insert a T, term x = term a + ∑ x ∈ T, term x := Finset.sum_insert ha
      have hIns2 : ∑ x ∈ insert a T, φ x * b x z = φ a * b a z + ∑ x ∈ T, φ x * b x z :=
        Finset.sum_insert ha
      simp only [sumT] at ih ⊢
      rw [hIns1, add_apply, ih, hIns2]
      simp [term]
  rw [hEval S y]
  have hSingle : ∑ x ∈ S, φ x * b x y = φ y * b y y :=
    Finset.sum_eq_single y (fun x _ hxy ↦ by simp [hby x y hy hxy.symm])
      (fun hy' ↦ absurd hy hy')
  rw [hSingle, hbx y, mul_one]

/-- The bounded continuous function submodule $C_p^*(X)$ is dense in $C_p(X, \mathbb{R})$. -/
theorem dense_boundedSubmodule {X : Type*} [TopologicalSpace X] :
    Dense (boundedSubmodule X : Set (PointwiseContinuousMap X ℝ)) := by
  rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
  intro f
  rw [mem_closure_iff_nhds]
  intro U hU
  rw [isInducing_coeFn.nhds_eq_comap, Filter.mem_comap] at hU
  obtain ⟨V, hV, hVU⟩ := hU
  rw [nhds_pi, Filter.mem_pi'] at hV
  obtain ⟨S, t, ht, htV⟩ := hV
  have hball : ∀ x ∈ S, ∃ δ > 0, Metric.ball (f x) δ ⊆ t x := fun x _ ↦
    Metric.mem_nhds_iff.mp (ht x)
  choose δ hδ_pos hδ_sub using hball
  let M : ℝ := 1 + ∑ x ∈ S, |f x|
  have hM_nonneg : 0 ≤ M := add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hM_bound : ∀ x ∈ S, |f x| ≤ M := fun x hx ↦
    (Finset.single_le_sum (fun y _ ↦ abs_nonneg (f y)) hx).trans (by linarith)
  let g : PointwiseContinuousMap X ℝ :=
    ofContinuousMap ⟨fun x ↦ max (-M) (min M (f x)),
      continuous_const.max (continuous_const.min f.continuous)⟩
  have hg_mem : g ∈ (boundedSubmodule X : Set (PointwiseContinuousMap X ℝ)) := by
    rw [SetLike.mem_coe, mem_boundedSubmodule_iff,
      Metric.isBounded_iff_subset_closedBall (0 : ℝ)]
    refine ⟨M, ?_⟩
    rintro _ ⟨x, rfl⟩
    simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero, ofContinuousMap_apply,
      ContinuousMap.coe_mk, g]
    exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  refine ⟨g, hVU (htV fun x hx ↦ hδ_sub x hx ?_), hg_mem⟩
  have hgx : g x = f x := by
    have h1 : -M ≤ f x := neg_le_of_abs_le (hM_bound x hx)
    have h2 : f x ≤ M := le_of_abs_le (hM_bound x hx)
    simp [g, min_eq_right h2, max_eq_right h1]
  simp [hgx, hδ_pos x hx]

/-- For every choice `c : FunctionSpaceChoice`, `functionSpaceSubmodule X c` is dense in
`PointwiseContinuousMap X ℝ`. -/
theorem dense_functionSpaceSubmodule {X : Type*} [TopologicalSpace X]
    (c : FunctionSpaceChoice) :
    Dense (functionSpaceSubmodule X c : Set (PointwiseContinuousMap X ℝ)) := by
  cases c
  · simp
  · exact dense_boundedSubmodule

/-- For any Tychonoff space `X`, the evaluation inclusion `C_p(X, ℝ) → (X → ℝ)` has dense
range. -/
theorem denseRange_coeFn {X : Type*} [TopologicalSpace X] [T35Space X] :
    DenseRange (DFunLike.coe : PointwiseContinuousMap X ℝ → (X → ℝ)) := by
  rw [denseRange_iff_closure_range, Set.eq_univ_iff_forall]
  intro φ
  rw [mem_closure_iff_nhds]
  intro U hU
  rw [nhds_pi, Filter.mem_pi'] at hU
  obtain ⟨S, t, ht, htU⟩ := hU
  have hball : ∀ x ∈ S, ∃ δ > 0, Metric.ball (φ x) δ ⊆ t x := fun x _ ↦
    Metric.mem_nhds_iff.mp (ht x)
  choose δ hδ_pos hδ_sub using hball
  obtain ⟨f, _, hf_eq⟩ := exists_mem_boundedSubmodule_eqOn_finset S φ
  refine ⟨f, htU fun x hx ↦ hδ_sub x hx ?_, ⟨f, rfl⟩⟩
  simp [hf_eq x hx, hδ_pos x hx]

/-- For a Tychonoff space `X`, any submodule `E ≤ functionSpaceSubmodule X c` that is dense in
`functionSpaceSubmodule X c` has dense range in the product space `X → ℝ`. -/
theorem denseRange_coeFn_of_dense {X : Type*} [TopologicalSpace X] [T35Space X]
    {c : FunctionSpaceChoice} {E : Submodule ℝ (PointwiseContinuousMap X ℝ)}
    (hEc : E ≤ functionSpaceSubmodule X c)
    (hEd : DenseRange (Submodule.subtype (E.comap (functionSpaceSubmodule X c).subtype))) :
    DenseRange (fun f : E ↦ (f : X → ℝ)) := by
  let F := functionSpaceSubmodule X c
  let ι₁ : ↥(E.comap F.subtype) → ↥F := Submodule.subtype (E.comap F.subtype)
  let ι₂ : ↥F → PointwiseContinuousMap X ℝ := Subtype.val
  let ι₃ : PointwiseContinuousMap X ℝ → (X → ℝ) := DFunLike.coe
  have h2 : DenseRange ι₂ := by
    simpa [DenseRange, ι₂, Subtype.range_coe] using dense_functionSpaceSubmodule (X := X) c
  have h123 : DenseRange (ι₃ ∘ (ι₂ ∘ ι₁)) :=
    (denseRange_coeFn.comp h2 continuous_coeFn).comp hEd
      (continuous_coeFn.comp continuous_subtype_val)
  have hRange : Set.range (ι₃ ∘ (ι₂ ∘ ι₁)) = Set.range (fun f : E ↦ (f : X → ℝ)) := by
    ext φ
    simp only [Set.mem_range, Function.comp_apply, Subtype.exists]
    refine ⟨fun ⟨f, hfF, hfE, hφ⟩ ↦ ⟨f, hfE, hφ⟩, fun ⟨f, hfE, hφ⟩ ↦ ⟨f, hEc hfE, hfE, hφ⟩⟩
  simpa [DenseRange, hRange] using h123

end Density

section FunctionalSupport

/-- The support of a functional `ℓ : E → ℝ` on a linear subspace `E ≤ C_p(X, ℝ)`. -/
def functionalSupport (X : Type*) [TopologicalSpace X]
    {E : Submodule ℝ (PointwiseContinuousMap X ℝ)} (ℓ : E → ℝ) : Set X :=
  {x : X | ∀ U : Set X, IsOpen U → x ∈ U → ∃ f : E, (∀ z ∉ U, (f : X → ℝ) z = 0) ∧ ℓ f ≠ 0}

/-- Definitional unfolding of `PointwiseContinuousMap.functionalSupport`. -/
theorem functionalSupport_def (X : Type*) [TopologicalSpace X]
    {E : Submodule ℝ (PointwiseContinuousMap X ℝ)} (ℓ : E → ℝ) :
    functionalSupport X ℓ =
      {x : X | ∀ U : Set X, IsOpen U → x ∈ U →
        ∃ f : E, (∀ z ∉ U, (f : X → ℝ) z = 0) ∧ ℓ f ≠ 0} :=
  rfl

/-- Membership characterization for `PointwiseContinuousMap.functionalSupport`. -/
@[simp, grind =]
theorem mem_functionalSupport_iff {X : Type*} [TopologicalSpace X]
    {E : Submodule ℝ (PointwiseContinuousMap X ℝ)} (ℓ : E → ℝ) {x : X} :
    x ∈ functionalSupport X ℓ ↔
      ∀ U : Set X, IsOpen U → x ∈ U → ∃ f : E, (∀ z ∉ U, (f : X → ℝ) z = 0) ∧ ℓ f ≠ 0 :=
  Iff.rfl

/-- Neighborhood-filter characterization of `PointwiseContinuousMap.functionalSupport`. -/
theorem mem_functionalSupport_iff_nhds {X : Type*} [TopologicalSpace X]
    {E : Submodule ℝ (PointwiseContinuousMap X ℝ)} (ℓ : E → ℝ) {x : X} :
    x ∈ functionalSupport X ℓ ↔
      ∀ U ∈ 𝓝 x, ∃ f : E, (∀ z ∉ U, (f : X → ℝ) z = 0) ∧ ℓ f ≠ 0 := by
  rw [mem_functionalSupport_iff, (nhds_basis_opens x).forall_iff ?_]
  · simp [and_comm]
  · rintro U V hUV ⟨f, hf, hℓ⟩
    exact ⟨f, fun z hz ↦ hf z (fun hU ↦ hz (hUV hU)), hℓ⟩

end FunctionalSupport

section LinearRepresentation

private lemma exists_finset_sum_eq_continuousLinearMap {X : Type*} [TopologicalSpace X]
    {E : Submodule ℝ (PointwiseContinuousMap X ℝ)} (ℓ : E →L[ℝ] ℝ) :
    ∃ S : Finset X, ∃ c : X → ℝ,
      (∀ x ∈ S, c x ≠ 0) ∧ (∀ x ∉ S, c x = 0) ∧
        (∀ f : E, ℓ f = ∑ x ∈ S, c x * (f : X → ℝ) x) := by
  classical
  have hCont : Tendsto ℓ (𝓝 (0 : E)) (𝓝 (0 : ℝ)) := by
    have hAt : ContinuousAt ℓ 0 := ℓ.continuous.continuousAt
    change Tendsto ℓ (𝓝 (0 : E)) (𝓝 (ℓ 0)) at hAt
    rwa [map_zero] at hAt
  have hPre : ℓ ⁻¹' Metric.ball (0 : ℝ) 1 ∈ 𝓝 (0 : E) :=
    hCont (Metric.ball_mem_nhds 0 zero_lt_one)
  have hInd : IsInducing (fun f : E ↦ (f : X → ℝ)) :=
    isInducing_coeFn.comp IsEmbedding.subtypeVal.isInducing
  rw [hInd.nhds_eq_comap, Filter.mem_comap] at hPre
  obtain ⟨V, hV, hVU⟩ := hPre
  rw [nhds_pi, Filter.mem_pi'] at hV
  obtain ⟨S₀, t, ht, htV⟩ := hV
  have hball : ∀ x ∈ S₀, ∃ δ > 0, Metric.ball (0 : ℝ) δ ⊆ t x := fun x _ ↦
    Metric.mem_nhds_iff.mp (ht x)
  choose δ hδ_pos hδ_sub using hball
  have hKer : ∀ f : E, (∀ x ∈ S₀, (f : X → ℝ) x = 0) → ℓ f = 0 := by
    intro f hf
    by_contra hℓf
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / |ℓ f|)
    have hn_pos : (0 : ℝ) < n := lt_trans (by positivity) hn
    have hmem : ((n : ℝ) • f) ∈ ℓ ⁻¹' Metric.ball (0 : ℝ) 1 := by
      refine hVU (htV fun x hx ↦ hδ_sub x hx ?_)
      simp [hf x hx, hδ_pos x hx]
    simp only [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero,
      map_smul, smul_eq_mul, abs_mul, Nat.abs_cast] at hmem
    have hlt : 1 < (n : ℝ) * |ℓ f| := (div_lt_iff₀ (abs_pos.mpr hℓf)).mp hn
    linarith
  let res : E →ₗ[ℝ] (S₀ → ℝ) :=
    { toFun := fun f x ↦ (f : X → ℝ) x.1
      map_add' := fun f g ↦ rfl
      map_smul' := fun r f ↦ rfl }
  have hKerLe : LinearMap.ker res ≤ LinearMap.ker ℓ.toLinearMap := by
    intro f hf
    rw [LinearMap.mem_ker] at hf ⊢
    exact hKer f fun x hx ↦ congrFun hf ⟨x, hx⟩
  let q : (E ⧸ LinearMap.ker res) →ₗ[ℝ] ℝ :=
    (LinearMap.ker res).liftQ ℓ.toLinearMap hKerLe
  let e : (E ⧸ LinearMap.ker res) ≃ₗ[ℝ] LinearMap.range res :=
    res.quotKerEquivRange
  let L₀ : LinearMap.range res →ₗ[ℝ] ℝ := q.comp e.symm.toLinearMap
  obtain ⟨L, hL⟩ := LinearMap.exists_extend L₀
  have hL_apply : ∀ f : E, L (res f) = ℓ f := by
    intro f
    have h1 : L (res f) = L₀ (res.rangeRestrict f) :=
      DFunLike.congr_fun hL (res.rangeRestrict f)
    have h2 : e.symm (res.rangeRestrict f) = Submodule.Quotient.mk f :=
      e.symm_apply_apply (Submodule.Quotient.mk f)
    simp only [L₀, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, h2, q,
      Submodule.liftQ_apply] at h1
    exact h1
  let c₀ : X → ℝ := fun x ↦ if hx : x ∈ S₀ then L (Pi.single ⟨x, hx⟩ 1) else 0
  have hSum₀ : ∀ f : E, ℓ f = ∑ x ∈ S₀, c₀ x * (f : X → ℝ) x := by
    intro f
    rw [← hL_apply f]
    have hDecomp : res f = ∑ x : S₀, (f : X → ℝ) x.1 • Pi.single x (1 : ℝ) := by
      ext y
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      rw [Finset.sum_eq_single y (fun z _ hzy ↦ by simp [hzy.symm])
        (fun hy ↦ absurd (Finset.mem_univ y) hy)]
      simp [res]
    conv_lhs => rw [hDecomp, map_sum]
    simp only [map_smul, smul_eq_mul]
    rw [← Finset.sum_coe_sort S₀ (fun x ↦ c₀ x * (f : X → ℝ) x)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [c₀, x.2, mul_comm]
  let S : Finset X := S₀.filter (fun x ↦ c₀ x ≠ 0)
  let c : X → ℝ := fun x ↦ if x ∈ S then c₀ x else 0
  refine ⟨S, c, ?_, ?_, ?_⟩
  · intro x hx
    simp only [S, Finset.mem_filter] at hx
    simp [c, S, hx.1, hx.2]
  · intro x hx
    simp [c, hx]
  · intro f
    rw [hSum₀ f]
    have hSub : S ⊆ S₀ := Finset.filter_subset _ S₀
    rw [← Finset.sum_subset hSub]
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      simp [c, hx]
    · intro x hxS₀ hxS
      simp only [S, Finset.mem_filter, not_and, not_not] at hxS
      simp [hxS hxS₀]

private lemma functionalSupport_subset_of_sum {X : Type*} [TopologicalSpace X] [T1Space X]
    {E : Submodule ℝ (PointwiseContinuousMap X ℝ)} {ℓ : E → ℝ}
    {S : Finset X} {c : X → ℝ}
    (hSum : ∀ f : E, ℓ f = ∑ x ∈ S, c x * (f : X → ℝ) x) :
    functionalSupport X ℓ ⊆ (S : Set X) := by
  intro x hxSupp
  by_contra hxS
  rw [mem_functionalSupport_iff] at hxSupp
  obtain ⟨f, hf_zero, hℓf⟩ :=
    hxSupp (S : Set X)ᶜ S.finite_toSet.isClosed.isOpen_compl hxS
  apply hℓf
  rw [hSum f]
  refine Finset.sum_eq_zero fun z hz ↦ ?_
  have hzU : z ∉ ((S : Set X)ᶜ) := not_not.mpr hz
  rw [hf_zero z hzU, mul_zero]

/-- For any Tychonoff space `X` and any submodule `E ≤ C_p(X, ℝ)`, every continuous linear
functional `ℓ : E →L[ℝ] ℝ` admits a finite-support representation `ℓ f = ∑ x ∈ S, c x * f x`
with `c x ≠ 0` on `S`, `c x = 0` outside `S`, and `functionalSupport X ℓ ⊆ S`. -/
theorem exists_finset_linear_representation {X : Type*} [TopologicalSpace X] [T35Space X]
    {E : Submodule ℝ (PointwiseContinuousMap X ℝ)} (ℓ : E →L[ℝ] ℝ) :
    ∃ S : Finset X, ∃ c : X → ℝ,
      (∀ x ∈ S, c x ≠ 0) ∧ (∀ x ∉ S, c x = 0) ∧
        (∀ f : E, ℓ f = ∑ x ∈ S, c x * (f : X → ℝ) x) ∧
        functionalSupport X ℓ ⊆ (S : Set X) := by
  obtain ⟨S, c, hne, hzero, hSum⟩ := exists_finset_sum_eq_continuousLinearMap ℓ
  exact ⟨S, c, hne, hzero, hSum, functionalSupport_subset_of_sum hSum⟩

/-- When `E ≤ C_p(X, ℝ)` separates points from closed sets (in particular, when
`E = functionSpaceSubmodule X choice`), the support `functionalSupport X ℓ` equals the
representing finite set `S`. -/
theorem exists_finset_linear_representation_of_bump {X : Type*} [TopologicalSpace X] [T35Space X]
    {E : Submodule ℝ (PointwiseContinuousMap X ℝ)}
    (hBump : ∀ (x : X) (K : Set X), IsClosed K → x ∉ K →
      ∃ f : E, (f : X → ℝ) x ≠ 0 ∧ ∀ z ∈ K, (f : X → ℝ) z = 0)
    (ℓ : E →L[ℝ] ℝ) :
    ∃ S : Finset X, ∃ c : X → ℝ,
      (∀ x ∈ S, c x ≠ 0) ∧ (∀ x ∉ S, c x = 0) ∧
        (∀ f : E, ℓ f = ∑ x ∈ S, c x * (f : X → ℝ) x) ∧
        functionalSupport X ℓ = (S : Set X) := by
  classical
  obtain ⟨S, c, hne, hzero, hSum, hSub⟩ := exists_finset_linear_representation ℓ
  refine ⟨S, c, hne, hzero, hSum, Set.Subset.antisymm hSub fun x hxS ↦ ?_⟩
  rw [mem_functionalSupport_iff]
  intro U hU hxU
  let K : Set X := Uᶜ ∪ ((S.erase x : Finset X) : Set X)
  have hK : IsClosed K := hU.isClosed_compl.union (S.erase x).finite_toSet.isClosed
  have hxK : x ∉ K := by simp [K, hxU]
  obtain ⟨f, hfx, hfK⟩ := hBump x K hK hxK
  refine ⟨f, fun z hzU ↦ hfK z (Or.inl hzU), ?_⟩
  rw [hSum f]
  have hSingle : ∑ y ∈ S, c y * (f : X → ℝ) y = c x * (f : X → ℝ) x := by
    refine Finset.sum_eq_single x (fun y hy hyx ↦ ?_) (fun h ↦ absurd hxS h)
    have hyK : y ∈ K := Or.inr (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hyx, hy⟩))
    rw [hfK y hyK, mul_zero]
  rw [hSingle]
  exact mul_ne_zero (hne x hxS) hfx

/-- For `E = functionSpaceSubmodule X choice` on a Tychonoff space `X`, every continuous linear
functional `ℓ : E →L[ℝ] ℝ` has a finite-support representation with
`functionalSupport X ℓ = S`. -/
theorem exists_finset_linear_representation_functionSpaceSubmodule
    {X : Type*} [TopologicalSpace X] [T35Space X]
    (choice : FunctionSpaceChoice)
    (ℓ : functionSpaceSubmodule X choice →L[ℝ] ℝ) :
    ∃ S : Finset X, ∃ c : X → ℝ,
      (∀ x ∈ S, c x ≠ 0) ∧ (∀ x ∉ S, c x = 0) ∧
        (∀ f : functionSpaceSubmodule X choice,
          ℓ f = ∑ x ∈ S, c x * (f : X → ℝ) x) ∧
        functionalSupport X ℓ = (S : Set X) := by
  refine exists_finset_linear_representation_of_bump (fun x K hK hxK ↦ ?_) ℓ
  obtain ⟨f, hf_mem, hfx, hfK⟩ := exists_mem_boundedSubmodule_bump x hK hxK
  have hfE : f ∈ functionSpaceSubmodule X choice := by
    cases choice
    · exact Submodule.mem_top
    · exact hf_mem
  exact ⟨⟨f, hfE⟩, by simp [hfx], fun z hz ↦ hfK z hz⟩

/-- Counterexample showing that for a general dense linear subspace `E ≤ C_p(X, ℝ)` (without
local bump functions), the support `functionalSupport X ℓ` can be strictly smaller than the
representing finite set `S` (here `X = ℝ`, `E` is the space of polynomials, and `ℓ f = f 0`,
so `S = {0}` while `functionalSupport ℝ ℓ = ∅`). -/
theorem not_forall_functionalSupport_eq_of_denseRange :
    ¬ (∀ (X : Type) [TopologicalSpace X] [T35Space X]
        (E : Submodule ℝ (PointwiseContinuousMap X ℝ)),
        DenseRange (fun f : E ↦ (f : X → ℝ)) →
        ∀ ℓ : E →L[ℝ] ℝ, ∃ S : Finset X, ∃ c : X → ℝ,
          (∀ x ∈ S, c x ≠ 0) ∧ (∀ x ∉ S, c x = 0) ∧
          (∀ f : E, ℓ f = ∑ x ∈ S, c x * (f : X → ℝ) x) ∧
          functionalSupport X ℓ = (S : Set X)) := by
  intro H
  let mono : ℕ → PointwiseContinuousMap ℝ ℝ :=
    fun n ↦ ofContinuousMap ⟨fun x : ℝ ↦ x ^ n, continuous_pow n⟩
  let E : Submodule ℝ (PointwiseContinuousMap ℝ ℝ) := Submodule.span ℝ (Set.range mono)
  have hPolyMap : ∀ P : Polynomial ℝ,
      ∃ f : PointwiseContinuousMap ℝ ℝ, f ∈ E ∧ ∀ x : ℝ, f x = P.eval x := by
    intro P
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ =>
      obtain ⟨fP, hfP_mem, hfP_eq⟩ := hP
      obtain ⟨fQ, hfQ_mem, hfQ_eq⟩ := hQ
      exact ⟨fP + fQ, E.add_mem hfP_mem hfQ_mem, fun x ↦ by simp [hfP_eq x, hfQ_eq x]⟩
    | monomial n a =>
      refine ⟨a • mono n, E.smul_mem a (Submodule.subset_span ⟨n, rfl⟩), fun x ↦ ?_⟩
      simp [mono]
  have hMemPoly : ∀ f : PointwiseContinuousMap ℝ ℝ, f ∈ E →
      ∃ P : Polynomial ℝ, ∀ x : ℝ, f x = P.eval x := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem g hg =>
      rcases hg with ⟨n, rfl⟩
      exact ⟨Polynomial.X ^ n, fun x ↦ by simp [mono]⟩
    | zero => exact ⟨0, fun x ↦ by simp⟩
    | add f₁ f₂ _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨P₁, hP₁⟩
      rcases ih₂ with ⟨P₂, hP₂⟩
      exact ⟨P₁ + P₂, fun x ↦ by simp [hP₁ x, hP₂ x]⟩
    | smul r f₁ _ ih₁ =>
      rcases ih₁ with ⟨P₁, hP₁⟩
      exact ⟨r • P₁, fun x ↦ by simp [hP₁ x]⟩
  have hDense : DenseRange (fun f : E ↦ (f : ℝ → ℝ)) := by
    rw [denseRange_iff_closure_range, Set.eq_univ_iff_forall]
    intro φ
    rw [mem_closure_iff_nhds]
    intro U hU
    rw [nhds_pi, Filter.mem_pi'] at hU
    obtain ⟨F, t, ht, htU⟩ := hU
    have hball : ∀ x ∈ F, ∃ δ > 0, Metric.ball (φ x) δ ⊆ t x := fun x _ ↦
      Metric.mem_nhds_iff.mp (ht x)
    choose δ hδ_pos hδ_sub using hball
    let P : Polynomial ℝ := Lagrange.interpolate F id φ
    obtain ⟨f₀, hf₀_mem, hf₀_eq⟩ := hPolyMap P
    refine ⟨f₀, htU fun x hx ↦ hδ_sub x hx ?_, ⟨⟨f₀, hf₀_mem⟩, rfl⟩⟩
    have hEval : P.eval x = φ x :=
      Lagrange.eval_interpolate_at_node φ (Set.injOn_id _) hx
    simp [hf₀_eq x, hEval, hδ_pos x hx]
  let ℓ : E →L[ℝ] ℝ :=
    { toFun := fun f ↦ (f : ℝ → ℝ) 0
      map_add' := fun f g ↦ rfl
      map_smul' := fun r f ↦ rfl
      cont := (continuous_eval_const (0 : ℝ)).comp continuous_subtype_val }
  obtain ⟨S, c, _, _, hSum, hSupp⟩ := H ℝ E hDense ℓ
  have h0S : (0 : ℝ) ∈ S := by
    by_contra h0
    let Q : Polynomial ℝ := ∏ x ∈ S, (Polynomial.X - Polynomial.C x)
    obtain ⟨fQ_val, hfQ_mem, hfQ_eq⟩ := hPolyMap Q
    let fQ : E := ⟨fQ_val, hfQ_mem⟩
    have hℓ0 : ℓ fQ = 0 := by
      rw [hSum fQ]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hQx : Q.eval x = 0 := by
        simp only [Q, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C]
        exact Finset.prod_eq_zero hx (sub_self x)
      have hfx : (fQ : ℝ → ℝ) x = 0 := by simpa [fQ] using (hfQ_eq x).trans hQx
      rw [hfx, mul_zero]
    have hℓne : ℓ fQ ≠ 0 := by
      have hf0 : (fQ : ℝ → ℝ) 0 = Q.eval 0 := hfQ_eq 0
      change (fQ : ℝ → ℝ) 0 ≠ 0
      rw [hf0]
      simp only [Q, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C]
      exact Finset.prod_ne_zero_iff.mpr fun x hx ↦ sub_ne_zero.mpr (fun h ↦ h0 (h ▸ hx))
    exact hℓne hℓ0
  have h0Supp : (0 : ℝ) ∈ functionalSupport ℝ ℓ := by rw [hSupp]; exact h0S
  rw [mem_functionalSupport_iff] at h0Supp
  obtain ⟨f, hf_zero, hℓf⟩ :=
    h0Supp (Set.Ioo (-1 : ℝ) 1) isOpen_Ioo ⟨by norm_num, by norm_num⟩
  obtain ⟨P, hP⟩ := hMemPoly f.1 f.2
  have hP0 : P = 0 := by
    by_contra hPne
    have hInf : Set.Infinite {x : ℝ | P.IsRoot x} := by
      refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ (n : ℝ) + 1)
        (fun m n h ↦ by exact_mod_cast add_right_cancel h) fun n ↦ ?_
      rw [Set.mem_ofPred_eq, Polynomial.IsRoot.def, ← hP]
      refine hf_zero ((n : ℝ) + 1) ?_
      simp only [Set.mem_Ioo, not_and, not_lt]
      intro _; linarith
    exact hInf (Polynomial.finite_setOfPred_isRoot hPne)
  exact hℓf (by simp [ℓ, hP 0, hP0])

/-- Uniqueness of the finite support `S` and nonzero coefficients `c` representing a linear
functional on a subspace `E ≤ C_p(X, ℝ)` with dense range in `X → ℝ`. -/
theorem eq_of_sum_eq_on_dense {X : Type*} [TopologicalSpace X]
    {E : Submodule ℝ (PointwiseContinuousMap X ℝ)}
    (hEd : DenseRange (fun f : E ↦ (f : X → ℝ)))
    {S₁ S₂ : Finset X} {c₁ c₂ : X → ℝ}
    (hc₁_ne : ∀ x ∈ S₁, c₁ x ≠ 0) (hc₁_zero : ∀ x ∉ S₁, c₁ x = 0)
    (hc₂_ne : ∀ x ∈ S₂, c₂ x ≠ 0) (hc₂_zero : ∀ x ∉ S₂, c₂ x = 0)
    (h_eq : ∀ f : E, ∑ x ∈ S₁, c₁ x * (f : X → ℝ) x = ∑ x ∈ S₂, c₂ x * (f : X → ℝ) x) :
    S₁ = S₂ ∧ c₁ = c₂ := by
  classical
  let S : Finset X := S₁ ∪ S₂
  let Φ : (X → ℝ) → ℝ := fun g ↦ ∑ x ∈ S, (c₁ x - c₂ x) * g x
  have hCont : Continuous Φ :=
    continuous_finset_sum_eval S (fun x (g : X → ℝ) ↦ (c₁ x - c₂ x) * g x)
      fun x _ ↦ continuous_const.mul (continuous_apply x)
  have hVanish : ∀ f : E, Φ (f : X → ℝ) = 0 := by
    intro f
    have h1 : ∑ x ∈ S₁, c₁ x * (f : X → ℝ) x = ∑ x ∈ S, c₁ x * (f : X → ℝ) x :=
      Finset.sum_subset Finset.subset_union_left fun x _ hx ↦ by simp [hc₁_zero x hx]
    have h2 : ∑ x ∈ S₂, c₂ x * (f : X → ℝ) x = ∑ x ∈ S, c₂ x * (f : X → ℝ) x :=
      Finset.sum_subset Finset.subset_union_right fun x _ hx ↦ by simp [hc₂_zero x hx]
    simp only [Φ, sub_mul, Finset.sum_sub_distrib, ← h1, ← h2, h_eq f, sub_self]
  have hAll : ∀ g : X → ℝ, Φ g = 0 := by
    have hEqFun : Φ = (0 : (X → ℝ) → ℝ) :=
      hEd.equalizer hCont continuous_const (funext hVanish)
    intro g
    exact congrFun hEqFun g
  have hc_eq : c₁ = c₂ := by
    ext x₀
    by_cases hx₀ : x₀ ∈ S
    · have hSingle := hAll (Pi.single x₀ (1 : ℝ))
      simp only [Φ, Pi.single_apply] at hSingle
      rw [Finset.sum_eq_single x₀ (fun x _ hxx₀ ↦ by simp [hxx₀])
        (fun h ↦ absurd hx₀ h)] at hSingle
      simp only [↓reduceIte, mul_one, sub_eq_zero] at hSingle
      exact hSingle
    · have hx₁ : x₀ ∉ S₁ := fun h ↦ hx₀ (Finset.subset_union_left h)
      have hx₂ : x₀ ∉ S₂ := fun h ↦ hx₀ (Finset.subset_union_right h)
      rw [hc₁_zero x₀ hx₁, hc₂_zero x₀ hx₂]
  refine ⟨?_, hc_eq⟩
  ext x
  refine ⟨fun hx ↦ by_contra fun hx₂ ↦ hc₁_ne x hx (hc_eq ▸ hc₂_zero x hx₂),
    fun hx ↦ by_contra fun hx₁ ↦ hc₂_ne x hx (hc_eq ▸ hc₁_zero x hx₁)⟩

theorem existsUnique_finset_representation {X : Type*} [TopologicalSpace X]
    {E : Submodule ℝ (PointwiseContinuousMap X ℝ)}
    (hEd : DenseRange (fun f : E ↦ (f : X → ℝ))) (ℓ : E →L[ℝ] ℝ) :
    ∃! p : Finset X × (X → ℝ),
      (∀ x ∈ p.1, p.2 x ≠ 0) ∧ (∀ x ∉ p.1, p.2 x = 0) ∧
        (∀ f : E, ℓ f = ∑ x ∈ p.1, p.2 x * (f : X → ℝ) x) := by
  obtain ⟨S, c, hne, hzero, hSum⟩ := exists_finset_sum_eq_continuousLinearMap ℓ
  refine ⟨(S, c), ⟨hne, hzero, hSum⟩, ?_⟩
  rintro ⟨S₂, c₂⟩ ⟨hne₂, hzero₂, hSum₂⟩
  obtain ⟨hS, hc⟩ := eq_of_sum_eq_on_dense hEd hne hzero hne₂ hzero₂
    fun f ↦ (hSum f).symm.trans (hSum₂ f)
  exact Prod.ext hS.symm hc.symm

/-- Unique continuous linear extension of `ℓ : E →L[ℝ] ℝ` to `(X → ℝ) →L[ℝ] ℝ` when `E` has
dense range in `X → ℝ`. -/
noncomputable def continuousLinearExtension {X : Type*} [TopologicalSpace X]
    {E : Submodule ℝ (PointwiseContinuousMap X ℝ)}
    (hEd : DenseRange (fun f : E ↦ (f : X → ℝ))) (ℓ : E →L[ℝ] ℝ) :
    (X → ℝ) →L[ℝ] ℝ :=
  let p := (existsUnique_finset_representation hEd ℓ).choose
  { toFun := fun g ↦ ∑ x ∈ p.1, p.2 x * g x
    map_add' := fun g₁ g₂ ↦ by simp [mul_add, Finset.sum_add_distrib]
    map_smul' := fun r g ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      ring
    cont := continuous_finset_sum_eval p.1 (fun x (g : X → ℝ) ↦ p.2 x * g x)
      fun x _ ↦ continuous_const.mul (continuous_apply x) }

/-- Evaluating `continuousLinearExtension hEd ℓ` on `(f : X → ℝ)` for `f : E` recovers
`ℓ f`. -/
@[simp, grind =]
theorem continuousLinearExtension_apply_coe {X : Type*} [TopologicalSpace X]
    {E : Submodule ℝ (PointwiseContinuousMap X ℝ)}
    (hEd : DenseRange (fun f : E ↦ (f : X → ℝ))) (ℓ : E →L[ℝ] ℝ) (f : E) :
    continuousLinearExtension hEd ℓ (f : X → ℝ) = ℓ f :=
  ((existsUnique_finset_representation hEd ℓ).choose_spec.1.2.2 f).symm

/-- Uniqueness of `continuousLinearExtension hEd ℓ` among continuous linear maps
`(X → ℝ) →L[ℝ] ℝ` extending `ℓ`. -/
theorem continuousLinearExtension_unique {X : Type*} [TopologicalSpace X]
    {E : Submodule ℝ (PointwiseContinuousMap X ℝ)}
    (hEd : DenseRange (fun f : E ↦ (f : X → ℝ))) (ℓ : E →L[ℝ] ℝ)
    {L : (X → ℝ) →L[ℝ] ℝ} (hL : ∀ f : E, L (f : X → ℝ) = ℓ f) :
    L = continuousLinearExtension hEd ℓ := by
  ext g
  have hEq : (L : (X → ℝ) → ℝ) = (continuousLinearExtension hEd ℓ : (X → ℝ) → ℝ) :=
    hEd.equalizer L.continuous (continuousLinearExtension hEd ℓ).continuous
      (funext fun f ↦ (hL f).trans (continuousLinearExtension_apply_coe hEd ℓ f).symm)
  exact congrFun hEq g

/-- Finite-support representation shared by `ℓ : E →L[ℝ] ℝ` and
`continuousLinearExtension hEd ℓ`. -/
theorem exists_finset_continuousLinearExtension {X : Type*} [TopologicalSpace X]
    {E : Submodule ℝ (PointwiseContinuousMap X ℝ)}
    (hEd : DenseRange (fun f : E ↦ (f : X → ℝ))) (ℓ : E →L[ℝ] ℝ) :
    ∃ S : Finset X, ∃ c : X → ℝ,
      (∀ x ∈ S, c x ≠ 0) ∧ (∀ x ∉ S, c x = 0) ∧
        (∀ f : E, ℓ f = ∑ x ∈ S, c x * (f : X → ℝ) x) ∧
        (∀ g : X → ℝ, continuousLinearExtension hEd ℓ g = ∑ x ∈ S, c x * g x) :=
  let h := existsUnique_finset_representation hEd ℓ
  ⟨h.choose.1, h.choose.2, h.choose_spec.1.1, h.choose_spec.1.2.1,
    h.choose_spec.1.2.2, fun _ ↦ rfl⟩

/-- The restriction of `continuousLinearExtension hEd ℓ` to $C_p(X, \mathbb{R})$ has support
equal to the representing finite set `S` of `ℓ`. -/
theorem functionalSupport_continuousLinearExtension {X : Type*} [TopologicalSpace X] [T35Space X]
    {E : Submodule ℝ (PointwiseContinuousMap X ℝ)}
    (hEd : DenseRange (fun f : E ↦ (f : X → ℝ))) (ℓ : E →L[ℝ] ℝ) :
    ∃ S : Finset X, ∃ c : X → ℝ,
      (∀ x ∈ S, c x ≠ 0) ∧ (∀ x ∉ S, c x = 0) ∧
        (∀ f : E, ℓ f = ∑ x ∈ S, c x * (f : X → ℝ) x) ∧
        (∀ g : X → ℝ, continuousLinearExtension hEd ℓ g = ∑ x ∈ S, c x * g x) ∧
        functionalSupport X
          (fun f : (⊤ : Submodule ℝ (PointwiseContinuousMap X ℝ)) ↦
            continuousLinearExtension hEd ℓ (f : X → ℝ)) = (S : Set X) := by
  obtain ⟨S, c, hne, hzero, hSumE, hSumG⟩ := exists_finset_continuousLinearExtension hEd ℓ
  let Lcp : (⊤ : Submodule ℝ (PointwiseContinuousMap X ℝ)) →L[ℝ] ℝ :=
    { toFun := fun f ↦ continuousLinearExtension hEd ℓ (f : X → ℝ)
      map_add' := fun f g ↦ (continuousLinearExtension hEd ℓ).map_add _ _
      map_smul' := fun r f ↦ (continuousLinearExtension hEd ℓ).map_smul _ _
      cont := (continuousLinearExtension hEd ℓ).continuous.comp
        (continuous_coeFn.comp continuous_subtype_val) }
  obtain ⟨S', c', hne', hzero', hSum', hSupp'⟩ :=
    exists_finset_linear_representation_functionSpaceSubmodule .continuous Lcp
  have hDenseTop :
      DenseRange (fun f : (⊤ : Submodule ℝ (PointwiseContinuousMap X ℝ)) ↦ (f : X → ℝ)) := by
    refine denseRange_coeFn_of_dense (c := .continuous) le_rfl ?_
    refine Function.Surjective.denseRange fun ⟨f, hf⟩ ↦ ⟨⟨⟨f, hf⟩, trivial⟩, rfl⟩
  obtain ⟨hS, _⟩ := eq_of_sum_eq_on_dense hDenseTop hne hzero hne' hzero'
    fun f ↦ (hSumG (f : X → ℝ)).symm.trans (hSum' f)
  exact ⟨S, c, hne, hzero, hSumE, hSumG, hS ▸ hSupp'⟩

/-- When `E` separates points from closed sets and has dense range in `X → ℝ`, the restriction
of `continuousLinearExtension hEd ℓ` to $C_p(X, \mathbb{R})$ has the exact same
`functionalSupport` as `ℓ`. -/
theorem functionalSupport_continuousLinearExtension_eq_of_bump
    {X : Type*} [TopologicalSpace X] [T35Space X]
    {E : Submodule ℝ (PointwiseContinuousMap X ℝ)}
    (hEd : DenseRange (fun f : E ↦ (f : X → ℝ)))
    (hBump : ∀ (x : X) (K : Set X), IsClosed K → x ∉ K →
      ∃ f : E, (f : X → ℝ) x ≠ 0 ∧ ∀ z ∈ K, (f : X → ℝ) z = 0)
    (ℓ : E →L[ℝ] ℝ) :
    functionalSupport X
        (fun f : (⊤ : Submodule ℝ (PointwiseContinuousMap X ℝ)) ↦
          continuousLinearExtension hEd ℓ (f : X → ℝ)) =
      functionalSupport X ℓ := by
  obtain ⟨S₁, c₁, hne₁, hzero₁, hSum₁, _, hSupp₁⟩ :=
    functionalSupport_continuousLinearExtension hEd ℓ
  obtain ⟨S₂, c₂, hne₂, hzero₂, hSum₂, hSupp₂⟩ :=
    exists_finset_linear_representation_of_bump hBump ℓ
  obtain ⟨hS, _⟩ := eq_of_sum_eq_on_dense hEd hne₁ hzero₁ hne₂ hzero₂
    fun f ↦ (hSum₁ f).symm.trans (hSum₂ f)
  rw [hSupp₁, hSupp₂, hS]

/-- For `E = functionSpaceSubmodule X choice` on a Tychonoff space `X`, the restriction of
`continuousLinearExtension hEd ℓ` to $C_p(X, \mathbb{R})$ has the exact same `functionalSupport`
as `ℓ`. -/
theorem functionalSupport_continuousLinearExtension_functionSpaceSubmodule
    {X : Type*} [TopologicalSpace X] [T35Space X]
    (choice : FunctionSpaceChoice)
    (hEd : DenseRange (fun f : functionSpaceSubmodule X choice ↦ (f : X → ℝ)))
    (ℓ : functionSpaceSubmodule X choice →L[ℝ] ℝ) :
    functionalSupport X
        (fun f : (⊤ : Submodule ℝ (PointwiseContinuousMap X ℝ)) ↦
          continuousLinearExtension hEd ℓ (f : X → ℝ)) =
      functionalSupport X ℓ := by
  refine functionalSupport_continuousLinearExtension_eq_of_bump hEd (fun x K hK hxK ↦ ?_) ℓ
  obtain ⟨f, hf_mem, hfx, hfK⟩ := exists_mem_boundedSubmodule_bump x hK hxK
  have hfE : f ∈ functionSpaceSubmodule X choice := by
    cases choice
    · exact Submodule.mem_top
    · exact hf_mem
  exact ⟨⟨f, hfE⟩, by simp [hfx], fun z hz ↦ hfK z hz⟩

private lemma surjective_restrict_of_denseRange {Y : Type*} [TopologicalSpace Y]
    {EY : Submodule ℝ (PointwiseContinuousMap Y ℝ)}
    (hEY : DenseRange (fun g : EY ↦ (g : Y → ℝ))) (s : Finset Y) :
    Function.Surjective (fun (g : EY) (y : s) ↦ (g : Y → ℝ) y.1) := by
  classical
  let res : EY →ₗ[ℝ] (s → ℝ) :=
    { toFun := fun g y ↦ (g : Y → ℝ) y.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  change Function.Surjective res
  rw [← LinearMap.range_eq_top]
  by_contra hNe
  have hNotAll : ¬ ∀ v : s → ℝ, v ∈ LinearMap.range res := by
    intro hAll
    apply hNe
    ext v
    simp [hAll v]
  push Not at hNotAll
  obtain ⟨v₀, hv₀⟩ := hNotAll
  let Q := (s → ℝ) ⧸ LinearMap.range res
  have hv₀_ne : Submodule.Quotient.mk (p := LinearMap.range res) v₀ ≠ 0 := by
    intro h
    rw [Submodule.Quotient.mk_eq_zero] at h
    exact hv₀ h
  let b := Module.Free.chooseBasis ℝ Q
  have hNonempty : Nonempty (Module.Free.ChooseBasisIndex ℝ Q) := by
    by_contra hEmpty
    have : IsEmpty (Module.Free.ChooseBasisIndex ℝ Q) := not_nonempty_iff.mp hEmpty
    exact hv₀_ne (b.repr.injective (Subsingleton.elim _ _))
  obtain ⟨i₀⟩ := hNonempty
  let ψ : (s → ℝ) →ₗ[ℝ] ℝ := (b.coord i₀).comp (LinearMap.range res).mkQ
  have hψ_ker : ∀ g : EY, ψ (res g) = 0 := by
    intro g
    simp only [ψ, LinearMap.comp_apply]
    have hmk : (LinearMap.range res).mkQ (res g) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨g, rfl⟩
    rw [hmk, map_zero]
  obtain ⟨v₁, hv₁⟩ := (LinearMap.range res).mkQ_surjective (b i₀)
  have hψ_v₁ : ψ v₁ = 1 := by
    simp [ψ, hv₁]
  let Φ : (Y → ℝ) → ℝ := fun u ↦ ∑ y : s, ψ (Pi.single y 1) * u y.1
  have hCont : Continuous Φ :=
    continuous_finset_sum_eval Finset.univ (fun y (u : Y → ℝ) ↦ ψ (Pi.single y 1) * u y.1)
      fun y _ ↦ continuous_const.mul (continuous_apply y.1)
  have hΦ_eq : ∀ u : Y → ℝ, Φ u = ψ (fun y : s ↦ u y.1) := by
    intro u
    have hDecomp : (fun y : s ↦ u y.1) = ∑ z : s, u z.1 • Pi.single z (1 : ℝ) := by
      ext y
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      rw [Finset.sum_eq_single y (fun z _ hzy ↦ by simp [hzy.symm])
        (fun hy ↦ absurd (Finset.mem_univ y) hy)]
      simp
    conv_rhs => rw [hDecomp, map_sum]
    simp only [Φ, map_smul, smul_eq_mul, mul_comm]
  have hVanish : ∀ g : EY, Φ (g : Y → ℝ) = 0 := fun g ↦ by
    rw [hΦ_eq]
    exact hψ_ker g
  have hAll : ∀ u : Y → ℝ, Φ u = 0 := fun u ↦
    congrFun (hEY.equalizer hCont continuous_const (funext hVanish)) u
  let u₁ : Y → ℝ := fun y ↦ if hy : y ∈ s then v₁ ⟨y, hy⟩ else 0
  have hu₁ : Φ u₁ = 1 := by
    rw [hΦ_eq]
    have hRes : (fun y : s ↦ u₁ y.1) = v₁ := by
      ext y
      simp [u₁, y.2]
    rw [hRes, hψ_v₁]
  linarith [hAll u₁]

/-- If `EX ≤ C_p(X, ℝ)` and `EY ≤ C_p(Y, ℝ)` have dense ranges in `X → ℝ` and `Y → ℝ`, any
continuous linear surjection `T : EX →L[ℝ] EY` extends to a continuous linear surjection
`Th : (X → ℝ) →L[ℝ] (Y → ℝ)`. -/
theorem exists_continuousLinear_surjective_extension
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {EX : Submodule ℝ (PointwiseContinuousMap X ℝ)}
    {EY : Submodule ℝ (PointwiseContinuousMap Y ℝ)}
    (hEX : DenseRange (fun f : EX ↦ (f : X → ℝ)))
    (hEY : DenseRange (fun g : EY ↦ (g : Y → ℝ)))
    (T : EX →L[ℝ] EY) (hT : Function.Surjective T) :
    ∃ Th : (X → ℝ) →L[ℝ] (Y → ℝ),
      Function.Surjective Th ∧ ∀ f : EX, Th (f : X → ℝ) = (T f : Y → ℝ) := by
  classical
  have hRep : ∀ y : Y, ∃ S : Finset X, ∃ c : X → ℝ,
      (∀ x ∈ S, c x ≠ 0) ∧ (∀ x ∉ S, c x = 0) ∧
        (∀ f : EX, (T f : Y → ℝ) y = ∑ x ∈ S, c x * (f : X → ℝ) x) := by
    intro y
    let ev : EY →L[ℝ] ℝ :=
      { toFun := fun g ↦ (g : Y → ℝ) y
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        cont := (continuous_eval_const y).comp continuous_subtype_val }
    let h := existsUnique_finset_representation hEX (ev.comp T)
    exact ⟨h.choose.1, h.choose.2, h.choose_spec.1.1, h.choose_spec.1.2.1,
      h.choose_spec.1.2.2⟩
  choose S c _ _ hSum using hRep
  let V := DirectSum X (fun _ : X ↦ ℝ)
  let e : X → V := fun x ↦ DirectSum.lof ℝ X (fun _ : X ↦ ℝ) x 1
  let w : Y → V := fun y ↦ ∑ x ∈ S y, c y x • e x
  let Th : (X → ℝ) →L[ℝ] (Y → ℝ) :=
    { toFun := fun φ y ↦ ∑ x ∈ S y, c y x * φ x
      map_add' := fun φ₁ φ₂ ↦ by
        ext y
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r φ ↦ by
        ext y
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        ring
      cont := continuous_pi fun y ↦
        continuous_finset_sum_eval (S y) (fun x (φ : X → ℝ) ↦ c y x * φ x)
          fun x _ ↦ continuous_const.mul (continuous_apply x) }
  have hExt : ∀ f : EX, Th (f : X → ℝ) = (T f : Y → ℝ) := by
    intro f
    ext y
    exact (hSum y f).symm
  have hw_indep : LinearIndependent ℝ w := by
    rw [linearIndependent_iff']
    intro s a ha y₀ hy₀
    obtain ⟨g₀, hg₀⟩ := surjective_restrict_of_denseRange hEY s (Pi.single ⟨y₀, hy₀⟩ (1 : ℝ))
    obtain ⟨f₀, hf₀⟩ := hT g₀
    let evalV : V →ₗ[ℝ] ℝ :=
      DirectSum.toModule ℝ X ℝ (fun x ↦ LinearMap.id.smulRight ((f₀ : X → ℝ) x))
    have hevalV_e : ∀ x : X, evalV (e x) = (f₀ : X → ℝ) x := fun x ↦ by
      dsimp only [evalV, e]
      rw [DirectSum.toModule_lof]
      simp
    have hevalV_w : ∀ y : Y, evalV (w y) = (T f₀ : Y → ℝ) y := fun y ↦ by
      simp only [w, map_sum, map_smul, hevalV_e, smul_eq_mul, hSum y f₀]
    have hZero : evalV (∑ y ∈ s, a y • w y) = 0 := by rw [ha, map_zero]
    rw [map_sum] at hZero
    simp only [map_smul, smul_eq_mul, hevalV_w, hf₀] at hZero
    have hSingle : ∑ y ∈ s, a y * (g₀ : Y → ℝ) y = a y₀ * (g₀ : Y → ℝ) y₀ := by
      refine Finset.sum_eq_single y₀ (fun y hy hyy₀ ↦ ?_) (fun h ↦ absurd hy₀ h)
      have hgy : (g₀ : Y → ℝ) y = 0 := by
        simpa [Pi.single_apply, Subtype.ext_iff, hyy₀] using congrFun hg₀ ⟨y, hy⟩
      simp [hgy]
    have hgy₀ : (g₀ : Y → ℝ) y₀ = 1 := by
      simpa using congrFun hg₀ ⟨y₀, hy₀⟩
    rw [hSingle, hgy₀, mul_one] at hZero
    exact hZero
  refine ⟨Th, fun ψ ↦ ?_, hExt⟩
  let M : Submodule ℝ V := Submodule.span ℝ (Set.range w)
  let ℓψ : M →ₗ[ℝ] ℝ := (Finsupp.linearCombination ℝ ψ).comp hw_indep.repr
  obtain ⟨Fψ, hFψ⟩ := LinearMap.exists_extend ℓψ
  refine ⟨fun x ↦ Fψ (e x), ?_⟩
  ext y
  change ∑ x ∈ S y, c y x * Fψ (e x) = ψ y
  have hSumF : ∑ x ∈ S y, c y x * Fψ (e x) = Fψ (w y) := by
    simp only [w, map_sum, map_smul, smul_eq_mul]
  rw [hSumF]
  have hwM : w y ∈ M := Submodule.subset_span ⟨y, rfl⟩
  have h1 : Fψ (w y) = ℓψ ⟨w y, hwM⟩ := DFunLike.congr_fun hFψ ⟨w y, hwM⟩
  have h2 : hw_indep.repr ⟨w y, hwM⟩ = Finsupp.single y (1 : ℝ) :=
    hw_indep.repr_eq_single y ⟨w y, hwM⟩ rfl
  simp only [ℓψ, LinearMap.comp_apply, h2, Finsupp.linearCombination_single, smul_eq_mul,
    one_mul] at h1
  exact h1

/-- If `EX ≤ C_p(X, ℝ)` and `EY ≤ C_p(Y, ℝ)` are equipped with uniformities induced from `X → ℝ`
and `Y → ℝ` and have dense ranges in `X → ℝ` and `Y → ℝ`, any uniform equivalence `T : EX ≃ᵤ EY`
extends to a uniform equivalence `Th : (X → ℝ) ≃ᵤ (Y → ℝ)`. -/
theorem exists_uniformEquiv_extension
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {EX : Submodule ℝ (PointwiseContinuousMap X ℝ)}
    {EY : Submodule ℝ (PointwiseContinuousMap Y ℝ)}
    {uX : UniformSpace EX} {uY : UniformSpace EY}
    (huX : @IsUniformInducing EX (X → ℝ) uX inferInstance (fun f : EX ↦ (f : X → ℝ)))
    (huY : @IsUniformInducing EY (Y → ℝ) uY inferInstance (fun g : EY ↦ (g : Y → ℝ)))
    (hEX : DenseRange (fun f : EX ↦ (f : X → ℝ)))
    (hEY : DenseRange (fun g : EY ↦ (g : Y → ℝ)))
    (T : @UniformEquiv EX EY uX uY) :
    ∃ Th : (X → ℝ) ≃ᵤ (Y → ℝ), ∀ f : EX, Th (f : X → ℝ) = (T f : Y → ℝ) := by
  let : UniformSpace EX := uX
  let : UniformSpace EY := uY
  let ιX : EX → (X → ℝ) := fun f ↦ (f : X → ℝ)
  let ιY : EY → (Y → ℝ) := fun g ↦ (g : Y → ℝ)
  have hT_uc : UniformContinuous (ιY ∘ T) := huY.uniformContinuous.comp T.uniformContinuous
  have hTsymm_uc : UniformContinuous (ιX ∘ T.symm) :=
    huX.uniformContinuous.comp T.symm.uniformContinuous
  have hFwd : ∃ fwd : (X → ℝ) → (Y → ℝ),
      UniformContinuous fwd ∧ ∀ f : EX, fwd (ιX f) = ιY (T f) :=
    ⟨_, uniformContinuous_uniformly_extend huX hEX hT_uc, uniformly_extend_of_ind huX hEX hT_uc⟩
  have hInv : ∃ inv : (Y → ℝ) → (X → ℝ),
      UniformContinuous inv ∧ ∀ g : EY, inv (ιY g) = ιX (T.symm g) :=
    ⟨_, uniformContinuous_uniformly_extend huY hEY hTsymm_uc,
      uniformly_extend_of_ind huY hEY hTsymm_uc⟩
  obtain ⟨fwd, hfwd_uc, hfwd_coe⟩ := hFwd
  obtain ⟨inv, hinv_uc, hinv_coe⟩ := hInv
  have hLeft : Function.LeftInverse inv fwd := by
    have hEq : inv ∘ fwd = id :=
      hEX.equalizer (hinv_uc.continuous.comp hfwd_uc.continuous) continuous_id
        (funext fun f ↦ by simp [ιX, ιY, hfwd_coe f, hinv_coe (T f)])
    intro φ
    exact congrFun hEq φ
  have hRight : Function.RightInverse inv fwd := by
    have hEq : fwd ∘ inv = id :=
      hEY.equalizer (hfwd_uc.continuous.comp hinv_uc.continuous) continuous_id
        (funext fun g ↦ by simp [ιX, ιY, hinv_coe g, hfwd_coe (T.symm g)])
    intro ψ
    exact congrFun hEq ψ
  exact ⟨⟨⟨fwd, inv, hLeft, hRight⟩, hfwd_uc, hinv_uc⟩, hfwd_coe⟩

end LinearRepresentation

end PointwiseContinuousMap
