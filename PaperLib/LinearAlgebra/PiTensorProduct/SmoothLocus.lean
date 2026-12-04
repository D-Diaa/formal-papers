module

public import Mathlib.Topology.MetricSpace.HausdorffDimension

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Smooth Submanifold Loci, Curve-Velocity Tangent Spaces, and Hausdorff Dimension

This module develops the differential and Hausdorff geometry of embedded smooth submanifolds,
intrinsic $d$-dimensional smooth and singular loci, and curve-velocity tangent spaces in real
normed vector spaces without auxiliary chart structures:
1. Smooth points of dimension $d$ (`PiTensorProduct.IsSmoothPointOfDim`), intrinsic smooth and
   singular loci (`PiTensorProduct.smoothLocusOfDim`, `PiTensorProduct.singularLocusOfDim`), and
   smooth embedded $d$-dimensional submanifolds (`PiTensorProduct.IsSmoothSubmanifold`) modeled on
   `EuclideanSpace ℝ (Fin d)`.
2. Translation re-centering (`PiTensorProduct.isSmoothPointOfDim_param_of_chart`), proving that
   `PiTensorProduct.smoothLocusOfDim` agrees locally with $X$ on any chart codomain and is globally
   a smooth embedded $d$-dimensional submanifold
   (`PiTensorProduct.isSmoothSubmanifold_smoothLocusOfDim`),
   together with local closedness (`PiTensorProduct.IsSmoothSubmanifold.isLocallyClosed`,
   `PiTensorProduct.isLocallyClosed_smoothLocusOfDim`) and equivariance under continuous linear
   equivalences (`PiTensorProduct.smoothLocusOfDim_image`,
   `PiTensorProduct.singularLocusOfDim_image`).
3. Curve-velocity tangent vectors (`PiTensorProduct.IsTangentVectorAt`) and tangent spaces
   (`PiTensorProduct.submanifoldTangentSpace`), coincidence of $T_x(X_{\mathrm{sm},d})$ and $T_x X$
   at smooth points, exact range identification $T_x X = \mathrm{im}(D\varphi_0)$, and dimension
   $\dim_{\mathbb{R}} T_x X = d$
   (`PiTensorProduct.IsSmoothPointOfDim.finrank_submanifoldTangentSpace`).
4. Exact Hausdorff dimension $\dim_{\mathrm{H}} X = d$ for nonempty smooth embedded $d$-dimensional
   submanifolds in finite-dimensional real normed spaces
   (`PiTensorProduct.IsSmoothSubmanifold.dimH_eq`,
   `PiTensorProduct.dimH_smoothLocusOfDim_eq`), and nontrivial positive and negative smooth-point
   witnesses on `Fin 2 → ℝ`.

## Main declarations

* `PiTensorProduct.IsSmoothPointOfDim`, `PiTensorProduct.smoothLocusOfDim`,
  `PiTensorProduct.singularLocusOfDim`, `PiTensorProduct.IsSmoothSubmanifold`: intrinsic
  $d$-dimensional smooth points, smooth and singular loci, and smooth embedded submanifolds.
* `PiTensorProduct.isSmoothSubmanifold_smoothLocusOfDim`,
  `PiTensorProduct.IsSmoothSubmanifold.isLocallyClosed`,
  `PiTensorProduct.smoothLocusOfDim_image`: global submanifold regularity, local closedness, and
  continuous-linear-equivalence equivariance of smooth loci.
* `PiTensorProduct.IsTangentVectorAt`, `PiTensorProduct.submanifoldTangentSpace`,
  `PiTensorProduct.IsSmoothPointOfDim.finrank_submanifoldTangentSpace`: curve-velocity tangent
  spaces and their exact dimension $d$ at smooth points.
* `PiTensorProduct.IsSmoothSubmanifold.dimH_eq`, `PiTensorProduct.dimH_smoothLocusOfDim_eq`:
  Hausdorff dimension of nonempty smooth embedded submanifolds and smooth loci.
-/

@[expose] public section

open Set Filter
open scoped ContDiff ENNReal Set.Notation Topology

namespace PiTensorProduct

section SmoothLocusAndSubmanifolds

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A point $x \in E$ is a smooth point of dimension $d$ of $X \subseteq E$ if $x \in X$ and there
exist open neighborhoods $U \subseteq \mathbb{R}^d$ of $0$ (`EuclideanSpace ℝ (Fin d)`) and
$V \subseteq E$ of $x$ together with smooth ($C^\infty$) maps $\varphi : U \to E$ and
$\psi : V \to \mathbb{R}^d$ satisfying $\varphi(0) = x$, $\psi(x) = 0$, $\varphi(U) = X \cap V$,
$\psi(\varphi(u)) = u$ on $U$, and $\varphi(\psi(y)) = y$ on $X \cap V$. -/
def IsSmoothPointOfDim (d : ℕ) (X : Set E) (x : E) : Prop :=
  x ∈ X ∧
    ∃ (U : Set (EuclideanSpace ℝ (Fin d))) (V : Set E)
      (φ : EuclideanSpace ℝ (Fin d) → E) (ψ : E → EuclideanSpace ℝ (Fin d)),
      IsOpen U ∧ 0 ∈ U ∧ IsOpen V ∧ x ∈ V ∧
      ContDiffOn ℝ ∞ φ U ∧ ContDiffOn ℝ ∞ ψ V ∧
      φ 0 = x ∧ ψ x = 0 ∧ φ '' U = X ∩ V ∧
      (∀ u ∈ U, ψ (φ u) = u) ∧ (∀ y ∈ X ∩ V, φ (ψ y) = y)

/-- Logical characterization of `PiTensorProduct.IsSmoothPointOfDim`. -/
@[grind =]
theorem isSmoothPointOfDim_iff {d : ℕ} {X : Set E} {x : E} :
    IsSmoothPointOfDim d X x ↔
      x ∈ X ∧
        ∃ (U : Set (EuclideanSpace ℝ (Fin d))) (V : Set E)
          (φ : EuclideanSpace ℝ (Fin d) → E) (ψ : E → EuclideanSpace ℝ (Fin d)),
          IsOpen U ∧ 0 ∈ U ∧ IsOpen V ∧ x ∈ V ∧
          ContDiffOn ℝ ∞ φ U ∧ ContDiffOn ℝ ∞ ψ V ∧
          φ 0 = x ∧ ψ x = 0 ∧ φ '' U = X ∩ V ∧
          (∀ u ∈ U, ψ (φ u) = u) ∧ (∀ y ∈ X ∩ V, φ (ψ y) = y) :=
  Iff.rfl

/-- The intrinsic $d$-dimensional smooth locus $X_{\mathrm{sm},d}$ of $X \subseteq E$. -/
def smoothLocusOfDim (d : ℕ) (X : Set E) : Set E :=
  {x | IsSmoothPointOfDim d X x}

/-- Unfolding definition of `PiTensorProduct.smoothLocusOfDim`. -/
theorem smoothLocusOfDim_def (d : ℕ) (X : Set E) :
    smoothLocusOfDim d X = {x | IsSmoothPointOfDim d X x} :=
  rfl

/-- Membership in `PiTensorProduct.smoothLocusOfDim`. -/
@[simp, grind =]
theorem mem_smoothLocusOfDim_iff {d : ℕ} {X : Set E} {x : E} :
    x ∈ smoothLocusOfDim d X ↔ IsSmoothPointOfDim d X x :=
  Iff.rfl

/-- The $d$-dimensional smooth locus of $X$ is contained in $X$. -/
theorem smoothLocusOfDim_subset (d : ℕ) (X : Set E) : smoothLocusOfDim d X ⊆ X :=
  fun _ hx ↦ hx.1

/-- The intrinsic $d$-dimensional singular locus
$X_{\mathrm{sing},d} := X \setminus X_{\mathrm{sm},d}$ of $X \subseteq E$. -/
def singularLocusOfDim (d : ℕ) (X : Set E) : Set E :=
  X \ smoothLocusOfDim d X

/-- Unfolding definition of `PiTensorProduct.singularLocusOfDim`. -/
theorem singularLocusOfDim_def (d : ℕ) (X : Set E) :
    singularLocusOfDim d X = X \ smoothLocusOfDim d X :=
  rfl

/-- Membership in `PiTensorProduct.singularLocusOfDim`. -/
@[simp, grind =]
theorem mem_singularLocusOfDim_iff {d : ℕ} {X : Set E} {x : E} :
    x ∈ singularLocusOfDim d X ↔ x ∈ X ∧ ¬ IsSmoothPointOfDim d X x :=
  Iff.rfl

/-- The $d$-dimensional singular locus of $X$ is contained in $X$. -/
theorem singularLocusOfDim_subset (d : ℕ) (X : Set E) : singularLocusOfDim d X ⊆ X :=
  sdiff_subset

/-- Removing `PiTensorProduct.singularLocusOfDim` from $X$ recovers
`PiTensorProduct.smoothLocusOfDim`. -/
@[simp]
theorem diff_singularLocusOfDim_eq (d : ℕ) (X : Set E) :
    X \ singularLocusOfDim d X = smoothLocusOfDim d X := by
  ext x
  simp only [singularLocusOfDim, Set.mem_sdiff, mem_smoothLocusOfDim_iff]
  exact ⟨fun hx ↦ Classical.not_not.mp fun hnsm ↦ hx.2 ⟨hx.1, hnsm⟩,
    fun hsm ↦ ⟨hsm.1, fun hsing ↦ hsing.2 hsm⟩⟩

/-- Decomposition of $X$ into its $d$-dimensional smooth and singular loci. -/
theorem smoothLocusOfDim_union_singularLocusOfDim (d : ℕ) (X : Set E) :
    smoothLocusOfDim d X ∪ singularLocusOfDim d X = X :=
  union_sdiff_cancel (smoothLocusOfDim_subset d X)

/-- A subset $X \subseteq E$ is a smooth embedded $d$-dimensional submanifold of $E$ if every
$x \in X$ is a smooth point of dimension $d$ of $X$. -/
def IsSmoothSubmanifold (d : ℕ) (X : Set E) : Prop :=
  ∀ x ∈ X, IsSmoothPointOfDim d X x

/-- Logical characterization of `PiTensorProduct.IsSmoothSubmanifold`. -/
@[grind =]
theorem isSmoothSubmanifold_iff {d : ℕ} {X : Set E} :
    IsSmoothSubmanifold d X ↔ ∀ x ∈ X, IsSmoothPointOfDim d X x :=
  Iff.rfl

/-- For a smooth embedded $d$-dimensional submanifold $X$, `smoothLocusOfDim d X = X`. -/
theorem IsSmoothSubmanifold.smoothLocusOfDim_eq {d : ℕ} {X : Set E}
    (hX : IsSmoothSubmanifold d X) : smoothLocusOfDim d X = X :=
  Subset.antisymm (smoothLocusOfDim_subset d X) fun x hx ↦ hX x hx

/-- Translation re-centering of a smooth local parametrization and retraction: if $(\varphi, \psi)$
on $(U, V)$ satisfies the $d$-dimensional submanifold chart conditions for $X$, then for every
$u_0 \in U$, the point $\varphi(u_0)$ belongs to `smoothLocusOfDim d X`. -/
theorem isSmoothPointOfDim_param_of_chart {d : ℕ} {X : Set E}
    {U : Set (EuclideanSpace ℝ (Fin d))} {V : Set E}
    {φ : EuclideanSpace ℝ (Fin d) → E} {ψ : E → EuclideanSpace ℝ (Fin d)}
    (hU : IsOpen U) (hV : IsOpen V)
    (hφ : ContDiffOn ℝ ∞ φ U) (hψ : ContDiffOn ℝ ∞ ψ V)
    (him : φ '' U = X ∩ V)
    (hleft : ∀ u ∈ U, ψ (φ u) = u) (hright : ∀ y ∈ X ∩ V, φ (ψ y) = y)
    {u₀ : EuclideanSpace ℝ (Fin d)} (hu₀ : u₀ ∈ U) :
    IsSmoothPointOfDim d X (φ u₀) := by
  have hmem : φ u₀ ∈ X ∩ V := him ▸ mem_image_of_mem φ hu₀
  refine ⟨hmem.1, (· + u₀) ⁻¹' U, V, fun v ↦ φ (v + u₀), fun y ↦ ψ y - u₀,
    hU.preimage (continuous_id.add continuous_const), by simpa using hu₀,
    hV, hmem.2,
    hφ.comp (contDiff_id.add contDiff_const).contDiffOn (fun _ hv ↦ hv),
    hψ.sub contDiffOn_const,
    by simp, by simp [hleft u₀ hu₀], ?_,
    fun v hv ↦ by simp [hleft (v + u₀) hv],
    fun y hy ↦ by simp [sub_add_cancel, hright y hy]⟩
  ext y
  refine ⟨fun ⟨v, hv, hvy⟩ ↦ hvy ▸ him ▸ mem_image_of_mem φ hv, fun hy ↦ ?_⟩
  rcases him.symm ▸ hy with ⟨u, hu, rfl⟩
  exact ⟨u - u₀, by simpa [sub_add_cancel] using hu, by simp [sub_add_cancel]⟩

/-- On the ambient open neighborhood $V$ of any $d$-dimensional smooth chart of $X$,
`smoothLocusOfDim d X` coincides with $X$. -/
theorem smoothLocusOfDim_inter_codomain_eq {d : ℕ} {X : Set E}
    {U : Set (EuclideanSpace ℝ (Fin d))} {V : Set E}
    {φ : EuclideanSpace ℝ (Fin d) → E} {ψ : E → EuclideanSpace ℝ (Fin d)}
    (hU : IsOpen U) (hV : IsOpen V)
    (hφ : ContDiffOn ℝ ∞ φ U) (hψ : ContDiffOn ℝ ∞ ψ V)
    (him : φ '' U = X ∩ V)
    (hleft : ∀ u ∈ U, ψ (φ u) = u) (hright : ∀ y ∈ X ∩ V, φ (ψ y) = y) :
    smoothLocusOfDim d X ∩ V = X ∩ V := by
  ext y
  refine ⟨fun hy ↦ ⟨hy.1.1, hy.2⟩, fun hy ↦ ⟨?_, hy.2⟩⟩
  rcases him.symm ▸ hy with ⟨u₀, hu₀, rfl⟩
  exact isSmoothPointOfDim_param_of_chart hU hV hφ hψ him hleft hright hu₀

/-- For any subset $X \subseteq E$ and $d \in \mathbb{N}$, `PiTensorProduct.smoothLocusOfDim d X`
is globally a smooth embedded $d$-dimensional submanifold of $E$. -/
theorem isSmoothSubmanifold_smoothLocusOfDim (d : ℕ) (X : Set E) :
    IsSmoothSubmanifold d (smoothLocusOfDim d X) := by
  rintro x hx
  rcases hx with ⟨hxX, U, V, φ, ψ, hU, h0U, hV, hxV, hφ, hψ, hφ0, hψx, him, hleft, hright⟩
  have hinter : smoothLocusOfDim d X ∩ V = X ∩ V :=
    smoothLocusOfDim_inter_codomain_eq hU hV hφ hψ him hleft hright
  refine ⟨⟨hxX, U, V, φ, ψ, hU, h0U, hV, hxV, hφ, hψ, hφ0, hψx, him, hleft, hright⟩,
    U, V, φ, ψ, hU, h0U, hV, hxV, hφ, hψ, hφ0, hψx, hinter.symm ▸ him, hleft, ?_⟩
  intro y hy
  exact hright y (hinter ▸ hy)

/-- Every smooth embedded $d$-dimensional submanifold $X \subseteq E$ is locally closed in $E$. -/
theorem IsSmoothSubmanifold.isLocallyClosed {d : ℕ} {X : Set E}
    (hX : IsSmoothSubmanifold d X) : IsLocallyClosed X := by
  rw [isLocallyClosed_iff_isLocallyClosedAt]
  intro x hx
  rcases hX x hx with ⟨_, U, V, φ, ψ, hU, h0U, hV, hxV, hφ, hψ, _, hψx, him, _, hright⟩
  let W : Set E := {y ∈ V | ψ y ∈ U}
  have hW_open : IsOpen W := hψ.continuousOn.isOpen_inter_preimage hV hU
  have hxW : x ∈ W := ⟨hxV, hψx.symm ▸ h0U⟩
  have hXW_eq : W ↓∩ X = {y : W | φ (ψ y.1) = y.1} := by
    ext ⟨y, hyV, hyU⟩
    simp only [mem_preimage, mem_ofPred_eq]
    refine ⟨fun hyX ↦ hright y ⟨hyX, hyV⟩, fun heq ↦ ?_⟩
    have hmem : φ (ψ y) ∈ X ∩ V := him ▸ mem_image_of_mem φ hyU
    exact heq ▸ hmem.1
  have hcont_comp : Continuous fun y : W ↦ φ (ψ y.1) :=
    hφ.continuousOn.comp_continuous (hψ.continuousOn.comp_continuous continuous_subtype_val
      fun y ↦ y.2.1) fun y ↦ y.2.2
  have hclosed : IsClosed (W ↓∩ X) := by
    rw [hXW_eq]
    exact isClosed_eq hcont_comp continuous_subtype_val
  exact isLocallyClosedAt_iff_exists_isClosed_preimage_val.mpr ⟨W, hW_open.mem_nhds hxW, hclosed⟩

/-- For any subset $X \subseteq E$ and $d \in \mathbb{N}$, `PiTensorProduct.smoothLocusOfDim d X`
is locally closed in $E$. -/
theorem isLocallyClosed_smoothLocusOfDim (d : ℕ) (X : Set E) :
    IsLocallyClosed (smoothLocusOfDim d X) :=
  (isSmoothSubmanifold_smoothLocusOfDim d X).isLocallyClosed

/-- Pushforward of `PiTensorProduct.IsSmoothPointOfDim` along a continuous $\mathbb{R}$-linear
equivalence. -/
theorem IsSmoothPointOfDim.image_continuousLinearEquiv (e : E ≃L[ℝ] F) {d : ℕ} {X : Set E} {x : E}
    (hx : IsSmoothPointOfDim d X x) :
    IsSmoothPointOfDim d (e '' X) (e x) := by
  rcases hx with ⟨hxX, U, V, φ, ψ, hU, h0U, hV, hxV, hφ, hψ, hφ0, hψx, him, hleft, hright⟩
  refine ⟨mem_image_of_mem e hxX, U, e.symm ⁻¹' V, e ∘ φ, ψ ∘ e.symm,
    hU, h0U, hV.preimage e.symm.continuous, by simpa using hxV,
    e.contDiff.comp_contDiffOn hφ,
    hψ.comp e.symm.contDiff.contDiffOn (fun _ hy ↦ hy),
    by simp [hφ0], by simp [hψx], ?_,
    fun u hu ↦ by simp [hleft u hu],
    fun y ⟨⟨z, hz, hzy⟩, hyV⟩ ↦ by
      subst hzy
      simpa using congrArg e (hright z ⟨hz, by simpa using hyV⟩)⟩
  ext y
  simp only [Function.comp_apply, mem_image, mem_inter_iff, mem_preimage]
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hmem : φ u ∈ X ∩ V := him ▸ mem_image_of_mem φ hu
    exact ⟨⟨φ u, hmem.1, rfl⟩, by simpa using hmem.2⟩
  · rintro ⟨⟨z, hz, rfl⟩, hzV⟩
    have hmem : z ∈ φ '' U := him.symm ▸ ⟨hz, by simpa using hzV⟩
    rcases hmem with ⟨u, hu, rfl⟩
    exact ⟨u, hu, rfl⟩

/-- Equivariance of `PiTensorProduct.smoothLocusOfDim` under continuous $\mathbb{R}$-linear
equivalences. -/
theorem smoothLocusOfDim_image (e : E ≃L[ℝ] F) (d : ℕ) (X : Set E) :
    smoothLocusOfDim d (e '' X) = e '' smoothLocusOfDim d X := by
  ext y
  constructor
  · intro hy
    rcases hy.1 with ⟨x, hxX, rfl⟩
    have hx' := hy.image_continuousLinearEquiv e.symm
    have hset : e.symm '' (e '' X) = X := e.symm_image_image X
    rw [hset, e.symm_apply_apply] at hx'
    exact ⟨x, hx', rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact hx.image_continuousLinearEquiv e

/-- Equivariance of `PiTensorProduct.singularLocusOfDim` under continuous $\mathbb{R}$-linear
equivalences. -/
theorem singularLocusOfDim_image (e : E ≃L[ℝ] F) (d : ℕ) (X : Set E) :
    singularLocusOfDim d (e '' X) = e '' singularLocusOfDim d X := by
  rw [singularLocusOfDim_def, singularLocusOfDim_def, smoothLocusOfDim_image,
    image_sdiff e.injective]

/-- Continuous $\mathbb{R}$-linear equivalences preserve smooth embedded $d$-dimensional
submanifolds. -/
theorem IsSmoothSubmanifold.image_continuousLinearEquiv (e : E ≃L[ℝ] F) {d : ℕ} {X : Set E}
    (hX : IsSmoothSubmanifold d X) : IsSmoothSubmanifold d (e '' X) := by
  rintro _ ⟨x, hx, rfl⟩
  exact (hX x hx).image_continuousLinearEquiv e

/-- Continuous $\mathbb{R}$-linear equivalences preserve local closedness. -/
theorem isLocallyClosed_image_continuousLinearEquiv (e : E ≃L[ℝ] F) {X : Set E}
    (hX : IsLocallyClosed X) : IsLocallyClosed (e '' X) := by
  have heq : e '' X = e.symm ⁻¹' X := e.image_eq_preimage_symm X
  rw [heq]
  exact hX.preimage e.symm.continuous

end SmoothLocusAndSubmanifolds

section CurveVelocityTangentSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A vector $v \in E$ is a curve-velocity tangent vector to $X \subseteq E$ at $x \in E$ if there
exists a curve $\gamma : \mathbb{R} \to E$ that is $C^\infty$ at $0$ with $\gamma(0) = x$,
$\gamma(t) \in X$ eventually near $0$, and $\gamma'(0) = v$. -/
def IsTangentVectorAt (X : Set E) (x v : E) : Prop :=
  ∃ γ : ℝ → E, ContDiffAt ℝ ∞ γ 0 ∧ γ 0 = x ∧ (∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ X) ∧ HasDerivAt γ v 0

/-- Logical characterization of `PiTensorProduct.IsTangentVectorAt`. -/
@[grind =]
theorem isTangentVectorAt_iff {X : Set E} {x v : E} :
    IsTangentVectorAt X x v ↔
      ∃ γ : ℝ → E, ContDiffAt ℝ ∞ γ 0 ∧ γ 0 = x ∧
        (∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ X) ∧ HasDerivAt γ v 0 :=
  Iff.rfl

/-- The curve-velocity tangent space $T_x X \le E$ of $X \subseteq E$ at $x \in E$, defined as the
$\mathbb{R}$-linear span of all curve-velocity tangent vectors to $X$ at $x$. -/
def submanifoldTangentSpace (X : Set E) (x : E) : Submodule ℝ E :=
  Submodule.span ℝ {v : E | IsTangentVectorAt X x v}

/-- Unfolding definition of `PiTensorProduct.submanifoldTangentSpace`. -/
theorem submanifoldTangentSpace_def (X : Set E) (x : E) :
    submanifoldTangentSpace X x = Submodule.span ℝ {v : E | IsTangentVectorAt X x v} :=
  rfl

/-- Every curve-velocity tangent vector to $X$ at $x$ belongs to
`PiTensorProduct.submanifoldTangentSpace X x`. -/
theorem IsTangentVectorAt.mem_submanifoldTangentSpace {X : Set E} {x v : E}
    (hv : IsTangentVectorAt X x v) : v ∈ submanifoldTangentSpace X x :=
  Submodule.subset_span hv

/-- At any smooth point $x$ of dimension $d$ of $X$, the tangent space of
`PiTensorProduct.smoothLocusOfDim d X` at $x$ coincides with the tangent space of $X$ at $x$. -/
theorem IsSmoothPointOfDim.submanifoldTangentSpace_smoothLocusOfDim_eq {d : ℕ} {X : Set E} {x : E}
    (hx : IsSmoothPointOfDim d X x) :
    submanifoldTangentSpace (smoothLocusOfDim d X) x = submanifoldTangentSpace X x := by
  rcases hx with ⟨_, U, V, φ, ψ, hU, _, hV, hxV, hφ, hψ, _, _, him, hleft, hright⟩
  have hinter : smoothLocusOfDim d X ∩ V = X ∩ V :=
    smoothLocusOfDim_inter_codomain_eq hU hV hφ hψ him hleft hright
  have htan : {v : E | IsTangentVectorAt (smoothLocusOfDim d X) x v} =
      {v : E | IsTangentVectorAt X x v} := by
    ext v
    simp only [mem_ofPred_eq, isTangentVectorAt_iff]
    refine exists_congr fun γ ↦ and_congr_right fun hγ_smooth ↦ and_congr_right fun hγ0 ↦
      and_congr_left fun _ ↦ ?_
    have hV_ev : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ V :=
      hγ_smooth.continuousAt.tendsto (hγ0.symm ▸ hV.mem_nhds hxV)
    refine ⟨fun h ↦ h.mono fun _ ht ↦ smoothLocusOfDim_subset d X ht, fun h ↦ ?_⟩
    filter_upwards [h, hV_ev] with t htX htV
    exact ((Set.ext_iff.mp hinter (γ t)).mpr ⟨htX, htV⟩).1
  rw [submanifoldTangentSpace_def, submanifoldTangentSpace_def, htan]

/-- If $(\varphi, \psi)$ on $(U, V)$ is a $d$-dimensional smooth chart of $X$ centered at $x$, then
the curve-velocity tangent space $T_x X$ equals the range of the Fréchet derivative
$D\varphi_0 : \mathbb{R}^d \to E$, and $D\psi_x \circ D\varphi_0 = \mathrm{id}_{\mathbb{R}^d}$. -/
theorem submanifoldTangentSpace_eq_range_fderiv_of_chart {d : ℕ} {X : Set E} {x : E}
    {U : Set (EuclideanSpace ℝ (Fin d))} {V : Set E}
    {φ : EuclideanSpace ℝ (Fin d) → E} {ψ : E → EuclideanSpace ℝ (Fin d)}
    (hU : IsOpen U) (h0U : 0 ∈ U) (hV : IsOpen V) (hxV : x ∈ V)
    (hφ : ContDiffOn ℝ ∞ φ U) (hψ : ContDiffOn ℝ ∞ ψ V)
    (hφ0 : φ 0 = x) (him : φ '' U = X ∩ V)
    (hleft : ∀ u ∈ U, ψ (φ u) = u) (hright : ∀ y ∈ X ∩ V, φ (ψ y) = y) :
    submanifoldTangentSpace X x = LinearMap.range (fderiv ℝ φ 0).toLinearMap ∧
      (fderiv ℝ ψ x).comp (fderiv ℝ φ 0) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
  have hφ_at : ContDiffAt ℝ ∞ φ 0 := hφ.contDiffAt (hU.mem_nhds h0U)
  have hψ_at : ContDiffAt ℝ ∞ ψ x := hψ.contDiffAt (hV.mem_nhds hxV)
  have hφ_diff : DifferentiableAt ℝ φ 0 := hφ_at.differentiableAt (by simp)
  have hψ_diff : DifferentiableAt ℝ ψ x := hψ_at.differentiableAt (by simp)
  have hleft_ev : (ψ ∘ φ) =ᶠ[𝓝 0] id := by
    filter_upwards [hU.mem_nhds h0U] with u hu
    exact hleft u hu
  have hψ_fderiv : HasFDerivAt ψ (fderiv ℝ ψ x) (φ 0) := by
    rw [hφ0]
    exact hψ_diff.hasFDerivAt
  have hcomp_deriv : HasFDerivAt (ψ ∘ φ) ((fderiv ℝ ψ x).comp (fderiv ℝ φ 0)) 0 :=
    hψ_fderiv.comp 0 hφ_diff.hasFDerivAt
  have hid_deriv : HasFDerivAt (ψ ∘ φ) (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) 0 :=
    (hasFDerivAt_id (0 : EuclideanSpace ℝ (Fin d))).congr_of_eventuallyEq hleft_ev
  have hl_inv : (fderiv ℝ ψ x).comp (fderiv ℝ φ 0) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) :=
    hcomp_deriv.unique hid_deriv
  refine ⟨le_antisymm ?_ ?_, hl_inv⟩
  · rw [submanifoldTangentSpace_def, Submodule.span_le]
    rintro v ⟨γ, hγ_smooth, hγ0, hγX, hγ'⟩
    have hγV : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ V :=
      hγ_smooth.continuousAt.tendsto (hγ0.symm ▸ hV.mem_nhds hxV)
    have hγ_eq : (fun t ↦ φ (ψ (γ t))) =ᶠ[𝓝 (0 : ℝ)] γ := by
      filter_upwards [hγX, hγV] with t htX htV
      exact hright (γ t) ⟨htX, htV⟩
    have hψx : ψ x = 0 := by rw [← hφ0, hleft 0 h0U]
    have hψ_at_γ0 : HasFDerivAt ψ (fderiv ℝ ψ x) (γ 0) := by
      rw [hγ0]
      exact hψ_diff.hasFDerivAt
    have hd_ψγ : HasDerivAt (fun t ↦ ψ (γ t)) (fderiv ℝ ψ x v) 0 :=
      hψ_at_γ0.comp_hasDerivAt 0 hγ'
    have hφ_at_ψγ0 : HasFDerivAt φ (fderiv ℝ φ 0) (ψ (γ 0)) := by
      rw [hγ0, hψx]
      exact hφ_diff.hasFDerivAt
    have hd_φψγ : HasDerivAt (fun t ↦ φ (ψ (γ t))) (fderiv ℝ φ 0 (fderiv ℝ ψ x v)) 0 :=
      hφ_at_ψγ0.comp_hasDerivAt 0 hd_ψγ
    have hv_eq : fderiv ℝ φ 0 (fderiv ℝ ψ x v) = v :=
      hd_φψγ.unique (hγ'.congr_of_eventuallyEq hγ_eq)
    exact ⟨fderiv ℝ ψ x v, hv_eq⟩
  · rintro _ ⟨w, rfl⟩
    apply IsTangentVectorAt.mem_submanifoldTangentSpace
    let c : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ t • w
    have hc_smooth : ContDiff ℝ ∞ c := contDiff_id.smul contDiff_const
    have hc0 : c 0 = 0 := zero_smul ℝ w
    refine ⟨φ ∘ c, ?_, by simp [c, hφ0], ?_, ?_⟩
    · exact (hc0.symm ▸ hφ_at).comp 0 hc_smooth.contDiffAt
    · filter_upwards [hc_smooth.continuous.tendsto 0 (hc0.symm ▸ hU.mem_nhds h0U)] with t htU
      exact (him ▸ mem_image_of_mem φ htU).1
    · have hc_deriv : HasDerivAt c w 0 := by
        simpa [one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const w
      have hφ_at_c0 : HasFDerivAt φ (fderiv ℝ φ 0) (c 0) := by
        rw [hc0]
        exact hφ_diff.hasFDerivAt
      exact hφ_at_c0.comp_hasDerivAt 0 hc_deriv

/-- At any smooth point $x$ of dimension $d$ of $X \subseteq E$, the curve-velocity tangent space
$T_x X$ has $\mathbb{R}$-vector-space dimension $d$. -/
theorem IsSmoothPointOfDim.finrank_submanifoldTangentSpace {d : ℕ} {X : Set E} {x : E}
    (hx : IsSmoothPointOfDim d X x) :
    Module.finrank ℝ (submanifoldTangentSpace X x) = d := by
  rcases hx with ⟨_, U, V, φ, ψ, hU, h0U, hV, hxV, hφ, hψ, hφ0, _, him, hleft, hright⟩
  obtain ⟨hrange, hl_inv⟩ :=
    submanifoldTangentSpace_eq_range_fderiv_of_chart hU h0U hV hxV hφ hψ hφ0 him hleft hright
  have hinj : Function.Injective (fderiv ℝ φ 0).toLinearMap := fun u₁ u₂ hu ↦ by
    have hcomp := congrArg (fderiv ℝ ψ x) hu
    simpa using (DFunLike.congr_fun hl_inv u₁).symm.trans
      (hcomp.trans (DFunLike.congr_fun hl_inv u₂))
  rw [hrange, LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace_fin]

end CurveVelocityTangentSpace

section HausdorffDimension

/-- In a finite-dimensional real normed space $E$, every nonempty smooth embedded $d$-dimensional
submanifold $X \subseteq E$ has Hausdorff dimension $\dim_{\mathrm{H}} X = d$. -/
theorem IsSmoothSubmanifold.dimH_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {d : ℕ} {X : Set E}
    (hX : IsSmoothSubmanifold d X) (hne : X.Nonempty) :
    dimH X = d := by
  refine le_antisymm ?_ ?_
  · have hchart : ∀ z : X, ∃ (U : Set (EuclideanSpace ℝ (Fin d))) (V : Set E)
        (φ : EuclideanSpace ℝ (Fin d) → E) (ψ : E → EuclideanSpace ℝ (Fin d)),
        IsOpen U ∧ 0 ∈ U ∧ IsOpen V ∧ (z : E) ∈ V ∧
        ContDiffOn ℝ ∞ φ U ∧ ContDiffOn ℝ ∞ ψ V ∧
        φ 0 = z ∧ ψ z = 0 ∧ φ '' U = X ∩ V ∧
        (∀ u ∈ U, ψ (φ u) = u) ∧ (∀ y ∈ X ∩ V, φ (ψ y) = y) :=
      fun z ↦ (hX z.1 z.2).2
    choose U V φ ψ hU h0U hV hzV hφ hψ _ hψz _ _ hright using hchart
    let W : X → Set E := fun z ↦ {y ∈ V z | ψ z y ∈ U z}
    have hW_open : ∀ z : X, IsOpen (W z) := fun z ↦
      (hψ z).continuousOn.isOpen_inter_preimage (hV z) (hU z)
    have hzW : ∀ z : X, (z : E) ∈ W z := fun z ↦ ⟨hzV z, (hψz z).symm ▸ h0U z⟩
    obtain ⟨T, hT_count, hT_eq⟩ := TopologicalSpace.isOpen_iUnion_countable W hW_open
    have hX_sub : X ⊆ ⋃ z ∈ T, φ z '' U z := by
      intro x hx
      have hx_union : x ∈ ⋃ z : X, W z := mem_iUnion.mpr ⟨⟨x, hx⟩, hzW ⟨x, hx⟩⟩
      rw [← hT_eq] at hx_union
      rcases mem_iUnion₂.mp hx_union with ⟨z, hzT, hxV_z, hxU_z⟩
      exact mem_iUnion₂.mpr ⟨z, hzT, ψ z x, hxU_z, hright z x ⟨hx, hxV_z⟩⟩
    calc
      dimH X ≤ dimH (⋃ z ∈ T, φ z '' U z) := dimH_mono hX_sub
      _ = ⨆ z ∈ T, dimH (φ z '' U z) := dimH_bUnion hT_count _
      _ ≤ d := iSup₂_le fun z _ ↦ ?_
    calc
      dimH (φ z '' U z) ≤ dimH (U z) :=
        ((hφ z).differentiableOn (by simp)).dimH_image_le
      _ ≤ dimH (univ : Set (EuclideanSpace ℝ (Fin d))) := dimH_mono (subset_univ _)
      _ = Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := Real.dimH_univ_eq_finrank _
      _ = d := by rw [finrank_euclideanSpace_fin]
  · rcases hne with ⟨x₀, hx₀⟩
    rcases hX x₀ hx₀ with ⟨_, U, V, φ, ψ, hU, h0U, hV, hx₀V, hφ, hψ, hφ0, _, him, hleft, _⟩
    have hpre_open : IsOpen (U ∩ φ ⁻¹' V) :=
      hφ.continuousOn.isOpen_inter_preimage hU hV
    have h0_mem : (0 : EuclideanSpace ℝ (Fin d)) ∈ U ∩ φ ⁻¹' V := ⟨h0U, by simp [hφ0, hx₀V]⟩
    have hball_sub : U ∩ φ ⁻¹' V ⊆ ψ '' (X ∩ V) := by
      rintro u ⟨huU, huV⟩
      have hmem : φ u ∈ X ∩ V := him ▸ mem_image_of_mem φ huU
      exact ⟨φ u, hmem, hleft u huU⟩
    have hdimU : dimH (U ∩ φ ⁻¹' V) = d := by
      rw [Real.dimH_of_mem_nhds (hpre_open.mem_nhds h0_mem), finrank_euclideanSpace_fin]
    calc
      (d : ℝ≥0∞) = dimH (U ∩ φ ⁻¹' V) := hdimU.symm
      _ ≤ dimH (ψ '' (X ∩ V)) := dimH_mono hball_sub
      _ ≤ dimH (X ∩ V) := ((hψ.mono inter_subset_right).differentiableOn (by simp)).dimH_image_le
      _ ≤ dimH X := dimH_mono inter_subset_left

/-- In a finite-dimensional real normed space $E$, whenever `PiTensorProduct.smoothLocusOfDim d X`
is nonempty, its Hausdorff dimension equals $d$. -/
theorem dimH_smoothLocusOfDim_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {d : ℕ} {X : Set E}
    (hne : (smoothLocusOfDim d X).Nonempty) :
    dimH (smoothLocusOfDim d X) = d :=
  (isSmoothSubmanifold_smoothLocusOfDim d X).dimH_eq hne

end HausdorffDimension

section NonVacuityWitnesses

/-- Positive non-vacuity witness on the nontrivial space `Fin 2 → ℝ`: the origin `(0, 0)` is a
$1$-dimensional smooth point of the coordinate axis `{x : Fin 2 → ℝ | x 1 = 0}`. -/
theorem exists_nontrivial_isSmoothPointOfDim :
    ∃ (X : Set (Fin 2 → ℝ)) (x : Fin 2 → ℝ),
      Nontrivial (Fin 2 → ℝ) ∧ X ≠ ∅ ∧ X ≠ univ ∧ IsSmoothPointOfDim 1 X x := by
  let X : Set (Fin 2 → ℝ) := {x | x 1 = 0}
  let φ : EuclideanSpace ℝ (Fin 1) → (Fin 2 → ℝ) := fun u i ↦ if i = 0 then u 0 else 0
  let ψ : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 1) :=
    fun y ↦ (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ y 0)
  have hφ_smooth : ContDiff ℝ ∞ φ := by
    rw [contDiff_pi]
    intro i
    by_cases hi : i = 0
    · subst hi
      simpa [φ] using (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
    · simpa [φ, hi] using contDiff_const
  have hψ_smooth : ContDiff ℝ ∞ ψ :=
    (EuclideanSpace.equiv (Fin 1) ℝ).symm.contDiff.comp
      (contDiff_pi.mpr fun _ ↦ contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0)
  refine ⟨X, 0, inferInstance, nonempty_iff_ne_empty.mp ⟨0, rfl⟩, ?_, ?_⟩
  · intro huniv
    have hmem : (fun _ : Fin 2 ↦ (1 : ℝ)) ∈ X := huniv.symm ▸ mem_univ _
    exact one_ne_zero hmem
  · refine ⟨rfl, univ, univ, φ, ψ, isOpen_univ, mem_univ 0, isOpen_univ, mem_univ 0,
      hφ_smooth.contDiffOn, hψ_smooth.contDiffOn, ?_, ?_, ?_, ?_, ?_⟩
    · ext i
      by_cases hi : i = 0 <;> simp [φ, hi]
    · ext j
      fin_cases j
      simp [ψ]
    · ext y
      simp only [mem_image, mem_univ, true_and, inter_univ, X, mem_ofPred_eq]
      refine ⟨fun ⟨u, hu⟩ ↦ by rw [← hu]; simp [φ], fun hy1 ↦ ⟨ψ y, ?_⟩⟩
      ext i
      by_cases hi : i = 0
      · subst hi; simp [φ, ψ]
      · have hi1 : i = 1 := by omega
        subst hi1; simp [φ, hy1]
    · intro u _
      ext j
      have hj0 : j = 0 := Subsingleton.elim j 0
      subst hj0
      simp [φ, ψ]
    · intro y ⟨hy1, _⟩
      have hy1_eq : y 1 = 0 := hy1
      ext i
      by_cases hi : i = 0
      · subst hi; simp [φ, ψ]
      · have hi1 : i = 1 := by omega
        subst hi1; simp [φ, hy1_eq]

/-- Negative non-tautology witness on the nontrivial space `Fin 2 → ℝ`: the origin `(0, 0)` of the
transverse axis cross `{x : Fin 2 → ℝ | x 0 * x 1 = 0}` belongs to the $1$-dimensional singular
locus `singularLocusOfDim 1 X` (its curve-velocity tangent space at `0` has dimension `2 ≠ 1`). -/
theorem exists_nontrivial_mem_singularLocusOfDim :
    ∃ (X : Set (Fin 2 → ℝ)) (x : Fin 2 → ℝ),
      Nontrivial (Fin 2 → ℝ) ∧ x ∈ singularLocusOfDim 1 X := by
  let X : Set (Fin 2 → ℝ) := {x | x 0 * x 1 = 0}
  refine ⟨X, 0, inferInstance, by simp [X], fun hsm ↦ ?_⟩
  let b := Pi.basisFun ℝ (Fin 2)
  have hb0 : IsTangentVectorAt X 0 (b 0) := by
    refine ⟨fun t ↦ t • b 0, (contDiff_id.smul contDiff_const).contDiffAt, zero_smul ℝ (b 0),
      Eventually.of_forall fun t ↦ ?_, ?_⟩
    · simp [X, b]
    · simpa [one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const (b 0)
  have hb1 : IsTangentVectorAt X 0 (b 1) := by
    refine ⟨fun t ↦ t • b 1, (contDiff_id.smul contDiff_const).contDiffAt, zero_smul ℝ (b 1),
      Eventually.of_forall fun t ↦ ?_, ?_⟩
    · simp [X, b]
    · simpa [one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const (b 1)
  have htop : submanifoldTangentSpace X 0 = ⊤ := by
    rw [eq_top_iff]
    intro v _
    rw [← b.sum_repr v, Fin.sum_univ_two]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ hb0.mem_submanifoldTangentSpace)
      (Submodule.smul_mem _ _ hb1.mem_submanifoldTangentSpace)
  have hdim := hsm.finrank_submanifoldTangentSpace
  rw [htop, finrank_top, Module.finrank_fin_fun] at hdim
  omega

/-- Negative non-tautology witness for `PiTensorProduct.IsSmoothSubmanifold` on `Fin 2 → ℝ`: the
nonempty transverse axis cross `{x : Fin 2 → ℝ | x 0 * x 1 = 0}` is not a $1$-dimensional smooth
submanifold. -/
theorem exists_nontrivial_not_isSmoothSubmanifold :
    ∃ X : Set (Fin 2 → ℝ), Nontrivial (Fin 2 → ℝ) ∧ X.Nonempty ∧ ¬ IsSmoothSubmanifold 1 X := by
  obtain ⟨X, x, hnt, hx⟩ := exists_nontrivial_mem_singularLocusOfDim
  rw [mem_singularLocusOfDim_iff] at hx
  exact ⟨X, hnt, ⟨x, hx.1⟩, fun hsm ↦ hx.2 (hsm x hx.1)⟩

/-- Negative non-tautology witness for `PiTensorProduct.IsTangentVectorAt` on `Fin 2 → ℝ`: the
normal unit vector `Pi.single 1 1` is not a curve-velocity tangent vector at `0` to the horizontal
coordinate axis `{x : Fin 2 → ℝ | x 1 = 0}`. -/
theorem exists_nontrivial_not_isTangentVectorAt :
    ∃ (X : Set (Fin 2 → ℝ)) (x v : Fin 2 → ℝ),
      Nontrivial (Fin 2 → ℝ) ∧ x ∈ X ∧ v ≠ 0 ∧ ¬ IsTangentVectorAt X x v := by
  let X : Set (Fin 2 → ℝ) := {x | x 1 = 0}
  let v : Fin 2 → ℝ := Pi.single (1 : Fin 2) (1 : ℝ)
  have hv_ne : v ≠ 0 := by
    intro h0
    have h1 : v 1 = 0 := congrArg (fun f : Fin 2 → ℝ ↦ f 1) h0
    simp [v] at h1
  refine ⟨X, 0, v, inferInstance, rfl, hv_ne, ?_⟩
  rintro ⟨γ, _, _, hγX, hγ'⟩
  have hproj : HasDerivAt (fun t ↦ γ t 1) (v 1) 0 :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ)
      (1 : Fin 2)).hasFDerivAt).comp_hasDerivAt 0 hγ'
  have hzero : HasDerivAt (fun t ↦ γ t 1) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq (hγX.mono fun _ ht ↦ ht)
  have h10 : v 1 = 0 := hproj.unique hzero
  simp [v] at h10

end NonVacuityWitnesses

end PiTensorProduct
