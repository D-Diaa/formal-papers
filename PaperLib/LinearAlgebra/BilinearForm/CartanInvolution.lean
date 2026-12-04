module

public import PaperLib.LinearAlgebra.BilinearForm.RealSlice
public import PaperLib.LinearAlgebra.QuadraticForm.Signature
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import TauCeti.LinearAlgebra.BilinearForm.Isometry
public import TauCeti.Topology.Algebra.Module.GeneralLinearGroup

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Linear Cartan Involutions, Weyl Unitary Slices, and Real Polar Path-Conjugacy

This module develops linear Cartan involutions of real symmetric bilinear forms, their `±1`
eigenspace decompositions and signature formulas, existence on finite-dimensional nondegenerate
symmetric bilinear spaces, the Weyl unitary trick in `ℂ ⊗[ℝ] V`, and real spectral polar
path-conjugacy inside the identity path component of `g.isometryGroup`.

## Main declarations

* `LinearMap.BilinForm.IsCartanInvolution`, `LinearMap.BilinForm.posEigen`,
  `LinearMap.BilinForm.negEigen`: linear Cartan involutions, complementary `g`-orthogonal `±1`
  eigenspaces, positive/negative definiteness on `posEigen`/`negEigen`, and inertia-index formulas
  `finrank ℝ (posEigen θ) = sigPos g.toQuadraticMap` and
  `finrank ℝ (negEigen θ) = sigNeg g.toQuadraticMap`.
* `LinearMap.BilinForm.exists_isCartanInvolution`, `LinearMap.BilinForm.realEmbeddedSlice`,
  `LinearMap.BilinForm.weylUnitarySlice`,
  `LinearMap.BilinForm.IsCartanInvolution.isCompactRealSlice_weylUnitarySlice`: existence of
  linear Cartan involutions and the Weyl unitary compact real slice `posEigen θ ⊕ i • negEigen θ`
  inside `(ℂ ⊗[ℝ] V, g.baseChange ℂ)` compatible with `1 ⊗ V`.
* `LinearMap.BilinForm.polarPath`, `LinearMap.BilinForm.joined_one_polarPath`,
  `LinearMap.BilinForm.polarPath_neg_half_comp_comp_polarPath_half`,
  `LinearMap.BilinForm.polarPath_map_bilin`: continuous one-parameter subgroup
  `t ↦ (θ₁ ∘ θ₂)^t` inside `g.isometryGroup` joining `1` to `θ₁ ∘ θ₂`, conjugating `θ₁` to `θ₂`
  at `t = 1 / 2`, and preserving any bilinear multiplication preserved by both `θ₁` and `θ₂`.
-/

public section

open scoped ComplexConjugate TensorProduct

namespace LinearMap.BilinForm

section DiagonalActionHelper

/-- Diagonal `𝕜`-linear equivalence scaling a finite basis `b` by nonzero scalars `d i`. -/
private noncomputable def diagLinearEquiv {𝕜 M ι : Type*} [Field 𝕜] [AddCommGroup M]
    [Module 𝕜 M] [Fintype ι] (b : Module.Basis ι 𝕜 M) (d : ι → 𝕜) (hd : ∀ i, d i ≠ 0) :
    M ≃ₗ[𝕜] M :=
  b.equivFun.trans ((LinearEquiv.piCongrRight fun i ↦
    LinearEquiv.smulOfNeZero 𝕜 𝕜 (d i) (hd i)).trans b.equivFun.symm)

private lemma diagLinearEquiv_repr_apply {𝕜 M ι : Type*} [Field 𝕜] [AddCommGroup M]
    [Module 𝕜 M] [Fintype ι] (b : Module.Basis ι 𝕜 M) (d : ι → 𝕜) (hd : ∀ i, d i ≠ 0)
    (v : M) (i : ι) :
    b.repr (diagLinearEquiv b d hd v) i = d i * b.repr v i := by
  change b.equivFun (b.equivFun.symm fun j ↦ d j • b.equivFun v j) i = d i * b.repr v i
  rw [b.equivFun.apply_symm_apply]
  exact smul_eq_mul (d i) (b.repr v i)

private lemma diagLinearEquiv_apply_basis {𝕜 M ι : Type*} [Field 𝕜] [AddCommGroup M]
    [Module 𝕜 M] [Fintype ι] (b : Module.Basis ι 𝕜 M) (d : ι → 𝕜) (hd : ∀ i, d i ≠ 0) (i : ι) :
    diagLinearEquiv b d hd (b i) = d i • b i := by
  classical
  refine b.ext_elem fun k ↦ ?_
  rw [diagLinearEquiv_repr_apply, map_smul, b.repr_self, Finsupp.coe_smul, Pi.smul_apply,
    smul_eq_mul, Finsupp.single_apply]
  split_ifs with h
  · subst h; simp
  · simp

private lemma diagLinearEquiv_one {𝕜 M ι : Type*} [Field 𝕜] [AddCommGroup M] [Module 𝕜 M]
    [Fintype ι] (b : Module.Basis ι 𝕜 M) (hd : ∀ _ : ι, (1 : 𝕜) ≠ 0) :
    diagLinearEquiv b (fun _ ↦ 1) hd = LinearEquiv.refl 𝕜 M := by
  ext v; refine b.ext_elem fun i ↦ ?_
  rw [diagLinearEquiv_repr_apply, one_mul, LinearEquiv.refl_apply]

private lemma diagLinearEquiv_mul {𝕜 M ι : Type*} [Field 𝕜] [AddCommGroup M] [Module 𝕜 M]
    [Fintype ι] (b : Module.Basis ι 𝕜 M) {d₁ d₂ : ι → 𝕜} (hd₁ : ∀ i, d₁ i ≠ 0)
    (hd₂ : ∀ i, d₂ i ≠ 0) (hd₁₂ : ∀ i, d₁ i * d₂ i ≠ 0) :
    diagLinearEquiv b (fun i ↦ d₁ i * d₂ i) hd₁₂ =
      (diagLinearEquiv b d₁ hd₁).trans (diagLinearEquiv b d₂ hd₂) := by
  ext v; refine b.ext_elem fun i ↦ ?_
  rw [LinearEquiv.trans_apply, diagLinearEquiv_repr_apply, diagLinearEquiv_repr_apply,
    diagLinearEquiv_repr_apply, mul_comm (d₁ i) (d₂ i), mul_assoc]

private lemma diagLinearEquiv_symm {𝕜 M ι : Type*} [Field 𝕜] [AddCommGroup M] [Module 𝕜 M]
    [Fintype ι] (b : Module.Basis ι 𝕜 M) {d : ι → 𝕜} (hd : ∀ i, d i ≠ 0)
    (hinv : ∀ i, (d i)⁻¹ ≠ 0) :
    (diagLinearEquiv b d hd).symm = diagLinearEquiv b (fun i ↦ (d i)⁻¹) hinv := by
  ext v; apply (diagLinearEquiv b d hd).injective; refine b.ext_elem fun i ↦ ?_
  rw [LinearEquiv.apply_symm_apply, diagLinearEquiv_repr_apply, diagLinearEquiv_repr_apply,
    ← mul_assoc, mul_inv_cancel₀ (hd i), one_mul]

/-- **Master diagonal eigenspace lemma**: if `N` acts diagonally on a finite basis `b` with scalars
`μ i` and `D` acts diagonally on `b` with scalars `f (μ i)`, then on any eigenvector `N w = α • w`,
`D w = f α • w` (requiring no distinctness of the eigenvalues `μ i`). -/
private lemma diagLinearEquiv_apply_of_eigen {𝕜 M ι τ : Type*} [Field 𝕜] [AddCommGroup M]
    [Module 𝕜 M] [Fintype ι] (b : Module.Basis ι 𝕜 M) {N : M →ₗ[𝕜] M} {μ : ι → τ} (c : τ → 𝕜)
    (hN : ∀ i, N (b i) = c (μ i) • b i) (cinj : Function.Injective c)
    {d : ι → 𝕜} (hd : ∀ i, d i ≠ 0) (f : τ → 𝕜) (hdf : ∀ i, d i = f (μ i))
    {w : M} {α : τ} (hw : N w = c α • w) :
    diagLinearEquiv b d hd w = f α • w := by
  classical
  have hNw : ∀ k, b.repr (N w) k = c (μ k) * b.repr w k := fun k ↦ by
    rw [← b.sum_repr w, map_sum]
    simp only [map_smul, hN]
    rw [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, Finset.sum_eq_single k]
    · simp [b.repr_self, mul_comm]
    · intro i _ hik; simp [b.repr_self, hik]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  refine b.ext_elem fun k ↦ ?_
  rw [diagLinearEquiv_repr_apply, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hwk : b.repr w k = 0
  · simp [hwk]
  · have hμk : c (μ k) * b.repr w k = c α * b.repr w k := by
      rw [← hNw k, hw, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [hdf k, cinj (mul_right_cancel₀ hwk hμk)]

end DiagonalActionHelper

section CartanInvolution

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- An `ℝ`-linear endomorphism `θ : V →ₗ[ℝ] V` is a **Cartan involution** of a real bilinear form
`g` if `θ ∘ₗ θ = id` and the twisted bilinear form `(x, y) ↦ g x (θ y)` (`g.compRight θ`) is
symmetric and positive definite. -/
def IsCartanInvolution (g : LinearMap.BilinForm ℝ V) (θ : V →ₗ[ℝ] V) : Prop :=
  θ ∘ₗ θ = LinearMap.id ∧ (g.compRight θ).IsSymm ∧ (g.compRight θ).toQuadraticMap.PosDef

/-- Definitional expansion of `LinearMap.BilinForm.IsCartanInvolution`. -/
theorem isCartanInvolution_def (g : LinearMap.BilinForm ℝ V) (θ : V →ₗ[ℝ] V) :
    g.IsCartanInvolution θ =
      (θ ∘ₗ θ = LinearMap.id ∧ (g.compRight θ).IsSymm ∧
        (g.compRight θ).toQuadraticMap.PosDef) := by rfl

@[simp, grind =]
theorem isCartanInvolution_iff {g : LinearMap.BilinForm ℝ V} {θ : V →ₗ[ℝ] V} :
    g.IsCartanInvolution θ ↔
      θ ∘ₗ θ = LinearMap.id ∧ (g.compRight θ).IsSymm ∧ (g.compRight θ).toQuadraticMap.PosDef :=
  Iff.rfl

/-- `LinearMap.id` is a Cartan involution of `g` iff `g` is symmetric and positive definite. -/
theorem isCartanInvolution_id_iff {g : LinearMap.BilinForm ℝ V} :
    g.IsCartanInvolution LinearMap.id ↔ g.IsSymm ∧ g.toQuadraticMap.PosDef := by
  have hcr : g.compRight LinearMap.id = g := by ext x y; rfl
  rw [isCartanInvolution_iff, LinearMap.id_comp, hcr]
  simp

/-- **Anti-isometry duality**: `(-g).IsCartanInvolution (-θ) ↔ g.IsCartanInvolution θ`. -/
theorem isCartanInvolution_neg_iff {g : LinearMap.BilinForm ℝ V} {θ : V →ₗ[ℝ] V} :
    (-g).IsCartanInvolution (-θ) ↔ g.IsCartanInvolution θ := by
  have hθ : (-θ) ∘ₗ (-θ) = θ ∘ₗ θ := by rw [LinearMap.neg_comp, LinearMap.comp_neg, neg_neg]
  have hcr : (-g).compRight (-θ) = g.compRight θ := by ext x y; simp
  rw [isCartanInvolution_iff, isCartanInvolution_iff, hθ, hcr]

namespace IsCartanInvolution

variable {g : LinearMap.BilinForm ℝ V} {θ : V →ₗ[ℝ] V}

/-- A Cartan involution squares to `LinearMap.id`. -/
theorem comp_self (hθ : g.IsCartanInvolution θ) : θ ∘ₗ θ = LinearMap.id := hθ.1

/-- Applying a Cartan involution twice returns the original vector. -/
theorem apply_apply (hθ : g.IsCartanInvolution θ) (x : V) : θ (θ x) = x :=
  LinearMap.congr_fun hθ.1 x

/-- Function-level involutivity of a Cartan involution. -/
theorem involutive (hθ : g.IsCartanInvolution θ) : Function.Involutive θ := hθ.apply_apply

/-- Symmetry of the twisted form `g.compRight θ`. -/
theorem isSymm_compRight (hθ : g.IsCartanInvolution θ) : (g.compRight θ).IsSymm := hθ.2.1

/-- Positive definiteness of the twisted form `g.compRight θ`. -/
theorem posDef_compRight (hθ : g.IsCartanInvolution θ) :
    (g.compRight θ).toQuadraticMap.PosDef := hθ.2.2

/-- Anti-isometry transport `(g, θ) ↦ (-g, -θ)`. -/
theorem neg (hθ : g.IsCartanInvolution θ) : (-g).IsCartanInvolution (-θ) :=
  isCartanInvolution_neg_iff.mpr hθ

/-- Bundled `ℝ`-linear self-equivalence of a Cartan involution. -/
def toLinearEquiv (hθ : g.IsCartanInvolution θ) : V ≃ₗ[ℝ] V :=
  LinearEquiv.ofInvolutive θ hθ.involutive

@[simp, grind =]
theorem toLinearEquiv_apply (hθ : g.IsCartanInvolution θ) (x : V) : hθ.toLinearEquiv x = θ x := by
  rfl

@[simp]
theorem toLinearEquiv_symm (hθ : g.IsCartanInvolution θ) :
    hθ.toLinearEquiv.symm = hθ.toLinearEquiv := LinearEquiv.ext fun _ ↦ rfl

end IsCartanInvolution

/-- When `g` is symmetric, any Cartan involution `θ` of `g` is `g`-self-adjoint. -/
theorem apply_left_eq_apply_right_of_isCartanInvolution {g : LinearMap.BilinForm ℝ V}
    (hg : g.IsSymm) {θ : V →ₗ[ℝ] V} (hθ : g.IsCartanInvolution θ) (x y : V) :
    g (θ x) y = g x (θ y) :=
  (hg.eq (θ x) y).trans (hθ.isSymm_compRight.eq y x)

/-- When `g` is symmetric, any Cartan involution `θ` of `g` preserves `g` (`θ ∈ O(V, g)`). -/
theorem apply_comp_apply_of_isCartanInvolution {g : LinearMap.BilinForm ℝ V} (hg : g.IsSymm)
    {θ : V →ₗ[ℝ] V} (hθ : g.IsCartanInvolution θ) (x y : V) :
    g (θ x) (θ y) = g x y := by
  rw [apply_left_eq_apply_right_of_isCartanInvolution hg hθ, hθ.apply_apply]

/-- Membership of `hθ.toLinearEquiv` in `g.isometryGroup` when `g` is symmetric. -/
theorem IsCartanInvolution.mem_isometryGroup {g : LinearMap.BilinForm ℝ V} (hg : g.IsSymm)
    {θ : V →ₗ[ℝ] V} (hθ : g.IsCartanInvolution θ) :
    hθ.toLinearEquiv ∈ g.isometryGroup :=
  mem_isometryGroup_iff.mpr (apply_comp_apply_of_isCartanInvolution hg hθ)

/-- A Cartan involution of a symmetric bilinear form `g` packaged as an element of
`g.isometryGroup`. -/
def IsCartanInvolution.toIsometryGroup {g : LinearMap.BilinForm ℝ V} (hg : g.IsSymm)
    {θ : V →ₗ[ℝ] V} (hθ : g.IsCartanInvolution θ) : g.isometryGroup :=
  ⟨hθ.toLinearEquiv, hθ.mem_isometryGroup hg⟩

/-- Any symmetric bilinear form admitting a Cartan involution is nondegenerate (in arbitrary
dimension). -/
theorem IsCartanInvolution.nondegenerate {g : LinearMap.BilinForm ℝ V} (hg : g.IsSymm)
    {θ : V →ₗ[ℝ] V} (hθ : g.IsCartanInvolution θ) : g.Nondegenerate :=
  ⟨fun x hx ↦ Classical.byContradiction fun hne ↦ (hθ.posDef_compRight x hne).ne' (hx (θ x)),
    fun y hy ↦ Classical.byContradiction fun hne ↦
      (hθ.posDef_compRight y hne).ne' ((hg.eq y (θ y)).trans (hy (θ y)))⟩

/-- The `+1`-eigenspace `ker (θ - id)` of an `ℝ`-linear endomorphism `θ : V →ₗ[ℝ] V`. -/
def posEigen (θ : V →ₗ[ℝ] V) : Submodule ℝ V := LinearMap.ker (θ - LinearMap.id)

/-- The `-1`-eigenspace `ker (θ + id)` of an `ℝ`-linear endomorphism `θ : V →ₗ[ℝ] V`. -/
def negEigen (θ : V →ₗ[ℝ] V) : Submodule ℝ V := LinearMap.ker (θ + LinearMap.id)

/-- Definitional expansion of `LinearMap.BilinForm.posEigen`. -/
theorem posEigen_def (θ : V →ₗ[ℝ] V) : posEigen θ = LinearMap.ker (θ - LinearMap.id) := by rfl

/-- Definitional expansion of `LinearMap.BilinForm.negEigen`. -/
theorem negEigen_def (θ : V →ₗ[ℝ] V) : negEigen θ = LinearMap.ker (θ + LinearMap.id) := by rfl

@[simp, grind =]
theorem mem_posEigen_iff {θ : V →ₗ[ℝ] V} {x : V} : x ∈ posEigen θ ↔ θ x = x := by
  rw [posEigen_def, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]

@[simp, grind =]
theorem mem_negEigen_iff {θ : V →ₗ[ℝ] V} {x : V} : x ∈ negEigen θ ↔ θ x = -x := by
  rw [negEigen_def, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply,
    add_eq_zero_iff_eq_neg]

@[simp]
theorem posEigen_neg (θ : V →ₗ[ℝ] V) : posEigen (-θ) = negEigen θ := by
  ext x; rw [mem_posEigen_iff, mem_negEigen_iff, LinearMap.neg_apply, neg_eq_iff_eq_neg]

@[simp]
theorem negEigen_neg (θ : V →ₗ[ℝ] V) : negEigen (-θ) = posEigen θ := by
  ext x; rw [mem_negEigen_iff, mem_posEigen_iff, LinearMap.neg_apply, neg_inj]

/-- For any `ℝ`-linear involution `θ` (`θ ∘ₗ θ = id`), `posEigen θ` and `negEigen θ` are
complementary subspaces of `V`. -/
theorem isCompl_posEigen_negEigen {θ : V →ₗ[ℝ] V} (hθ : θ ∘ₗ θ = LinearMap.id) :
    IsCompl (posEigen θ) (negEigen θ) := by
  have hinv : ∀ x, θ (θ x) = x := LinearMap.congr_fun hθ
  constructor
  · rw [Submodule.disjoint_def]
    intro x hx₁ hx₂
    rw [mem_posEigen_iff] at hx₁; rw [mem_negEigen_iff] at hx₂
    have h2 : (2 : ℝ) • x = 0 := by rw [two_smul]; nth_rw 1 [← hx₁, hx₂]; abel
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    refine Submodule.mem_sup.mpr ⟨(1 / 2 : ℝ) • (x + θ x), ?_, (1 / 2 : ℝ) • (x - θ x), ?_, ?_⟩
    · rw [mem_posEigen_iff, map_smul, map_add, hinv, add_comm]
    · rw [mem_negEigen_iff, map_smul, map_sub, hinv, ← smul_neg, neg_sub]
    · module

namespace IsCartanInvolution

variable {g : LinearMap.BilinForm ℝ V} {θ : V →ₗ[ℝ] V}

/-- Complementary eigenspace decomposition `V = posEigen θ ⊕ negEigen θ` of a Cartan involution. -/
theorem isCompl_posEigen_negEigen (hθ : g.IsCartanInvolution θ) :
    IsCompl (posEigen θ) (negEigen θ) :=
  LinearMap.BilinForm.isCompl_posEigen_negEigen hθ.comp_self

/-- `posEigen θ` and `negEigen θ` are `g`-orthogonal when `g` is symmetric. -/
theorem ortho_posEigen_negEigen (hg : g.IsSymm) (hθ : g.IsCartanInvolution θ)
    {x y : V} (hx : x ∈ posEigen θ) (hy : y ∈ negEigen θ) : g x y = 0 := by
  have hxy : g x y = -g x y := by
    calc g x y = g (θ x) y := by rw [mem_posEigen_iff.mp hx]
      _ = g x (θ y) := apply_left_eq_apply_right_of_isCartanInvolution hg hθ x y
      _ = -g x y := by rw [mem_negEigen_iff.mp hy, map_neg]
  linarith

/-- On `posEigen θ`, the restriction of `g` is positive definite. -/
theorem posDef_restrict_posEigen (hθ : g.IsCartanInvolution θ) :
    (g.restrict (posEigen θ)).toQuadraticMap.PosDef := fun x hx ↦ by
  have hx0 : (x : V) ≠ 0 := fun h ↦ hx (Subtype.ext h)
  simpa [LinearMap.BilinMap.toQuadraticMap_apply, mem_posEigen_iff.mp x.2] using
    hθ.posDef_compRight (x : V) hx0

/-- On `negEigen θ`, `-g` is positive definite (so `g` is negative definite). -/
theorem posDef_neg_restrict_negEigen (hθ : g.IsCartanInvolution θ) :
    ((-g.toQuadraticMap).restrict (negEigen θ)).PosDef := fun x hx ↦ by
  have hx0 : (x : V) ≠ 0 := fun h ↦ hx (Subtype.ext h)
  simpa [LinearMap.BilinMap.toQuadraticMap_apply, mem_negEigen_iff.mp x.2] using
    hθ.posDef_compRight (x : V) hx0

/-- Strict negativity `g x x < 0` for nonzero `x ∈ negEigen θ`. -/
theorem apply_negEigen_neg (hθ : g.IsCartanInvolution θ) {x : V} (hx : x ∈ negEigen θ)
    (hx0 : x ≠ 0) : g x x < 0 := by
  have h := hθ.posDef_neg_restrict_negEigen ⟨x, hx⟩ (fun h ↦ hx0 (congrArg Subtype.val h))
  simpa [LinearMap.BilinMap.toQuadraticMap_apply] using h

/-- **Positive inertia formula**: `finrank ℝ (posEigen θ) = sigPos g.toQuadraticMap`. -/
theorem finrank_posEigen_eq_sigPos [FiniteDimensional ℝ V] (hθ : g.IsCartanInvolution θ) :
    Module.finrank ℝ (posEigen θ) = _root_.sigPos g.toQuadraticMap :=
  (QuadraticForm.sigPos_eq_finrank_of_isCompl_of_posDef g.toQuadraticMap
    hθ.isCompl_posEigen_negEigen hθ.posDef_restrict_posEigen fun y hy ↦ by
      by_cases hy0 : y = 0; · simp [hy0]
      exact (hθ.apply_negEigen_neg hy hy0).le).symm

/-- **Negative inertia formula**: `finrank ℝ (negEigen θ) = sigNeg g.toQuadraticMap`. -/
theorem finrank_negEigen_eq_sigNeg [FiniteDimensional ℝ V] (hθ : g.IsCartanInvolution θ) :
    Module.finrank ℝ (negEigen θ) = _root_.sigNeg g.toQuadraticMap :=
  (QuadraticForm.sigNeg_eq_finrank_of_isCompl_of_negDef g.toQuadraticMap
    hθ.isCompl_posEigen_negEigen.symm hθ.posDef_neg_restrict_negEigen fun x hx ↦
      hθ.posDef_restrict_posEigen.nonneg ⟨x, hx⟩).symm

end IsCartanInvolution

/-- **Existence of Cartan involutions**: every symmetric nondegenerate bilinear form `g` on a
finite-dimensional real vector space `V` admits a linear Cartan involution `θ : V →ₗ[ℝ] V`. -/
theorem exists_isCartanInvolution [FiniteDimensional ℝ V] {g : LinearMap.BilinForm ℝ V}
    (hg : g.IsSymm) (hnd : g.Nondegenerate) : ∃ θ : V →ₗ[ℝ] V, g.IsCartanInvolution θ := by
  classical
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  obtain ⟨b, hb⟩ := exists_orthogonal_basis (isSymm_iff.mp hg)
  have hne : ∀ i, g (b i) (b i) ≠ 0 := fun i h0 ↦ b.ne_zero i <| hnd.1 (b i) fun v ↦ by
    rw [← b.sum_repr v, map_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; rw [h0, mul_zero]
    · rw [iIsOrtho_def.mp hb i j hij, mul_zero]
  let sgn : Fin (Module.finrank ℝ V) → ℝ := fun i ↦ if 0 < g (b i) (b i) then 1 else -1
  have hsgn_sq : ∀ i, sgn i * sgn i = 1 := fun i ↦ by
    dsimp only [sgn]; split_ifs <;> norm_num
  have hsgn_pos : ∀ i, 0 < sgn i * g (b i) (b i) := fun i ↦ by
    dsimp only [sgn]
    split_ifs with hp
    · linarith
    · have hlt : g (b i) (b i) < 0 := lt_of_le_of_ne (not_lt.mp hp) (hne i)
      linarith
  let θ : V →ₗ[ℝ] V := (diagLinearEquiv b sgn fun i ↦ by
    dsimp only [sgn]; split_ifs <;> norm_num).toLinearMap
  have hθb : ∀ i, θ (b i) = sgn i • b i := fun i ↦ diagLinearEquiv_apply_basis b sgn _ i
  refine ⟨θ, ?_, ?_, ?_⟩
  · refine b.ext fun i ↦ ?_
    rw [LinearMap.comp_apply, hθb, map_smul, hθb, smul_smul, hsgn_sq, one_smul, LinearMap.id_apply]
  · refine ⟨fun x y ↦ ?_⟩
    conv_lhs => rw [← b.sum_repr x, ← b.sum_repr y]
    conv_rhs => rw [← b.sum_repr y, ← b.sum_repr x]
    simp only [compRight_apply, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
      smul_eq_mul, hθb]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij; ring
    · rw [iIsOrtho_def.mp hb i j hij, iIsOrtho_def.mp hb j i (Ne.symm hij)]; ring
  · intro x hx0
    have hex : ∃ i, b.repr x i ≠ 0 := by
      by_contra! h; exact hx0 (b.ext_elem fun i ↦ by simp [h i])
    obtain ⟨i₀, hi₀⟩ := hex
    have hsum : g.compRight θ x x =
        ∑ i, (b.repr x i) ^ 2 * (sgn i * g (b i) (b i)) := by
      conv_lhs => rw [compRight_apply, ← b.sum_repr x]
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hθb]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_eq_single i]
      · ring
      · intro j _ hji; rw [iIsOrtho_def.mp hb j i hji]; ring
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [LinearMap.BilinMap.toQuadraticMap_apply, hsum]
    exact Finset.sum_pos'
      (fun i _ ↦ mul_nonneg (sq_nonneg _) (hsgn_pos i).le)
      ⟨i₀, Finset.mem_univ i₀, mul_pos (sq_pos_of_ne_zero hi₀) (hsgn_pos i₀)⟩

variable (V) in
/-- The canonical real subspace `1 ⊗ V ⊆ ℂ ⊗[ℝ] V`. -/
noncomputable def realEmbeddedSlice : Submodule ℝ (ℂ ⊗[ℝ] V) :=
  LinearMap.range (TensorProduct.mk ℝ ℂ V 1)

/-- The **Weyl unitary real slice** `(1 ⊗ posEigen θ) ⊕ (i ⊗ negEigen θ) ⊆ ℂ ⊗[ℝ] V` associated to
an `ℝ`-linear endomorphism `θ : V →ₗ[ℝ] V`. -/
noncomputable def weylUnitarySlice (θ : V →ₗ[ℝ] V) : Submodule ℝ (ℂ ⊗[ℝ] V) :=
  (posEigen θ).map (TensorProduct.mk ℝ ℂ V 1) ⊔
    (negEigen θ).map (TensorProduct.mk ℝ ℂ V Complex.I)

/-- `realEmbeddedSlice V` (`1 ⊗ V`) is a real slice of `g.baseChange ℂ` with intrinsic conjugation
`TauCeti.tmulConj V`. -/
theorem isRealSlice_realEmbeddedSlice (g : LinearMap.BilinForm ℝ V) :
    (g.baseChange ℂ).IsRealSlice (realEmbeddedSlice V) ∧
      (PaperLib.IsMaximalTotallyReal.conjugation
        (isRealSlice_fixedSubmodule (gℂ := g.baseChange ℂ) (TauCeti.tmulConj_involutive V)
          (baseChange_tmulConj_tmulConj g)).isMaximalTotallyReal =
          TauCeti.tmulConj V) ∧
      realEmbeddedSlice V =
        (PaperLib.LinearMap.toRealLinearMap (TauCeti.tmulConj V)).fixedSubmodule := by
  have hfix : realEmbeddedSlice V =
      (PaperLib.LinearMap.toRealLinearMap (TauCeti.tmulConj V)).fixedSubmodule := by
    ext u
    rw [realEmbeddedSlice, LinearMap.mem_range, LinearMap.mem_fixedSubmodule_iff,
      PaperLib.LinearMap.toRealLinearMap_apply, TauCeti.tmulConj_eq_self_iff]
    exact ⟨fun ⟨v, hv⟩ ↦ ⟨v, hv.symm⟩, fun ⟨v, hv⟩ ↦ ⟨v, hv.symm⟩⟩
  have hrs := isRealSlice_fixedSubmodule (gℂ := g.baseChange ℂ) (TauCeti.tmulConj_involutive V)
    (baseChange_tmulConj_tmulConj g)
  refine ⟨hfix ▸ hrs, (PaperLib.IsMaximalTotallyReal.conjugation_unique hrs.isMaximalTotallyReal
    (TauCeti.tmulConj V) fun u hu ↦ by
      simpa [PaperLib.LinearMap.toRealLinearMap_apply] using
        LinearMap.mem_fixedSubmodule_iff.mp hu).symm, hfix⟩

/-- **Weyl unitary trick**: for any Cartan involution `θ` of a symmetric real bilinear form `g`,
`weylUnitarySlice θ = posEigen θ ⊕ i • negEigen θ` is a compact real slice of
`(ℂ ⊗[ℝ] V, g.baseChange ℂ)` compatible with `1 ⊗ V` (in arbitrary dimension). -/
theorem IsCartanInvolution.isCompactRealSlice_weylUnitarySlice {g : LinearMap.BilinForm ℝ V}
    (hg : g.IsSymm) {θ : V →ₗ[ℝ] V} (hθ : g.IsCartanInvolution θ) :
    (g.baseChange ℂ).IsCompactRealSlice (weylUnitarySlice θ) ∧
      Submodule.AreCompatibleRealForms (realEmbeddedSlice V) (weylUnitarySlice θ) := by
  let τ : (ℂ ⊗[ℝ] V) →ₛₗ[starRingEnd ℂ] (ℂ ⊗[ℝ] V) :=
    (θ.baseChange ℂ).comp (TauCeti.tmulConj V)
  have hτ_tmul : ∀ (c : ℂ) (v : V), τ (c ⊗ₜ[ℝ] v) = conj c ⊗ₜ[ℝ] θ v := fun c v ↦ by
    simp [τ]
  have hτ_inv : Function.Involutive τ := fun u ↦ by
    obtain ⟨a, b, rfl⟩ := TauCeti.exists_one_tmul_add_I_tmul u
    simp [map_add, hτ_tmul, hθ.apply_apply]
  have hgτ : ∀ z w, g.baseChange ℂ (τ z) (τ w) = star (g.baseChange ℂ z w) := fun z w ↦ by
    simp only [τ, LinearMap.comp_apply]
    rw [baseChange_baseChange_baseChange (apply_comp_apply_of_isCartanInvolution hg hθ),
      baseChange_tmulConj_tmulConj, Complex.star_def]
  have hfix : weylUnitarySlice θ = (PaperLib.LinearMap.toRealLinearMap τ).fixedSubmodule := by
    ext u
    rw [LinearMap.mem_fixedSubmodule_iff, PaperLib.LinearMap.toRealLinearMap_apply]
    constructor
    · intro hu
      obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hu
      change τ (1 ⊗ₜ[ℝ] a + Complex.I ⊗ₜ[ℝ] b) = 1 ⊗ₜ[ℝ] a + Complex.I ⊗ₜ[ℝ] b
      rw [map_add, hτ_tmul, hτ_tmul, map_one, Complex.conj_I, mem_posEigen_iff.mp ha,
        mem_negEigen_iff.mp hb, TensorProduct.tmul_neg, TensorProduct.neg_tmul, neg_neg]
    · intro hu
      obtain ⟨a, b, rfl⟩ := TauCeti.exists_one_tmul_add_I_tmul u
      rw [map_add, hτ_tmul, hτ_tmul, map_one, Complex.conj_I, TensorProduct.neg_tmul,
        ← TensorProduct.tmul_neg] at hu
      have hre := congrArg (TauCeti.realPart V) hu
      have him := congrArg (TauCeti.imaginaryPart V) hu
      simp only [map_add, TauCeti.realPart_tmul, TauCeti.imaginaryPart_tmul,
        Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, one_smul, zero_smul,
        add_zero, zero_add] at hre him
      have him' : θ b = -b := by simpa [neg_eq_iff_eq_neg] using him
      exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨a, mem_posEigen_iff.mpr hre, rfl⟩)
        (Submodule.mem_sup_right ⟨b, mem_negEigen_iff.mpr him', rfl⟩)
  have hrs : (g.baseChange ℂ).IsRealSlice (weylUnitarySlice θ) :=
    hfix ▸ isRealSlice_fixedSubmodule hτ_inv hgτ
  have hconjW : PaperLib.IsMaximalTotallyReal.conjugation hrs.isMaximalTotallyReal = τ :=
    (PaperLib.IsMaximalTotallyReal.conjugation_unique hrs.isMaximalTotallyReal τ fun u hu ↦ by
      rw [hfix] at hu
      simpa [PaperLib.LinearMap.toRealLinearMap_apply] using
        LinearMap.mem_fixedSubmodule_iff.mp hu).symm
  obtain ⟨hrsR, _, hfixR⟩ := isRealSlice_realEmbeddedSlice g
  have hconjR : PaperLib.IsMaximalTotallyReal.conjugation hrsR.isMaximalTotallyReal =
      TauCeti.tmulConj V :=
    (PaperLib.IsMaximalTotallyReal.conjugation_unique hrsR.isMaximalTotallyReal
      (TauCeti.tmulConj V) fun u hu ↦ by
        rw [hfixR] at hu
        simpa [PaperLib.LinearMap.toRealLinearMap_apply] using
          LinearMap.mem_fixedSubmodule_iff.mp hu).symm
  refine ⟨isCompactRealSlice_iff.mpr ⟨hrs, ?_⟩, ?_⟩
  · intro x hx0
    obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hxval⟩ := Submodule.mem_sup.mp x.2
    have hval : (x : ℂ ⊗[ℝ] V) = 1 ⊗ₜ[ℝ] a + Complex.I ⊗ₜ[ℝ] b := hxval.symm
    have hab : a ≠ 0 ∨ b ≠ 0 := by
      by_contra! h; apply hx0; apply Subtype.ext; simp [hval, h.1, h.2]
    have horth₁ : g a b = 0 := hθ.ortho_posEigen_negEigen hg ha hb
    have horth₂ : g b a = 0 := (hg.eq b a).trans horth₁
    have haθ : g a (θ a) = g a a := by rw [mem_posEigen_iff.mp ha]
    have hbθ : g b (θ b) = -g b b := by rw [mem_negEigen_iff.mp hb, map_neg]
    have hpair : g.baseChange ℂ (1 ⊗ₜ[ℝ] a + Complex.I ⊗ₜ[ℝ] b)
        (1 ⊗ₜ[ℝ] a + Complex.I ⊗ₜ[ℝ] b) = ((g a (θ a) + g b (θ b) : ℝ) : ℂ) := by
      simp only [map_add, LinearMap.add_apply, baseChange_tmul, Complex.real_smul, horth₁, horth₂,
        haθ, hbθ, Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_zero]
      rw [one_mul, zero_mul, zero_mul, add_zero, zero_add, Complex.I_mul_I, mul_neg_one, mul_one]
    rw [LinearMap.BilinMap.toQuadraticMap_apply, realSliceForm_apply, hval, hpair,
      Complex.ofReal_re]
    rcases hab with h | h
    · exact add_pos_of_pos_of_nonneg (hθ.posDef_compRight a h) (hθ.posDef_compRight.nonneg b)
    · exact add_pos_of_nonneg_of_pos (hθ.posDef_compRight.nonneg a) (hθ.posDef_compRight b h)
  · rw [hrsR.isMaximalTotallyReal.areCompatibleRealForms_iff hrs.isMaximalTotallyReal,
      hconjR, hconjW]
    refine LinearMap.ext fun u ↦ ?_
    change TauCeti.tmulConj V (τ u) = τ (TauCeti.tmulConj V u)
    obtain ⟨a, b, rfl⟩ := TauCeti.exists_one_tmul_add_I_tmul u
    simp [map_add, hτ_tmul]

end CartanInvolution

section RealPolarConjugacy

/-- Type synonym of `V` equipped with the Euclidean `InnerProductSpace ℝ` structure
`⟪x, y⟫_θ = g x.val (θ y.val)` of a Cartan involution `θ`. -/
@[ext]
private structure CartanInnerSpace {V : Type*} [AddCommGroup V] [Module ℝ V]
    {g : LinearMap.BilinForm ℝ V} {θ : V →ₗ[ℝ] V} (hθ : g.IsCartanInvolution θ) where
  val : V

namespace CartanInnerSpace

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {g : LinearMap.BilinForm ℝ V}
  {θ : V →ₗ[ℝ] V} {hθ : g.IsCartanInvolution θ}

private instance : AddCommGroup (CartanInnerSpace hθ) where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc _ _ _ := by ext; exact add_assoc _ _ _
  zero_add _ := by ext; exact zero_add _
  add_zero _ := by ext; exact add_zero _
  neg_add_cancel _ := by ext; exact neg_add_cancel _
  add_comm _ _ := by ext; exact add_comm _ _
  sub_eq_add_neg _ _ := by ext; exact sub_eq_add_neg _ _
  nsmul_zero _ := by ext; exact zero_smul ℕ _
  nsmul_succ _ _ := by ext; exact succ_nsmul _ _
  zsmul_zero' _ := by ext; exact zero_zsmul _
  zsmul_succ' _ _ := by ext; exact SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := by ext; exact SubNegMonoid.zsmul_neg' _ _

private instance : Module ℝ (CartanInnerSpace hθ) where
  smul r x := ⟨r • x.val⟩
  one_smul _ := by ext; exact one_smul ℝ _
  mul_smul _ _ _ := by ext; exact mul_smul _ _ _
  smul_zero _ := by ext; exact smul_zero _
  smul_add _ _ _ := by ext; exact smul_add _ _ _
  add_smul _ _ _ := by ext; exact add_smul _ _ _
  zero_smul _ := by ext; exact zero_smul ℝ _

private def equiv (hθ : g.IsCartanInvolution θ) : V ≃ₗ[ℝ] CartanInnerSpace hθ where
  toFun v := ⟨v⟩
  invFun x := x.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

private instance [FiniteDimensional ℝ V] : FiniteDimensional ℝ (CartanInnerSpace hθ) :=
  Module.Finite.equiv (equiv hθ)

@[instance_reducible]
private noncomputable def innerCore (hθ : g.IsCartanInvolution θ) :
    InnerProductSpace.Core ℝ (CartanInnerSpace hθ) where
  inner x y := g x.val (θ y.val)
  conj_inner_symm x y := by simpa using hθ.isSymm_compRight.eq y.val x.val
  re_inner_nonneg x := hθ.posDef_compRight.nonneg x.val
  definite x hx := by
    ext; by_contra hne
    exact (hθ.posDef_compRight x.val hne).ne' hx
  add_left x y z := by
    change g (x.val + y.val) (θ z.val) = g x.val (θ z.val) + g y.val (θ z.val)
    simp
  smul_left x y r := by
    change g (r • x.val) (θ y.val) = r * g x.val (θ y.val)
    simp

private noncomputable instance : NormedAddCommGroup (CartanInnerSpace hθ) :=
  InnerProductSpace.Core.toNormedAddCommGroup (cd := innerCore hθ)

private noncomputable instance : InnerProductSpace ℝ (CartanInnerSpace hθ) :=
  InnerProductSpace.ofCore (innerCore hθ).toCore

private theorem inner_apply (x y : CartanInnerSpace hθ) :
    @inner ℝ (CartanInnerSpace hθ) _ x y = g x.val (θ y.val) := rfl

end CartanInnerSpace

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  {g : LinearMap.BilinForm ℝ V}

private noncomputable def polarSymmOp {θ₁ : V →ₗ[ℝ] V} (hθ₁ : g.IsCartanInvolution θ₁)
    (θ₂ : V →ₗ[ℝ] V) : CartanInnerSpace hθ₁ →ₗ[ℝ] CartanInnerSpace hθ₁ :=
  (CartanInnerSpace.equiv hθ₁).conj (θ₁ ∘ₗ θ₂)

omit [FiniteDimensional ℝ V] in
private lemma isSymmetric_polarSymmOp (hg : g.IsSymm) {θ₁ θ₂ : V →ₗ[ℝ] V}
    (hθ₁ : g.IsCartanInvolution θ₁) (hθ₂ : g.IsCartanInvolution θ₂) :
    (polarSymmOp hθ₁ θ₂).IsSymmetric := fun x y ↦ by
  rw [CartanInnerSpace.inner_apply, CartanInnerSpace.inner_apply]
  change g (θ₁ (θ₂ x.val)) (θ₁ y.val) = g x.val (θ₁ (θ₁ (θ₂ y.val)))
  rw [apply_comp_apply_of_isCartanInvolution hg hθ₁, hθ₁.apply_apply,
    apply_left_eq_apply_right_of_isCartanInvolution hg hθ₂]

private noncomputable def polarBasis (hg : g.IsSymm) {θ₁ θ₂ : V →ₗ[ℝ] V}
    (hθ₁ : g.IsCartanInvolution θ₁) (hθ₂ : g.IsCartanInvolution θ₂) :
    Module.Basis (Fin (Module.finrank ℝ (CartanInnerSpace hθ₁))) ℝ V :=
  ((isSymmetric_polarSymmOp hg hθ₁ hθ₂).eigenvectorBasis rfl).toBasis.map
    (CartanInnerSpace.equiv hθ₁).symm

private noncomputable def polarEigenval (hg : g.IsSymm) {θ₁ θ₂ : V →ₗ[ℝ] V}
    (hθ₁ : g.IsCartanInvolution θ₁) (hθ₂ : g.IsCartanInvolution θ₂) :
    Fin (Module.finrank ℝ (CartanInnerSpace hθ₁)) → ℝ :=
  (isSymmetric_polarSymmOp hg hθ₁ hθ₂).eigenvalues rfl

private lemma apply_polarBasis (hg : g.IsSymm) {θ₁ θ₂ : V →ₗ[ℝ] V}
    (hθ₁ : g.IsCartanInvolution θ₁) (hθ₂ : g.IsCartanInvolution θ₂)
    (i : Fin (Module.finrank ℝ (CartanInnerSpace hθ₁))) :
    (θ₁ ∘ₗ θ₂) (polarBasis hg hθ₁ hθ₂ i) =
      polarEigenval hg hθ₁ hθ₂ i • polarBasis hg hθ₁ hθ₂ i := by
  have hi := (isSymmetric_polarSymmOp hg hθ₁ hθ₂).apply_eigenvectorBasis rfl i
  exact congrArg (CartanInnerSpace.equiv hθ₁).symm hi

private lemma polarEigenval_pos (hg : g.IsSymm) {θ₁ θ₂ : V →ₗ[ℝ] V}
    (hθ₁ : g.IsCartanInvolution θ₁) (hθ₂ : g.IsCartanInvolution θ₂)
    (i : Fin (Module.finrank ℝ (CartanInnerSpace hθ₁))) :
    0 < polarEigenval hg hθ₁ hθ₂ i := by
  let hsym := isSymmetric_polarSymmOp hg hθ₁ hθ₂
  let b₀ := hsym.eigenvectorBasis rfl
  have hnorm : @inner ℝ (CartanInnerSpace hθ₁) _ (b₀ i) (b₀ i) = 1 := by
    rw [real_inner_self_eq_norm_sq, b₀.orthonormal.1 i, one_pow]
  have heig : polarSymmOp hθ₁ θ₂ (b₀ i) = polarEigenval hg hθ₁ hθ₂ i • b₀ i :=
    hsym.apply_eigenvectorBasis rfl i
  have hpos : 0 < @inner ℝ (CartanInnerSpace hθ₁) _ (polarSymmOp hθ₁ θ₂ (b₀ i)) (b₀ i) := by
    rw [CartanInnerSpace.inner_apply]
    change 0 < g (θ₁ (θ₂ (b₀ i).val)) (θ₁ (b₀ i).val)
    rw [apply_comp_apply_of_isCartanInvolution hg hθ₁,
      apply_left_eq_apply_right_of_isCartanInvolution hg hθ₂]
    have hne : (b₀ i).val ≠ 0 := fun h ↦ b₀.toBasis.ne_zero i (CartanInnerSpace.ext h)
    exact hθ₂.posDef_compRight (b₀ i).val hne
  rw [heig, real_inner_smul_left, hnorm, mul_one] at hpos
  exact hpos

/-- **Real spectral polar path** `t ↦ (θ₁ ∘ θ₂)^t : V ≃ₗ[ℝ] V` joining `id` to `θ₁ ∘ θ₂` inside
`g.isometryGroup` and conjugating `θ₁` to `θ₂` at `t = 1 / 2`. -/
noncomputable def polarPath (hg : g.IsSymm) {θ₁ θ₂ : V →ₗ[ℝ] V}
    (hθ₁ : g.IsCartanInvolution θ₁) (hθ₂ : g.IsCartanInvolution θ₂) (t : ℝ) : V ≃ₗ[ℝ] V :=
  diagLinearEquiv (polarBasis hg hθ₁ hθ₂) (fun i ↦ (polarEigenval hg hθ₁ hθ₂ i) ^ t)
    fun i ↦ (Real.rpow_pos_of_pos (polarEigenval_pos hg hθ₁ hθ₂ i) t).ne'

@[simp]
theorem polarPath_zero (hg : g.IsSymm) {θ₁ θ₂ : V →ₗ[ℝ] V}
    (hθ₁ : g.IsCartanInvolution θ₁) (hθ₂ : g.IsCartanInvolution θ₂) :
    polarPath hg hθ₁ hθ₂ 0 = LinearEquiv.refl ℝ V := by
  simp only [polarPath, Real.rpow_zero]
  exact diagLinearEquiv_one _ _

/-- One-parameter group law `polarPath (s + t) = polarPath s ≪≫ₗ polarPath t`. -/
theorem polarPath_add (hg : g.IsSymm) {θ₁ θ₂ : V →ₗ[ℝ] V}
    (hθ₁ : g.IsCartanInvolution θ₁) (hθ₂ : g.IsCartanInvolution θ₂) (s t : ℝ) :
    polarPath hg hθ₁ hθ₂ (s + t) =
      (polarPath hg hθ₁ hθ₂ s).trans (polarPath hg hθ₁ hθ₂ t) := by
  have hpow : (fun i ↦ (polarEigenval hg hθ₁ hθ₂ i) ^ (s + t)) =
      fun i ↦ (polarEigenval hg hθ₁ hθ₂ i) ^ s * (polarEigenval hg hθ₁ hθ₂ i) ^ t :=
    funext fun i ↦ Real.rpow_add (polarEigenval_pos hg hθ₁ hθ₂ i) s t
  simp only [polarPath, hpow]
  exact diagLinearEquiv_mul _ _ _ _

@[simp]
theorem polarPath_symm (hg : g.IsSymm) {θ₁ θ₂ : V →ₗ[ℝ] V}
    (hθ₁ : g.IsCartanInvolution θ₁) (hθ₂ : g.IsCartanInvolution θ₂) (t : ℝ) :
    (polarPath hg hθ₁ hθ₂ t).symm = polarPath hg hθ₁ hθ₂ (-t) := by
  have hinv : (fun i ↦ ((polarEigenval hg hθ₁ hθ₂ i) ^ t)⁻¹) =
      fun i ↦ (polarEigenval hg hθ₁ hθ₂ i) ^ (-t) :=
    funext fun i ↦ (Real.rpow_neg (polarEigenval_pos hg hθ₁ hθ₂ i).le t).symm
  exact (diagLinearEquiv_symm (polarBasis hg hθ₁ hθ₂) _
    fun i ↦ inv_ne_zero (Real.rpow_pos_of_pos (polarEigenval_pos hg hθ₁ hθ₂ i) t).ne').trans
    (by simp only [polarPath, hinv])

/-- At `t = 1`, `(polarPath 1).toLinearMap = θ₁ ∘ₗ θ₂`. -/
theorem toLinearMap_polarPath_one (hg : g.IsSymm) {θ₁ θ₂ : V →ₗ[ℝ] V}
    (hθ₁ : g.IsCartanInvolution θ₁) (hθ₂ : g.IsCartanInvolution θ₂) :
    (polarPath hg hθ₁ hθ₂ 1).toLinearMap = θ₁ ∘ₗ θ₂ := by
  refine (polarBasis hg hθ₁ hθ₂).ext fun i ↦ ?_
  change polarPath hg hθ₁ hθ₂ 1 (polarBasis hg hθ₁ hθ₂ i) = _
  rw [polarPath, diagLinearEquiv_apply_basis, Real.rpow_one, apply_polarBasis]

/-- Continuity of `t ↦ (polarPath t : V →ₗ[ℝ] V)` in the canonical module topology. -/
theorem continuous_polarPath_toLinearMap (hg : g.IsSymm) {θ₁ θ₂ : V →ₗ[ℝ] V}
    (hθ₁ : g.IsCartanInvolution θ₁) (hθ₂ : g.IsCartanInvolution θ₂) :
    Continuous (fun t : ℝ ↦ (polarPath hg hθ₁ hθ₂ t : V →ₗ[ℝ] V)) := by
  have : ContinuousAdd (Module.End ℝ V) := IsModuleTopology.toContinuousAdd ℝ (Module.End ℝ V)
  let b := polarBasis hg hθ₁ hθ₂
  let proj : Fin (Module.finrank ℝ (CartanInnerSpace hθ₁)) → Module.End ℝ V :=
    fun i ↦ (b.coord i).smulRight (b i)
  have heq : (fun t : ℝ ↦ (polarPath hg hθ₁ hθ₂ t : Module.End ℝ V)) =
      fun t ↦ ∑ i, ((polarEigenval hg hθ₁ hθ₂ i) ^ t) • proj i := by
    funext t; apply b.ext; intro j
    classical
    change polarPath hg hθ₁ hθ₂ t (b j) =
      (∑ i, ((polarEigenval hg hθ₁ hθ₂ i) ^ t) • proj i) (b j)
    rw [polarPath, diagLinearEquiv_apply_basis, LinearMap.sum_apply, Finset.sum_eq_single j]
    · simp [proj, b]
    · intro i _ hij; simp [proj, hij.symm]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  rw [heq]
  exact continuous_finsetSum _ fun i _ ↦
    (Real.continuous_const_rpow (polarEigenval_pos hg hθ₁ hθ₂ i).ne').smul continuous_const

/-- Continuity of `t ↦ polarPath t : ℝ → (V ≃ₗ[ℝ] V)`. -/
theorem continuous_polarPath (hg : g.IsSymm) {θ₁ θ₂ : V →ₗ[ℝ] V}
    (hθ₁ : g.IsCartanInvolution θ₁) (hθ₂ : g.IsCartanInvolution θ₂) :
    Continuous (polarPath hg hθ₁ hθ₂) := by
  rw [TauCeti.continuous_linearEquiv_iff]
  refine ⟨continuous_polarPath_toLinearMap hg hθ₁ hθ₂, ?_⟩
  have hneg : (fun t : ℝ ↦ (((polarPath hg hθ₁ hθ₂ t)⁻¹ : V ≃ₗ[ℝ] V) : Module.End ℝ V)) =
      fun t : ℝ ↦ (polarPath hg hθ₁ hθ₂ (-t) : Module.End ℝ V) := by
    funext t; change ((polarPath hg hθ₁ hθ₂ t).symm : Module.End ℝ V) = _
    rw [polarPath_symm]
  rw [hneg]
  exact (continuous_polarPath_toLinearMap hg hθ₁ hθ₂).comp continuous_neg

/-- Every point on `polarPath` is an isometry of `g`. -/
theorem apply_polarPath_apply (hg : g.IsSymm) {θ₁ θ₂ : V →ₗ[ℝ] V}
    (hθ₁ : g.IsCartanInvolution θ₁) (hθ₂ : g.IsCartanInvolution θ₂) (t : ℝ) (x y : V) :
    g (polarPath hg hθ₁ hθ₂ t x) (polarPath hg hθ₁ hθ₂ t y) = g x y := by
  let b := polarBasis hg hθ₁ hθ₂
  let lam := polarEigenval hg hθ₁ hθ₂
  have hbasis : ∀ i j, g (polarPath hg hθ₁ hθ₂ t (b i)) (polarPath hg hθ₁ hθ₂ t (b j)) =
      g (b i) (b j) := fun i j ↦ by
    have hN : g ((θ₁ ∘ₗ θ₂) (b i)) ((θ₁ ∘ₗ θ₂) (b j)) = g (b i) (b j) := by
      simp only [LinearMap.comp_apply, apply_comp_apply_of_isCartanInvolution hg hθ₁,
        apply_comp_apply_of_isCartanInvolution hg hθ₂]
    rw [apply_polarBasis, apply_polarBasis, smul_left, smul_right] at hN
    rw [polarPath, diagLinearEquiv_apply_basis, diagLinearEquiv_apply_basis, smul_left, smul_right]
    by_cases hgij : g (b i) (b j) = 0
    · rw [hgij, mul_zero, mul_zero]
    · have hprod : lam i * lam j = 1 :=
        mul_right_cancel₀ hgij (by simpa [lam, b, mul_assoc] using hN)
      rw [← mul_assoc, ← Real.mul_rpow (polarEigenval_pos hg hθ₁ hθ₂ i).le
        (polarEigenval_pos hg hθ₁ hθ₂ j).le, hprod, Real.one_rpow, one_mul]
  conv_lhs => rw [← b.sum_repr x, ← b.sum_repr y]
  conv_rhs => rw [← b.sum_repr x, ← b.sum_repr y]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hbasis]

/-- Membership of `polarPath t` in `g.isometryGroup`. -/
theorem polarPath_mem_isometryGroup (hg : g.IsSymm) {θ₁ θ₂ : V →ₗ[ℝ] V}
    (hθ₁ : g.IsCartanInvolution θ₁) (hθ₂ : g.IsCartanInvolution θ₂) (t : ℝ) :
    polarPath hg hθ₁ hθ₂ t ∈ g.isometryGroup :=
  mem_isometryGroup_iff.mpr (apply_polarPath_apply hg hθ₁ hθ₂ t)

/-- `polarPath t` lies in the path component of `1` inside `g.isometryGroup`. -/
theorem joined_one_polarPath (hg : g.IsSymm) {θ₁ θ₂ : V →ₗ[ℝ] V}
    (hθ₁ : g.IsCartanInvolution θ₁) (hθ₂ : g.IsCartanInvolution θ₂) (t : ℝ) :
    Joined (1 : g.isometryGroup)
      ⟨polarPath hg hθ₁ hθ₂ t, polarPath_mem_isometryGroup hg hθ₁ hθ₂ t⟩ :=
  ⟨{ toFun := fun s : unitInterval ↦
       ⟨polarPath hg hθ₁ hθ₂ ((s : ℝ) * t), polarPath_mem_isometryGroup hg hθ₁ hθ₂ _⟩
     continuous_toFun := ((continuous_polarPath hg hθ₁ hθ₂).comp
       (continuous_subtype_val.mul continuous_const)).subtype_mk _
     source' := Subtype.ext (by ext x; simp)
     target' := Subtype.ext (by ext x; simp) }⟩

/-- Dihedral inversion law `θ₁ ∘ polarPath t = polarPath (-t) ∘ θ₁`. -/
theorem comp_polarPath_eq_polarPath_neg_comp (hg : g.IsSymm) {θ₁ θ₂ : V →ₗ[ℝ] V}
    (hθ₁ : g.IsCartanInvolution θ₁) (hθ₂ : g.IsCartanInvolution θ₂) (t : ℝ) :
    θ₁ ∘ₗ (polarPath hg hθ₁ hθ₂ t).toLinearMap =
      (polarPath hg hθ₁ hθ₂ (-t)).toLinearMap ∘ₗ θ₁ := by
  let b := polarBasis hg hθ₁ hθ₂
  let lam := polarEigenval hg hθ₁ hθ₂
  refine b.ext fun i ↦ ?_
  have hlam0 : lam i ≠ 0 := (polarEigenval_pos hg hθ₁ hθ₂ i).ne'
  have heig : (θ₁ ∘ₗ θ₂) (θ₁ (b i)) = (lam i)⁻¹ • θ₁ (b i) := by
    have h1 : (θ₁ ∘ₗ θ₂) (θ₁ ((θ₁ ∘ₗ θ₂) (b i))) = θ₁ (b i) := by
      simp [LinearMap.comp_apply, hθ₁.apply_apply, hθ₂.apply_apply]
    rw [apply_polarBasis, map_smul, map_smul] at h1
    exact ((inv_smul_eq_iff₀ hlam0).mpr h1.symm).symm
  have hdiag := diagLinearEquiv_apply_of_eigen (𝕜 := ℝ) (M := V)
    (ι := Fin (Module.finrank ℝ (CartanInnerSpace hθ₁))) (τ := ℝ) (N := θ₁ ∘ₗ θ₂) b
    (μ := lam) (_root_.id : ℝ → ℝ) (fun j ↦ apply_polarBasis hg hθ₁ hθ₂ j)
    _root_.Function.injective_id
    (d := fun j ↦ (lam j) ^ (-t))
    (fun j ↦ (Real.rpow_pos_of_pos (polarEigenval_pos hg hθ₁ hθ₂ j) (-t)).ne')
    (fun r ↦ |r| ^ (-t))
    (fun j ↦ by rw [abs_of_pos (polarEigenval_pos hg hθ₁ hθ₂ j)]) heig
  have hrpow : |(lam i)⁻¹| ^ (-t) = (lam i) ^ t := by
    rw [abs_inv, abs_of_pos (polarEigenval_pos hg hθ₁ hθ₂ i),
      Real.inv_rpow (polarEigenval_pos hg hθ₁ hθ₂ i).le,
      Real.rpow_neg (polarEigenval_pos hg hθ₁ hθ₂ i).le, inv_inv]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [polarPath, diagLinearEquiv_apply_basis, map_smul, ← hrpow, ← hdiag, polarPath]

/-- **Polar path-conjugacy of Cartan involutions**:
`polarPath (-1 / 2) ∘ θ₁ ∘ polarPath (1 / 2) = θ₂`. -/
theorem polarPath_neg_half_comp_comp_polarPath_half (hg : g.IsSymm) {θ₁ θ₂ : V →ₗ[ℝ] V}
    (hθ₁ : g.IsCartanInvolution θ₁) (hθ₂ : g.IsCartanInvolution θ₂) :
    (polarPath hg hθ₁ hθ₂ (-1 / 2 : ℝ)).toLinearMap ∘ₗ θ₁ ∘ₗ
      (polarPath hg hθ₁ hθ₂ (1 / 2 : ℝ)).toLinearMap = θ₂ := by
  have hcomm := comp_polarPath_eq_polarPath_neg_comp hg hθ₁ hθ₂ (1 / 2 : ℝ)
  have hneg : (-(1 / 2 : ℝ)) = (-1 / 2 : ℝ) := by ring
  rw [hneg] at hcomm
  rw [hcomm, ← LinearMap.comp_assoc]
  have hmul : (polarPath hg hθ₁ hθ₂ (-1 / 2 : ℝ)).toLinearMap ∘ₗ
      (polarPath hg hθ₁ hθ₂ (-1 / 2 : ℝ)).toLinearMap =
      (polarPath hg hθ₁ hθ₂ (-1 : ℝ)).toLinearMap := by
    ext x
    have hadd := polarPath_add hg hθ₁ hθ₂ (-1 / 2 : ℝ) (-1 / 2 : ℝ)
    have hsum : (-1 / 2 : ℝ) + (-1 / 2 : ℝ) = -1 := by ring
    rw [hsum] at hadd
    exact (LinearEquiv.congr_fun hadd x).symm
  have h1 := comp_polarPath_eq_polarPath_neg_comp hg hθ₁ hθ₂ 1
  rw [hmul, ← h1, toLinearMap_polarPath_one, ← LinearMap.comp_assoc, hθ₁.comp_self,
    LinearMap.id_comp]

/-- **Preservation of bilinear multiplications along `polarPath`**: if `θ₁` and `θ₂` both preserve
a bilinear map `B : V →ₗ[ℝ] V →ₗ[ℝ] V`, then `polarPath t` preserves `B` for every `t : ℝ`. -/
theorem polarPath_map_bilin (hg : g.IsSymm) {θ₁ θ₂ : V →ₗ[ℝ] V}
    (hθ₁ : g.IsCartanInvolution θ₁) (hθ₂ : g.IsCartanInvolution θ₂)
    {B : V →ₗ[ℝ] V →ₗ[ℝ] V} (hB₁ : ∀ x y, θ₁ (B x y) = B (θ₁ x) (θ₁ y))
    (hB₂ : ∀ x y, θ₂ (B x y) = B (θ₂ x) (θ₂ y)) (t : ℝ) (x y : V) :
    polarPath hg hθ₁ hθ₂ t (B x y) =
      B (polarPath hg hθ₁ hθ₂ t x) (polarPath hg hθ₁ hθ₂ t y) := by
  let b := polarBasis hg hθ₁ hθ₂
  let lam := polarEigenval hg hθ₁ hθ₂
  have hbasis : ∀ i j, polarPath hg hθ₁ hθ₂ t (B (b i) (b j)) =
      B (polarPath hg hθ₁ hθ₂ t (b i)) (polarPath hg hθ₁ hθ₂ t (b j)) := fun i j ↦ by
    have heig : (θ₁ ∘ₗ θ₂) (B (b i) (b j)) = (lam i * lam j) • B (b i) (b j) := by
      calc (θ₁ ∘ₗ θ₂) (B (b i) (b j))
        _ = B ((θ₁ ∘ₗ θ₂) (b i)) ((θ₁ ∘ₗ θ₂) (b j)) := by
            simp [LinearMap.comp_apply, hB₁, hB₂]
        _ = (lam i * lam j) • B (b i) (b j) := by
            rw [apply_polarBasis, apply_polarBasis]
            change B (lam i • b i) (lam j • b j) = _
            rw [LinearMap.map_smul₂, map_smul, smul_smul]
    have hdiag := diagLinearEquiv_apply_of_eigen (𝕜 := ℝ) (M := V)
      (ι := Fin (Module.finrank ℝ (CartanInnerSpace hθ₁))) (τ := ℝ) (N := θ₁ ∘ₗ θ₂) b
      (μ := lam) (_root_.id : ℝ → ℝ) (fun k ↦ apply_polarBasis hg hθ₁ hθ₂ k)
      _root_.Function.injective_id
      (d := fun k ↦ (lam k) ^ t)
      (fun k ↦ (Real.rpow_pos_of_pos (polarEigenval_pos hg hθ₁ hθ₂ k) t).ne')
      (fun r ↦ |r| ^ t)
      (fun k ↦ by rw [abs_of_pos (polarEigenval_pos hg hθ₁ hθ₂ k)]) heig
    have hmul : |lam i * lam j| ^ t = (lam i) ^ t * (lam j) ^ t := by
      rw [abs_of_pos (mul_pos (polarEigenval_pos hg hθ₁ hθ₂ i) (polarEigenval_pos hg hθ₁ hθ₂ j)),
        Real.mul_rpow (polarEigenval_pos hg hθ₁ hθ₂ i).le (polarEigenval_pos hg hθ₁ hθ₂ j).le]
    rw [polarPath, hdiag, hmul, diagLinearEquiv_apply_basis, diagLinearEquiv_apply_basis]
    change _ = B (lam i ^ t • b i) (lam j ^ t • b j)
    rw [LinearMap.map_smul₂, map_smul, smul_smul]
  conv_lhs => rw [← b.sum_repr x, ← b.sum_repr y]
  conv_rhs => rw [← b.sum_repr x, ← b.sum_repr y]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, hbasis]

end RealPolarConjugacy

end LinearMap.BilinForm
