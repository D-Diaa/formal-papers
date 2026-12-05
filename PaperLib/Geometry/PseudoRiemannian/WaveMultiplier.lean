module

public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import PaperLib.Geometry.PseudoRiemannian.Soliton
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trivial

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.AddOneForm
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Hom
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Endomorphism
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Pseudo-Riemannian Wave Multiplier and Morawetz Current Identities

Coordinate-free pseudo-Riemannian tensor calculus for wave energy-momentum tensors, deformation
tensors, Lie derivatives of $(0,2)$-tensors, and modified Morawetz multiplier identities on smooth
manifolds equipped with a nondegenerate metric `TauCeti.Manifold.ContMDiffNondegenerateMetric`
(arbitrary signature, no `[RiemannianBundle]` assumption):

- `PseudoRiemannian.bilinInner`: basis-free metric inner product on $(0,2)$-tensors, with
  symmetry, bilinearity, rank-1 evaluation, metric-trace contraction, and pseudo-orthonormal
  basis expansion.
- `PseudoRiemannian.covDerivOneForm`, `PseudoRiemannian.covDerivOneFormCLM`,
  `PseudoRiemannian.ricci_identity_vectorField`, `PseudoRiemannian.ricci_identity_oneForm`:
  covariant differentiation of $1$-forms and Ricci commutation identities on vector fields and
  $1$-forms.
- `PseudoRiemannian.deformationTensor`, `PseudoRiemannian.lieDerivBilin`,
  `PseudoRiemannian.lieDerivBilin_eq_covDeriv`: deformation tensor of a vector field, its
  trace and Killing-field characterization, and the intrinsic Lie derivative of a $(0,2)$-tensor
  expressed via any torsion-free covariant derivative.
- `PseudoRiemannian.waveEnergyMomentum`, `PseudoRiemannian.waveEnergyCurrent`,
  `PseudoRiemannian.divVec_waveEnergyCurrent`: energy-momentum tensor, multiplier energy
  current, and the divergence multiplier identity for the wave operator.
- `PseudoRiemannian.morawetzCurrent`, `PseudoRiemannian.divVec_morawetzCurrent`: modified
  Morawetz current and its general divergence identity.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace PseudoRiemannian

/-! ### 1. Bilinear Metric Inner Product and Trace Contractions -/

section BilinInner

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- The **metric inner product of two $(0,2)$-tensors** `B₁, B₂` at `x`:
`⟨B₁, B₂⟩_g = g^{μα} g^{νβ} (B₁)_{μν} (B₂)_{αβ} = tr(B₁♯ ∘ (B₂ᵀ)♯)`. -/
def bilinInner (x : M) (B₁ B₂ : LinearMap.BilinForm ℝ (TangentSpace I x)) : ℝ :=
  LinearMap.trace ℝ (TangentSpace I x)
    (((g x).toBilinForm.metricOp (g.nondegenerate x) B₁).comp
      ((g x).toBilinForm.metricOp (g.nondegenerate x) B₂.flip))

/-- Unfolding lemma for `bilinInner`. -/
theorem bilinInner_def (x : M) (B₁ B₂ : LinearMap.BilinForm ℝ (TangentSpace I x)) :
    bilinInner g x B₁ B₂ =
      LinearMap.trace ℝ (TangentSpace I x)
        (((g x).toBilinForm.metricOp (g.nondegenerate x) B₁).comp
          ((g x).toBilinForm.metricOp (g.nondegenerate x) B₂.flip)) := by rfl

/-- For symmetric `B₂`, `bilinInner g x B₁ B₂ = tr(B₁♯ ∘ B₂♯)`. -/
theorem bilinInner_eq_trace_comp_of_isSymm (x : M)
    (B₁ : LinearMap.BilinForm ℝ (TangentSpace I x))
    {B₂ : LinearMap.BilinForm ℝ (TangentSpace I x)} (hB₂ : B₂.IsSymm) :
    bilinInner g x B₁ B₂ =
      LinearMap.trace ℝ (TangentSpace I x)
        (((g x).toBilinForm.metricOp (g.nondegenerate x) B₁).comp
          ((g x).toBilinForm.metricOp (g.nondegenerate x) B₂)) := by
  have hflip : B₂.flip = B₂ := by ext u v; exact hB₂.eq v u
  rw [bilinInner_def, hflip]

/-- Dual-basis expansion of `bilinInner`:
`⟨B₁, B₂⟩_g = ∑ i, ∑ j, B₁ (d j) (b i) * B₂ (b j) (d i)` where `d` is the `g`-dual basis. -/
theorem bilinInner_eq_sum_dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι] (x : M)
    (B₁ B₂ : LinearMap.BilinForm ℝ (TangentSpace I x))
    (b : Module.Basis ι ℝ (TangentSpace I x)) :
    bilinInner g x B₁ B₂ =
      ∑ i, ∑ j,
        B₁ ((g x).toBilinForm.dualBasis (g.nondegenerate x) b j) (b i) *
          B₂ (b j) ((g x).toBilinForm.dualBasis (g.nondegenerate x) b i) := by
  let g₀ := (g x).toBilinForm; let hnd := g.nondegenerate x; let d := g₀.dualBasis hnd b
  rw [bilinInner_def, LinearMap.trace_eq_matrix_trace ℝ d]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.comp_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.BilinForm.dualBasis_repr_apply, LinearMap.BilinForm.apply_metricOp_apply g₀ hnd B₁]
  conv_lhs => rw [← d.sum_repr (g₀.metricOp hnd B₂.flip (d i))]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [d]
  rw [LinearMap.BilinForm.dualBasis_repr_apply,
    LinearMap.BilinForm.apply_metricOp_apply g₀ hnd B₂.flip]
  exact mul_comm _ _

/-- **Pseudo-orthonormal basis formula** for `bilinInner`: if `g x (b i) (b j) = δ_{ij} ε i`
with `ε i ^ 2 = 1`, then `⟨B₁, B₂⟩_g = ∑ i, ∑ j, ε i * ε j * B₁ (b i) (b j) * B₂ (b i) (b j)`. -/
theorem bilinInner_eq_sum_pseudoOrthonormal {ι : Type*} [Fintype ι] [DecidableEq ι] (x : M)
    (B₁ B₂ : LinearMap.BilinForm ℝ (TangentSpace I x))
    (b : Module.Basis ι ℝ (TangentSpace I x)) (ε : ι → ℝ)
    (hε : ∀ i, ε i ^ 2 = 1) (hb : ∀ i j, g x (b i) (b j) = if i = j then ε i else 0) :
    bilinInner g x B₁ B₂ = ∑ i, ∑ j, ε i * ε j * B₁ (b i) (b j) * B₂ (b i) (b j) := by
  let g₀ := (g x).toBilinForm; let hnd := g.nondegenerate x
  have hd : (g₀.dualBasis hnd b : ι → TangentSpace I x) = fun i ↦ ε i • b i := by
    refine (LinearMap.BilinForm.dualBasis_eq_iff hnd b (fun i ↦ ε i • b i)).2 fun i j ↦ ?_
    change g x (ε i • b i) (b j) = if j = i then 1 else 0
    rw [map_smul, smul_apply, smul_eq_mul, hb i j]
    split_ifs with h1 h2 h2
    · subst h1; simpa only [sq] using hε i
    · exact False.elim (h2 h1.symm)
    · exact False.elim (h1 h2.symm)
    · simp
  rw [bilinInner_eq_sum_dualBasis g x B₁ B₂ b, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [congrFun hd i, congrFun hd j, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul,
    smul_eq_mul]; ring

/-- Symmetry of `bilinInner`: `⟨B₁, B₂⟩_g = ⟨B₂, B₁⟩_g` for arbitrary $(0,2)$-tensors. -/
theorem bilinInner_comm (x : M) (B₁ B₂ : LinearMap.BilinForm ℝ (TangentSpace I x)) :
    bilinInner g x B₁ B₂ = bilinInner g x B₂ B₁ := by
  let b := Module.finBasis ℝ (TangentSpace I x)
  let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
  rw [bilinInner_eq_sum_dualBasis g x B₁ B₂ b, bilinInner_eq_sum_dualBasis g x B₂ B₁ d]
  have hdd : (g x).toBilinForm.dualBasis (g.nondegenerate x) d = b :=
    LinearMap.BilinForm.dualBasis_dualBasis (g.nondegenerate x) (g.symm x) b
  simp only [hdd]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

@[simp] theorem bilinInner_zero_left (x : M) (B : LinearMap.BilinForm ℝ (TangentSpace I x)) :
    bilinInner g x 0 B = 0 := by simp [bilinInner_def]

@[simp] theorem bilinInner_zero_right (x : M) (B : LinearMap.BilinForm ℝ (TangentSpace I x)) :
    bilinInner g x B 0 = 0 := by rw [bilinInner_comm, bilinInner_zero_left]

@[simp] theorem bilinInner_add_left (x : M)
    (B₁ B₂ B₃ : LinearMap.BilinForm ℝ (TangentSpace I x)) :
    bilinInner g x (B₁ + B₂) B₃ = bilinInner g x B₁ B₃ + bilinInner g x B₂ B₃ := by
  simp [bilinInner_def, LinearMap.add_comp]

@[simp] theorem bilinInner_add_right (x : M)
    (B₁ B₂ B₃ : LinearMap.BilinForm ℝ (TangentSpace I x)) :
    bilinInner g x B₁ (B₂ + B₃) = bilinInner g x B₁ B₂ + bilinInner g x B₁ B₃ := by
  rw [bilinInner_comm, bilinInner_add_left, bilinInner_comm g x B₂, bilinInner_comm g x B₃]

@[simp] theorem bilinInner_neg_left (x : M) (B₁ B₂ : LinearMap.BilinForm ℝ (TangentSpace I x)) :
    bilinInner g x (-B₁) B₂ = -bilinInner g x B₁ B₂ := by simp [bilinInner_def]

@[simp] theorem bilinInner_neg_right (x : M) (B₁ B₂ : LinearMap.BilinForm ℝ (TangentSpace I x)) :
    bilinInner g x B₁ (-B₂) = -bilinInner g x B₁ B₂ := by
  rw [bilinInner_comm, bilinInner_neg_left, bilinInner_comm]

@[simp] theorem bilinInner_sub_left (x : M)
    (B₁ B₂ B₃ : LinearMap.BilinForm ℝ (TangentSpace I x)) :
    bilinInner g x (B₁ - B₂) B₃ = bilinInner g x B₁ B₃ - bilinInner g x B₂ B₃ := by
  simp [bilinInner_def, LinearMap.sub_comp]

@[simp] theorem bilinInner_sub_right (x : M)
    (B₁ B₂ B₃ : LinearMap.BilinForm ℝ (TangentSpace I x)) :
    bilinInner g x B₁ (B₂ - B₃) = bilinInner g x B₁ B₂ - bilinInner g x B₁ B₃ := by
  rw [bilinInner_comm, bilinInner_sub_left, bilinInner_comm g x B₂, bilinInner_comm g x B₃]

@[simp] theorem bilinInner_smul_left (x : M) (c : ℝ)
    (B₁ B₂ : LinearMap.BilinForm ℝ (TangentSpace I x)) :
    bilinInner g x (c • B₁) B₂ = c * bilinInner g x B₁ B₂ := by
  simp [bilinInner_def, LinearMap.smul_comp]

@[simp] theorem bilinInner_smul_right (x : M) (c : ℝ)
    (B₁ B₂ : LinearMap.BilinForm ℝ (TangentSpace I x)) :
    bilinInner g x B₁ (c • B₂) = c * bilinInner g x B₁ B₂ := by
  rw [bilinInner_comm, bilinInner_smul_left, bilinInner_comm]

/-- Contracting the metric `g` against `B` recovers the metric trace `tr_g(B)`. -/
@[simp] theorem bilinInner_metric_left (x : M) (B : LinearMap.BilinForm ℝ (TangentSpace I x)) :
    bilinInner g x (g x).toBilinForm B =
      (g x).toBilinForm.metricTrace (g.nondegenerate x) B := by
  rw [bilinInner_def, LinearMap.BilinForm.metricOp_self, LinearMap.id_comp,
    ← LinearMap.BilinForm.metricTrace_def, LinearMap.BilinForm.metricTrace_flip (g.symm x)]

/-- Contracting `B` against the metric `g` recovers the metric trace `tr_g(B)`. -/
@[simp] theorem bilinInner_metric_right (x : M) (B : LinearMap.BilinForm ℝ (TangentSpace I x)) :
    bilinInner g x B (g x).toBilinForm =
      (g x).toBilinForm.metricTrace (g.nondegenerate x) B := by
  rw [bilinInner_comm, bilinInner_metric_left]

/-- Rank-1 contraction formula: `⟨α ⊗ β, B⟩_g = B(α♯, β♯)`. -/
theorem bilinInner_smulRight_left (x : M)
    (α β : Module.Dual ℝ (TangentSpace I x)) (B : LinearMap.BilinForm ℝ (TangentSpace I x)) :
    bilinInner g x (α.smulRight β) B =
      B ((g x).toBilinForm.metricSharp (g.nondegenerate x) α)
        ((g x).toBilinForm.metricSharp (g.nondegenerate x) β) := by
  let g₀ := (g x).toBilinForm; let hnd := g.nondegenerate x
  have hcomp : (g₀.metricOp hnd (α.smulRight β)).comp (g₀.metricOp hnd B.flip) =
      (α.comp (g₀.metricOp hnd B.flip)).smulRight (g₀.metricSharp hnd β) := by
    ext u; simp [LinearMap.BilinForm.metricOp_smulRight]
  rw [bilinInner_def, hcomp, LinearMap.trace_smulRight, LinearMap.comp_apply,
    ← LinearMap.BilinForm.apply_apply_metricSharp (g.symm x) hnd α,
    LinearMap.BilinForm.apply_metricOp_apply g₀ hnd B.flip]; rfl

/-- Contraction of `g.compLeft L` against a symmetric bilinear form `B` equals `tr(L ∘ B♯)`. -/
theorem bilinInner_compLeft_of_isSymm (x : M)
    (L : TangentSpace I x →ₗ[ℝ] TangentSpace I x)
    {B : LinearMap.BilinForm ℝ (TangentSpace I x)} (hB : B.IsSymm) :
    bilinInner g x ((g x).toBilinForm.compLeft L) B =
      LinearMap.trace ℝ (TangentSpace I x)
        (L.comp ((g x).toBilinForm.metricOp (g.nondegenerate x) B)) := by
  rw [bilinInner_eq_trace_comp_of_isSymm g x _ hB, LinearMap.BilinForm.metricOp_compLeft]

/-- Contraction of `g.compRight L` against a symmetric bilinear form `B` equals `tr(L ∘ B♯)`. -/
theorem bilinInner_compRight_of_isSymm (x : M)
    (L : TangentSpace I x →ₗ[ℝ] TangentSpace I x)
    {B : LinearMap.BilinForm ℝ (TangentSpace I x)} (_hB : B.IsSymm) :
    bilinInner g x ((g x).toBilinForm.compRight L) B =
      LinearMap.trace ℝ (TangentSpace I x)
        (L.comp ((g x).toBilinForm.metricOp (g.nondegenerate x) B)) := by
  have hflip : ((g x).toBilinForm.compRight L).flip = (g x).toBilinForm.compLeft L := by
    ext u v; exact (g.symm x).eq v (L u)
  rw [bilinInner_comm, bilinInner_def, hflip, LinearMap.BilinForm.metricOp_compLeft]
  exact LinearMap.trace_mul_comm ℝ _ _

end BilinInner

/-! ### 2. Covariant Derivative of 1-Forms and Ricci Identities -/

section OneFormRicci

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))

/-- The **covariant derivative of a $1$-form** `θ` along `X` evaluated on `Y`:
`(∇_X θ)(Y) = X(θ(Y)) - θ(∇_X Y)`. -/
def covDerivOneForm (θ : (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (X Y : Π x : M, TangentSpace I x) (x : M) : ℝ :=
  mvfderiv I (fun y ↦ θ y (Y y)) x (X x) - θ x (cov Y x (X x))

/-- Unfolding lemma for `covDerivOneForm`. -/
theorem covDerivOneForm_def (θ : (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (X Y : Π x : M, TangentSpace I x) (x : M) :
    covDerivOneForm cov θ X Y x =
      mvfderiv I (fun y ↦ θ y (Y y)) x (X x) - θ x (cov Y x (X x)) := by rfl

/-- The **covariant derivative of a $1$-form as a $1$-form section**, defined via the canonical
induced connection `cov.hom (CovariantDerivative.trivial ℝ)`. -/
def covDerivOneFormCLM [FiniteDimensional ℝ E] (θ : (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (X : Π x : M, TangentSpace I x) (x : M) : TangentSpace I x →L[ℝ] ℝ :=
  cov.hom (CovariantDerivative.trivial (I := I) ℝ) θ x (X x)

/-- Unfolding lemma for `covDerivOneFormCLM`. -/
theorem covDerivOneFormCLM_def [FiniteDimensional ℝ E]
    (θ : (x : M) → TangentSpace I x →L[ℝ] ℝ) (X : Π x : M, TangentSpace I x) (x : M) :
    covDerivOneFormCLM cov θ X x =
      cov.hom (CovariantDerivative.trivial (I := I) ℝ) θ x (X x) := by rfl

/-- On differentiable $1$-forms and vector fields, `covDerivOneFormCLM` evaluates to
`covDerivOneForm`. -/
@[simp] theorem covDerivOneFormCLM_apply [FiniteDimensional ℝ E]
    {θ : (x : M) → TangentSpace I x →L[ℝ] ℝ} {X Y : Π x : M, TangentSpace I x} {x : M}
    (hθ : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z ↦ TangentSpace I z →L[ℝ] ℝ) y (θ y)) x)
    (hY : MDiffAt (T% Y) x) :
    covDerivOneFormCLM cov θ X x (Y x) = covDerivOneForm cov θ X Y x := by
  rw [covDerivOneFormCLM_def, covDerivOneForm_def,
    cov.hom_apply (CovariantDerivative.trivial (I := I) ℝ) hθ hY (X x),
    CovariantDerivative.trivial_apply]

/-- **Ricci identity for vector fields**:
`(∇_X ∇_Y - ∇_Y ∇_X - ∇_{[X, Y]}) Z = R(X, Y) Z`. -/
theorem ricci_identity_vectorField [FiniteDimensional ℝ E] [T2Space M]
    [ContMDiffCovariantDerivative cov ∞] {X Y Z : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    cov (fun y ↦ cov Z y (Y y)) x (X x) - cov (fun y ↦ cov Z y (X y)) x (Y x) -
      cov Z x (mlieBracket I X Y x) = cov.curvatureTensor x (X x) (Y x) (Z x) := by
  rw [← cov.curvatureOperator_apply X Y Z x, ← cov.curvatureTensor_apply x hX hY hZ]

/-- **Ricci identity for $1$-forms**:
`((∇_X ∇_Y - ∇_Y ∇_X - ∇_{[X, Y]}) θ)(Z) = -θ(R(X, Y) Z)`. -/
theorem ricci_identity_oneForm [FiniteDimensional ℝ E] [T2Space M]
    [ContMDiffCovariantDerivative cov ∞] {θ : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hθ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun z ↦ TangentSpace I z →L[ℝ] ℝ) y (θ y)))
    {X Y Z : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    covDerivOneForm cov (covDerivOneFormCLM cov θ Y) X Z x -
      covDerivOneForm cov (covDerivOneFormCLM cov θ X) Y Z x -
      covDerivOneForm cov θ (mlieBracket I X Y) Z x =
        -θ x (cov.curvatureTensor x (X x) (Y x) (Z x)) := by
  let _ : IsManifold I (minSmoothness ℝ 2) M :=
    IsManifold.of_le (m := minSmoothness ℝ 2) (n := ∞) (by simp)
  let covStar := cov.hom (CovariantDerivative.trivial (I := I) ℝ)
  have hθY : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z ↦ TangentSpace I z →L[ℝ] ℝ) y (covDerivOneFormCLM cov θ Y y)) x :=
    ((covStar.contMDiff_apply hY hθ) x).mdifferentiableAt (by simp)
  have hθX : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z ↦ TangentSpace I z →L[ℝ] ℝ) y (covDerivOneFormCLM cov θ X y)) x :=
    ((covStar.contMDiff_apply hX hθ) x).mdifferentiableAt (by simp)
  have hθd : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z ↦ TangentSpace I z →L[ℝ] ℝ) y (θ y)) x := (hθ x).mdifferentiableAt (by simp)
  have hZd : MDiffAt (T% Z) x := (hZ x).mdifferentiableAt (by simp)
  rw [← covDerivOneFormCLM_apply cov hθY hZd, ← covDerivOneFormCLM_apply cov hθX hZd,
    ← covDerivOneFormCLM_apply cov hθd hZd]
  have hfunY : covDerivOneFormCLM cov θ Y = fun y ↦ covStar θ y (Y y) :=
    funext fun y ↦ covDerivOneFormCLM_def cov θ Y y
  have hfunX : covDerivOneFormCLM cov θ X = fun y ↦ covStar θ y (X y) :=
    funext fun y ↦ covDerivOneFormCLM_def cov θ X y
  have hcurv : covDerivOneFormCLM cov (covDerivOneFormCLM cov θ Y) X x (Z x) -
      covDerivOneFormCLM cov (covDerivOneFormCLM cov θ X) Y x (Z x) -
      covDerivOneFormCLM cov θ (mlieBracket I X Y) x (Z x) =
      covStar.curvatureOperator X Y θ x (Z x) := by
    rw [hfunY, hfunX, covDerivOneFormCLM_def, covDerivOneFormCLM_def, covDerivOneFormCLM_def,
      curvatureOperator_apply]
    simp only [sub_apply, covStar]
  rw [hcurv, curvatureOperator_hom_apply cov (CovariantDerivative.trivial (I := I) ℝ)
    hθ hZ hX hY x, ← cov.curvatureTensor_apply x hX hY hZ]
  have hscal : ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ θ y (Z y)) x := by
    simpa [Trivial.eq_trivialization] using
      (contMDiffAt_totalSpace_iff.mp ((hθ x).clm_bundle_apply (hZ x))).2
  have htriv : (CovariantDerivative.trivial (I := I) ℝ).curvatureOperator X Y
      (fun y ↦ θ y (Z y)) x = 0 := by
    rw [curvatureOperator_apply]; simp only [CovariantDerivative.trivial_apply]
    linarith [mvfderiv_mlieBracket hscal (by simp)
      ((hX x).mdifferentiableAt (by simp)) ((hY x).mdifferentiableAt (by simp))]
  rw [htriv, zero_sub]

end OneFormRicci

/-! ### 3. Deformation Tensor and Lie Derivative of $(0,2)$-Tensors -/

section DeformationAndLie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The **deformation tensor** `π^X = 𝓛_X g` of a vector field `X` with respect to a smooth
nondegenerate metric `g`, defined as `g.lieDerivMetric g.leviCivitaConnection X`. -/
def deformationTensor (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (X : Π x : M, TangentSpace I x) (x : M) : LinearMap.BilinForm ℝ (TangentSpace I x) :=
  g.lieDerivMetric g.leviCivitaConnection X x

/-- Unfolding lemma for `deformationTensor`. -/
theorem deformationTensor_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (X : Π x : M, TangentSpace I x) (x : M) :
    deformationTensor g X x = g.lieDerivMetric g.leviCivitaConnection X x := by rfl

/-- Pointwise evaluation `(π^X)_x(u, v) = g_x(∇_u X, v) + g_x(u, ∇_v X)`. -/
@[simp, grind =] theorem deformationTensor_apply
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (X : Π x : M, TangentSpace I x) (x : M) (u v : TangentSpace I x) :
    deformationTensor g X x u v =
      g x (g.leviCivitaConnection X x u) v + g x u (g.leviCivitaConnection X x v) :=
  g.lieDerivMetric_apply g.leviCivitaConnection X x u v

/-- Symmetry of the deformation tensor: `π^X(u, v) = π^X(v, u)`. -/
theorem deformationTensor_comm (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (X : Π x : M, TangentSpace I x) (x : M) (u v : TangentSpace I x) :
    deformationTensor g X x u v = deformationTensor g X x v u :=
  g.lieDerivMetric_comm g.leviCivitaConnection X x u v

/-- The deformation tensor is a symmetric bilinear form. -/
theorem deformationTensor_isSymm (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (X : Π x : M, TangentSpace I x) (x : M) : (deformationTensor g X x).IsSymm :=
  g.lieDerivMetric_isSymm g.leviCivitaConnection X x

/-- The metric trace of the deformation tensor equals twice the divergence:
`tr_g(π^X) = 2 div X`. -/
theorem metricTrace_deformationTensor (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (X : Π x : M, TangentSpace I x) (x : M) :
    (g x).toBilinForm.metricTrace (g.nondegenerate x) (deformationTensor g X x) =
      2 * divVec g.leviCivitaConnection X x :=
  g.metricTrace_lieDerivMetric g.leviCivitaConnection X x

/-- A vector field has vanishing deformation tensor everywhere if and only if it is a Killing
vector field. -/
theorem deformationTensor_eq_zero_iff_isKillingField
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (X : Π x : M, TangentSpace I x) :
    (∀ x : M, deformationTensor g X x = 0) ↔ g.IsKillingField g.leviCivitaConnection X := by
  rw [g.isKillingField_iff]; rfl

/-- Contraction of the deformation tensor with the Hessian of a `C^∞` scalar function:
`⟨π^X, Hess_g φ⟩_g = 2 tr((∇X) ∘ HessOp_g φ)`. -/
theorem bilinInner_deformationTensor_hessian
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (X : Π x : M, TangentSpace I x) (x : M) :
    bilinInner g x (deformationTensor g X x) (g.hessian φ x) =
      2 * LinearMap.trace ℝ (TangentSpace I x)
        ((g.leviCivitaConnection X x).toLinearMap.comp (g.hessianOp φ x).toLinearMap) := by
  have hsym := g.hessian_isSymm hφ x
  have hop : (g x).toBilinForm.metricOp (g.nondegenerate x) (g.hessian φ x) =
      (g.hessianOp φ x).toLinearMap := by
    rw [g.hessian_def, LinearMap.BilinForm.metricOp_compLeft]
  rw [deformationTensor_def, g.lieDerivMetric_def, bilinInner_add_left,
    bilinInner_compLeft_of_isSymm g x _ hsym, bilinInner_compRight_of_isSymm g x _ hsym, hop]; ring

private def lieDerivBilinAux (B : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (Z σ τ : Π x : M, TangentSpace I x) (x : M) : ℝ :=
  mvfderiv I (fun y ↦ B y (σ y) (τ y)) x (Z x) -
    B x (mlieBracket I Z σ x) (τ x) - B x (σ x) (mlieBracket I Z τ x)

private theorem tensorialAt_lieDerivBilinAux_left
    {B : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {Z τ : Π x : M, TangentSpace I x} {x : M}
    (hb : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄,
      MDiffAt (T% σ) x → MDiffAt (T% τ) x → MDiffAt (fun y ↦ B y (σ y) (τ y)) x)
    (hτ : MDiffAt (T% τ) x) :
    TensorialAt I E (lieDerivBilinAux B Z · τ x) x where
  smul {f σ} hf hσ := by
    simp only [lieDerivBilinAux, mvfderiv_fun_mul hf (hb hσ hτ), mlieBracket_smul_right hf hσ,
      add_apply, smul_apply, Pi.smul_apply', map_add, map_smul, smul_eq_mul]; ring
  add {σ σ'} hσ hσ' := by
    simp only [lieDerivBilinAux, mvfderiv_fun_add (hb hσ hτ) (hb hσ' hτ),
      mlieBracket_add_right hσ hσ', add_apply, Pi.add_apply, map_add]; ring

private theorem tensorialAt_lieDerivBilinAux_right
    {B : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {Z σ : Π x : M, TangentSpace I x} {x : M}
    (hb : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄,
      MDiffAt (T% σ) x → MDiffAt (T% τ) x → MDiffAt (fun y ↦ B y (σ y) (τ y)) x)
    (hσ : MDiffAt (T% σ) x) :
    TensorialAt I E (lieDerivBilinAux B Z σ · x) x where
  smul {f τ} hf hτ := by
    simp only [lieDerivBilinAux, mvfderiv_fun_mul hf (hb hσ hτ), mlieBracket_smul_right hf hτ,
      add_apply, smul_apply, Pi.smul_apply', map_add, map_smul, smul_eq_mul]; ring
  add {τ τ'} hτ hτ' := by
    simp only [lieDerivBilinAux, mvfderiv_fun_add (hb hσ hτ) (hb hσ hτ'),
      mlieBracket_add_right hτ hτ', add_apply, Pi.add_apply, map_add]; ring

/-- The **intrinsic Lie derivative of a $(0,2)$-tensor field** `B` along a vector field `Z` at `x`,
determined on differentiable vector fields `X, Y` by
`(𝓛_Z B)(X, Y) = Z(B(X, Y)) - B([Z, X], Y) - B(X, [Z, Y])`. -/
def lieDerivBilin (B : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (Z : Π x : M, TangentSpace I x) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ := by
  classical
  exact if hb : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄,
      MDiffAt (T% σ) x → MDiffAt (T% τ) x → MDiffAt (fun y ↦ B y (σ y) (τ y)) x then
    TensorialAt.mkHom₂ (lieDerivBilinAux B Z · · x) x
      (fun _ ↦ tensorialAt_lieDerivBilinAux_left hb)
      (fun _ ↦ tensorialAt_lieDerivBilinAux_right hb)
  else 0

/-- Evaluation of `lieDerivBilin` on differentiable vector fields `X, Y`:
`(𝓛_Z B)(X, Y) = Z(B(X, Y)) - B([Z, X], Y) - B(X, [Z, Y])`. -/
theorem lieDerivBilin_apply
    {B : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {Z X Y : Π x : M, TangentSpace I x} {x : M}
    (hb : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄,
      MDiffAt (T% σ) x → MDiffAt (T% τ) x → MDiffAt (fun y ↦ B y (σ y) (τ y)) x)
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    lieDerivBilin B Z x (X x) (Y x) =
      mvfderiv I (fun y ↦ B y (X y) (Y y)) x (Z x) -
        B x (mlieBracket I Z X x) (Y x) - B x (X x) (mlieBracket I Z Y x) := by
  classical
  rw [lieDerivBilin, dite_eq_left hb, TensorialAt.mkHom₂_apply _ _ hX hY, lieDerivBilinAux]

/-- **Covariant-derivative formula for the Lie derivative of a $(0,2)$-tensor**:
for any torsion-free covariant derivative `cov`,
`(𝓛_Z B)(u, v) = (∇_Z B)(u, v) + B(∇_u Z, v) + B(u, ∇_v Z)`. -/
theorem lieDerivBilin_eq_covDeriv
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (ht : cov.torsion = 0)
    {B : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {Z : Π x : M, TangentSpace I x} {x : M}
    (hb : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄,
      MDiffAt (T% σ) x → MDiffAt (T% τ) x → MDiffAt (fun y ↦ B y (σ y) (τ y)) x)
    (hZ : MDiffAt (T% Z) x) (u v : TangentSpace I x) :
    lieDerivBilin B Z x u v =
      cov.derivBilinearTensor B x u v (Z x) + B x (cov Z x u) v + B x u (cov Z x v) := by
  let U := extend E u; let V := extend E v
  have hU : MDiffAt (T% U) x := mdifferentiableAt_extend I E u
  have hV : MDiffAt (T% V) x := mdifferentiableAt_extend I E v
  have hZU := (torsion_eq_zero_iff cov).1 ht hZ hU
  have hZV := (torsion_eq_zero_iff cov).1 ht hZ hV
  have hlie := lieDerivBilin_apply (B := B) (Z := Z) hb hU hV
  have hder := cov.derivBilinearTensor_apply hb hU hV (Z x)
  simp only [U, V, extend_apply_self] at hZU hZV hlie hder
  rw [hlie, hder, ← hZU, ← hZV]; simp only [map_sub, sub_apply]; ring

/-- For a smooth nondegenerate metric `g`, the intrinsic Lie derivative `lieDerivBilin g Z`
agrees with the deformation tensor `deformationTensor g Z`. -/
theorem lieDerivBilin_metric_eq_deformationTensor
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {Z : Π x : M, TangentSpace I x} {x : M} (hZ : MDiffAt (T% Z) x)
    (u v : TangentSpace I x) :
    lieDerivBilin g Z x u v = deformationTensor g Z x u v := by
  have hb : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄,
      MDiffAt (T% σ) x → MDiffAt (T% τ) x → MDiffAt (fun y ↦ g y (σ y) (τ y)) x :=
    fun _ _ hσ hτ ↦ g.mdifferentiableAt_apply hσ hτ
  rw [lieDerivBilin_eq_covDeriv g.leviCivitaConnection
    g.isLeviCivitaConnection_leviCivitaConnection.torsion hb hZ u v,
    g.isLeviCivitaConnection_leviCivitaConnection.derivBilinearTensor_eq_zero x]
  simp [deformationTensor_apply]

end DeformationAndLie

/-! ### 4. Divergence Product Rules, Wave Energy-Momentum Tensor, and Multiplier Identity -/

section DivVecRules

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Additivity of vector-field divergence on differentiable vector fields. -/
theorem divVec_add (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    {V W : Π x : M, TangentSpace I x} {x : M} (hV : MDiffAt (T% V) x) (hW : MDiffAt (T% W) x) :
    divVec cov (V + W) x = divVec cov V x + divVec cov W x := by
  rw [divVec_def, divVec_def, divVec_def, cov.isCovariantDerivativeOnUniv.add hV hW]; simp

/-- Negation of vector-field divergence on a differentiable vector field. -/
theorem divVec_neg (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    {V : Π x : M, TangentSpace I x} {x : M} (hV : MDiffAt (T% V) x) :
    divVec cov (-V) x = -divVec cov V x := by
  rw [divVec_def, divVec_def, cov.isCovariantDerivativeOnUniv.neg hV]; simp

/-- Subtractivity of vector-field divergence on differentiable vector fields. -/
theorem divVec_sub (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    {V W : Π x : M, TangentSpace I x} {x : M} (hV : MDiffAt (T% V) x) (hW : MDiffAt (T% W) x) :
    divVec cov (V - W) x = divVec cov V x - divVec cov W x := by
  rw [divVec_def, divVec_def, divVec_def, cov.isCovariantDerivativeOnUniv.sub hV hW]; simp

/-- **Leibniz rule for divergence**: `div(f • V) = df(V) + f * div V`. -/
theorem divVec_smul [FiniteDimensional ℝ E]
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    {f : M → ℝ} {V : Π x : M, TangentSpace I x} {x : M}
    (hf : MDiffAt f x) (hV : MDiffAt (T% V) x) :
    divVec cov (f • V) x = mvfderiv I f x (V x) + f x * divVec cov V x := by
  rw [divVec_def, divVec_def, cov.isCovariantDerivativeOnUniv.leibniz hV hf]
  have hclm : ((f x • cov V x + (mvfderiv I f x).smulRight (V x)).toLinearMap) =
      f x • (cov V x).toLinearMap + (mvfderiv I f x).toLinearMap.smulRight (V x) := by
    ext u; simp
  rw [hclm, map_add, map_smul, LinearMap.trace_smulRight, ContinuousLinearMap.coe_coe,
    smul_eq_mul, add_comm]

end DivVecRules

section WaveMultiplier

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The **wave energy-momentum tensor** of a scalar field `φ`:
`T[φ]_x(u, v) = dφ_x(u) dφ_x(v) - (1 / 2) g_x(u, v) g_x(∇φ, ∇φ)`. -/
def waveEnergyMomentum (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (φ : M → ℝ) (x : M) : LinearMap.BilinForm ℝ (TangentSpace I x) :=
  (mvfderiv I φ x).toLinearMap.smulRight (mvfderiv I φ x).toLinearMap -
    ((1 / 2 : ℝ) * g x (lorentzGrad g φ x) (lorentzGrad g φ x)) • (g x).toBilinForm

/-- Unfolding lemma for `waveEnergyMomentum`. -/
theorem waveEnergyMomentum_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (φ : M → ℝ) (x : M) :
    waveEnergyMomentum g φ x =
      (mvfderiv I φ x).toLinearMap.smulRight (mvfderiv I φ x).toLinearMap -
        ((1 / 2 : ℝ) * g x (lorentzGrad g φ x) (lorentzGrad g φ x)) • (g x).toBilinForm := by
  rfl

/-- Pointwise evaluation of `waveEnergyMomentum`. -/
@[simp, grind =] theorem waveEnergyMomentum_apply
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (φ : M → ℝ) (x : M) (u v : TangentSpace I x) :
    waveEnergyMomentum g φ x u v =
      mvfderiv I φ x u * mvfderiv I φ x v -
        (1 / 2 : ℝ) * g x u v * g x (lorentzGrad g φ x) (lorentzGrad g φ x) := by
  simp only [waveEnergyMomentum_def, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.smulRight_apply, ContinuousLinearMap.coe_coe, ContinuousLinearMap.toBilinForm_apply,
    smul_eq_mul]; ring

/-- Symmetry of the wave energy-momentum tensor. -/
theorem waveEnergyMomentum_comm (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (φ : M → ℝ) (x : M) (u v : TangentSpace I x) :
    waveEnergyMomentum g φ x u v = waveEnergyMomentum g φ x v u := by
  simp only [waveEnergyMomentum_apply, g.apply_comm x u v]; ring

/-- `waveEnergyMomentum g φ x` is a symmetric bilinear form. -/
theorem waveEnergyMomentum_isSymm (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (φ : M → ℝ) (x : M) : (waveEnergyMomentum g φ x).IsSymm :=
  ⟨waveEnergyMomentum_comm g φ x⟩

/-- The **wave energy current** associated to a multiplier vector field `X`:
`J^X[φ] = (X φ) ∇φ - (1 / 2) g(∇φ, ∇φ) X`. -/
def waveEnergyCurrent (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (φ : M → ℝ) (X : Π x : M, TangentSpace I x) (x : M) : TangentSpace I x :=
  mvfderiv I φ x (X x) • lorentzGrad g φ x -
    ((1 / 2 : ℝ) * g x (lorentzGrad g φ x) (lorentzGrad g φ x)) • X x

/-- Unfolding lemma for `waveEnergyCurrent`. -/
theorem waveEnergyCurrent_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (φ : M → ℝ) (X : Π x : M, TangentSpace I x) (x : M) :
    waveEnergyCurrent g φ X x =
      mvfderiv I φ x (X x) • lorentzGrad g φ x -
        ((1 / 2 : ℝ) * g x (lorentzGrad g φ x) (lorentzGrad g φ x)) • X x := by rfl

/-- Pairing `waveEnergyCurrent` against any tangent vector `v` recovers `T[φ](X, v)`. -/
theorem apply_waveEnergyCurrent (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (φ : M → ℝ) (X : Π x : M, TangentSpace I x) (x : M) (v : TangentSpace I x) :
    g x (waveEnergyCurrent g φ X x) v = waveEnergyMomentum g φ x (X x) v := by
  rw [waveEnergyCurrent_def, map_sub, sub_apply, map_smul, map_smul, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, apply_lorentzGrad_apply, waveEnergyMomentum_apply]; ring

/-- **Wave multiplier identity**:
`div(J^X[φ]) = (□_g φ) (X φ) + (1 / 2) ⟨T[φ], π^X⟩_g`. -/
theorem divVec_waveEnergyCurrent (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    {X : Π x : M, TangentSpace I x} {x : M} (hX : MDiffAt (T% X) x) :
    divVec g.leviCivitaConnection (waveEnergyCurrent g φ X) x =
      g.dalembertian φ x * mvfderiv I φ x (X x) +
        (1 / 2 : ℝ) * bilinInner g x (waveEnergyMomentum g φ x) (deformationTensor g X x) := by
  let G := lorentzGrad g φ
  have hG : MDiffAt (T% G) x := (contMDiff_lorentzGrad g hφ).mdifferentiableAt (by simp)
  have hf₁ : MDiffAt (fun y ↦ mvfderiv I φ y (X y)) x := by
    have hfun : (fun y ↦ mvfderiv I φ y (X y)) = fun y ↦ g y (G y) (X y) :=
      funext fun y ↦ (apply_lorentzGrad_apply g φ y (X y)).symm
    rw [hfun]; exact g.mdifferentiableAt_apply hG hX
  have hnorm : MDiffAt (fun y ↦ g y (G y) (G y)) x := g.mdifferentiableAt_apply hG hG
  have hf₂ : MDiffAt (fun y ↦ (1 / 2 : ℝ) * g y (G y) (G y)) x :=
    (mdifferentiableAt_const (c := (1 / 2 : ℝ))).mul hnorm
  have hJ : waveEnergyCurrent g φ X =
      (fun y ↦ mvfderiv I φ y (X y)) • G - (fun y ↦ (1 / 2 : ℝ) * g y (G y) (G y)) • X := rfl
  rw [hJ, divVec_sub g.leviCivitaConnection (hf₁.smul_section hG) (hf₂.smul_section hX),
    divVec_smul g.leviCivitaConnection hf₁ hG, divVec_smul g.leviCivitaConnection hf₂ hX]
  have hd₁ : mvfderiv I (fun y ↦ mvfderiv I φ y (X y)) x (G x) =
      g.hessian φ x (G x) (X x) + g x (G x) (g.leviCivitaConnection X x (G x)) := by
    have hfun : (fun y ↦ mvfderiv I φ y (X y)) = fun y ↦ g y (G y) (X y) :=
      funext fun y ↦ (apply_lorentzGrad_apply g φ y (X y)).symm
    rw [hfun, g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq
      hG hX (G x), g.hessian_apply]
  have hd₂ : mvfderiv I (fun y ↦ (1 / 2 : ℝ) * g y (G y) (G y)) x (X x) =
      g.hessian φ x (X x) (G x) := by
    have hmul := congr($(mvfderiv_fun_mul (mdifferentiableAt_const (c := (1 / 2 : ℝ))) hnorm) (X x))
    rw [add_apply, smul_apply, smul_apply, mvfderiv_const, zero_apply, smul_zero, add_zero,
      smul_eq_mul, g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq
        hG hG (X x), g.apply_comm x (G x), ← g.hessian_apply] at hmul
    linarith
  have hinner : bilinInner g x (waveEnergyMomentum g φ x) (deformationTensor g X x) =
      2 * g x (G x) (g.leviCivitaConnection X x (G x)) -
        g x (G x) (G x) * divVec g.leviCivitaConnection X x := by
    have hsharp : (g x).toBilinForm.metricSharp (g.nondegenerate x) (mvfderiv I φ x).toLinearMap =
        G x := ((LinearMap.BilinForm.eq_metricSharp_iff (g.nondegenerate x) (G x)
      (mvfderiv I φ x).toLinearMap).2 (apply_lorentzGrad_apply g φ x)).symm
    rw [waveEnergyMomentum_def, bilinInner_sub_left, bilinInner_smul_left,
      bilinInner_smulRight_left, hsharp, deformationTensor_apply,
      g.apply_comm x (g.leviCivitaConnection X x (G x)) (G x),
      bilinInner_metric_left, metricTrace_deformationTensor]; ring
  rw [hd₁, hd₂, g.hessian_comm hφ x (G x) (X x), ← g.dalembertian_def, hinner]; ring

end WaveMultiplier

/-! ### 5. Modified Morawetz Current and General Divergence Identity -/

section Morawetz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The **modified Morawetz current** associated to a multiplier vector field `X` and scalar
weight `w`: `J^{X, w}[φ] = J^X[φ] + (w φ) ∇φ - (1 / 2) φ² ∇w`. -/
def morawetzCurrent (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (φ : M → ℝ) (X : Π x : M, TangentSpace I x) (w : M → ℝ) (x : M) : TangentSpace I x :=
  waveEnergyCurrent g φ X x + (w x * φ x) • lorentzGrad g φ x -
    ((1 / 2 : ℝ) * φ x ^ 2) • lorentzGrad g w x

/-- Unfolding lemma for `morawetzCurrent`. -/
theorem morawetzCurrent_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (φ : M → ℝ) (X : Π x : M, TangentSpace I x) (w : M → ℝ) (x : M) :
    morawetzCurrent g φ X w x =
      waveEnergyCurrent g φ X x + (w x * φ x) • lorentzGrad g φ x -
        ((1 / 2 : ℝ) * φ x ^ 2) • lorentzGrad g w x := by rfl

/-- **General Morawetz divergence identity**:
`div(J^{X, w}[φ]) = (□_g φ)(X φ + w φ) + (1 / 2) ⟨T[φ], π^X⟩_g + w g(∇φ, ∇φ) - (1 / 2)(□_g w) φ²`.
-/
theorem divVec_morawetzCurrent (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {φ w : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hw : ContMDiff I 𝓘(ℝ) ∞ w)
    {X : Π x : M, TangentSpace I x} {x : M} (hX : MDiffAt (T% X) x) :
    divVec g.leviCivitaConnection (morawetzCurrent g φ X w) x =
      g.dalembertian φ x * (mvfderiv I φ x (X x) + w x * φ x) +
        (1 / 2 : ℝ) * bilinInner g x (waveEnergyMomentum g φ x) (deformationTensor g X x) +
        w x * g x (lorentzGrad g φ x) (lorentzGrad g φ x) -
        (1 / 2 : ℝ) * g.dalembertian w x * φ x ^ 2 := by
  let Gφ := lorentzGrad g φ; let Gw := lorentzGrad g w
  have hφd : MDiffAt φ x := (hφ x).mdifferentiableAt (by simp)
  have hwd : MDiffAt w x := (hw x).mdifferentiableAt (by simp)
  have hGφ : MDiffAt (T% Gφ) x := (contMDiff_lorentzGrad g hφ).mdifferentiableAt (by simp)
  have hGw : MDiffAt (T% Gw) x := (contMDiff_lorentzGrad g hw).mdifferentiableAt (by simp)
  have hJdiff : MDiffAt (T% (waveEnergyCurrent g φ X)) x := by
    have hf₁ : MDiffAt (fun y ↦ mvfderiv I φ y (X y)) x := by
      have hfun : (fun y ↦ mvfderiv I φ y (X y)) = fun y ↦ g y (Gφ y) (X y) :=
        funext fun y ↦ (apply_lorentzGrad_apply g φ y (X y)).symm
      rw [hfun]; exact g.mdifferentiableAt_apply hGφ hX
    have hf₂ : MDiffAt (fun y ↦ (1 / 2 : ℝ) * g y (Gφ y) (Gφ y)) x :=
      (mdifferentiableAt_const (c := (1 / 2 : ℝ))).mul (g.mdifferentiableAt_apply hGφ hGφ)
    have hsub : waveEnergyCurrent g φ X = (fun y ↦ mvfderiv I φ y (X y)) • Gφ +
        (fun y ↦ -((1 / 2 : ℝ) * g y (Gφ y) (Gφ y))) • X := by
      funext y
      simp only [waveEnergyCurrent_def, Pi.add_apply, Pi.smul_apply', sub_eq_add_neg,
        neg_smul, Gφ]
    rw [hsub]; exact mdifferentiableAt_add_section (hf₁.smul_section hGφ) (hf₂.neg.smul_section hX)
  have hwφ : MDiffAt (fun y ↦ w y * φ y) x := hwd.mul hφd
  have hφsq : MDiffAt (fun y ↦ (1 / 2 : ℝ) * φ y ^ 2) x :=
    (mdifferentiableAt_const (c := (1 / 2 : ℝ))).mul (hφd.pow 2)
  have hM : morawetzCurrent g φ X w = (waveEnergyCurrent g φ X + (fun y ↦ w y * φ y) • Gφ) -
      (fun y ↦ (1 / 2 : ℝ) * φ y ^ 2) • Gw := rfl
  rw [hM, divVec_sub g.leviCivitaConnection
      (mdifferentiableAt_add_section hJdiff (hwφ.smul_section hGφ)) (hφsq.smul_section hGw),
    divVec_add g.leviCivitaConnection hJdiff (hwφ.smul_section hGφ),
    divVec_waveEnergyCurrent g hφ hX, divVec_smul g.leviCivitaConnection hwφ hGφ,
    divVec_smul g.leviCivitaConnection hφsq hGw]
  have hdwφ : mvfderiv I (fun y ↦ w y * φ y) x (Gφ x) =
      w x * g x (Gφ x) (Gφ x) + φ x * g x (Gw x) (Gφ x) := by
    have hm := congr($(mvfderiv_fun_mul hwd hφd) (Gφ x))
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      ← apply_lorentzGrad_apply g φ x (Gφ x), ← apply_lorentzGrad_apply g w x (Gφ x)] at hm
    exact hm
  have hdφsq : mvfderiv I (fun y ↦ (1 / 2 : ℝ) * φ y ^ 2) x (Gw x) =
      φ x * g x (Gw x) (Gφ x) := by
    have hsq : (fun y ↦ (1 / 2 : ℝ) * φ y ^ 2) = fun y ↦ (1 / 2 : ℝ) * (φ * φ) y :=
      funext fun y ↦ by dsimp [Pi.mul_apply]; ring
    rw [hsq]
    have hm₁ := congr($(mvfderiv_fun_mul (mdifferentiableAt_const (c := (1 / 2 : ℝ)))
      (hφd.mul hφd)) (Gw x))
    have hm₂ := congr($(mvfderiv_mul hφd hφd) (Gw x))
    simp only [add_apply, smul_apply, mvfderiv_const, smul_zero, add_zero,
      smul_eq_mul, hm₂, ← apply_lorentzGrad_apply g φ x (Gw x)] at hm₁
    have hsym : g x (lorentzGrad g φ x) (Gw x) = g x (Gw x) (Gφ x) :=
      g.apply_comm x (lorentzGrad g φ x) (Gw x)
    rw [hsym] at hm₁
    linarith
  rw [hdwφ, hdφsq, ← g.dalembertian_def φ x, ← g.dalembertian_def w x]; ring

end Morawetz

end PseudoRiemannian

end
