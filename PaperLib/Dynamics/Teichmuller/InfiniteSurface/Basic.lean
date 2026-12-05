/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Infinite-Type Translation Surfaces, Saddle Connections, Flat Cylinders, and Spines

Core definitions and foundational properties (under standard Lean axioms) for infinite-type
translation surfaces, saddle connections, flat cylinders with boundary extensions to the metric
completion, countable cylinder decompositions, and rigid spines:

1. **Planar frames and shears (`PaperLib.Dynamics.Teichmuller.InfiniteSurface.dirVec`,
   `PaperLib.Dynamics.Teichmuller.InfiniteSurface.perpDirVec`,
   `PaperLib.Dynamics.Teichmuller.InfiniteSurface.dirFrame`,
   `PaperLib.Dynamics.Teichmuller.InfiniteSurface.rotMatrixSL2`,
   `PaperLib.Dynamics.Teichmuller.InfiniteSurface.upperShearSL2`,
   `PaperLib.Dynamics.Teichmuller.InfiniteSurface.parabolicShearSL2`,
   `PaperLib.Dynamics.Teichmuller.InfiniteSurface.IsParallelDir`)**: direction-adapted orthonormal
   bases in $\mathbb{R}^2$, conjugation of unipotent shears in $\mathrm{SL}_2(\mathbb{R})$, and
   equivalence-relation API for parallel unoriented directions.
2. **Infinite-type translation surfaces
   (`PaperLib.Dynamics.Teichmuller.InfiniteSurface.InfiniteTranslationSurface`)**: a Hausdorff
   topological $2$-manifold `Carrier` equipped with a translation atlas valued in $\mathbb{R}^2$
   whose transition maps are locally translations, a complete ambient metric completion `Completion`
   containing `Carrier` via a dense open topological embedding `toCompletion` that is locally an
   Euclidean isometry on charts with singular locus `singularSet`, and a Borel flat area measure
   `areaMeasure` matching planar Lebesgue measure in every translation chart.
3. **Saddle connections (`PaperLib.Dynamics.Teichmuller.InfiniteSurface.SaddleConnection`)**: open
   unit-speed straight-line segments $\sigma : (0, L) \to X$ whose continuous extension
   $\widehat{\sigma} : [0, L] \to \widehat{X}$ starts and ends in the singular locus $\Sigma$, with
   developed holonomy vector
   $\mathrm{hol}(\sigma) = L e^{i\theta} \in \mathbb{R}^2 \setminus \{0\}$.
4. **Flat cylinders, decompositions, and rigid spines
   (`PaperLib.Dynamics.Teichmuller.InfiniteSurface.InfFlatCylinder`,
   `PaperLib.Dynamics.Teichmuller.InfiniteSurface.InfCylinderDecomposition`,
   `PaperLib.Dynamics.Teichmuller.InfiniteSurface.IsRigidSpine`,
   `PaperLib.Dynamics.Teichmuller.InfiniteSurface.HasRigidSpineDecomposition`,
   `PaperLib.Dynamics.Teichmuller.InfiniteSurface.rigidSpineHolonomies`)**: closed cylinders whose
   open cores are isometric translation images of $(\mathbb{R}/c\mathbb{Z}) \times (0, w)$ with
   continuous periodic boundary extensions to $\widehat{X}$ hitting $\Sigma$ on both boundary
   components, derived flat area $c \cdot w$, standard conformal modulus $w / c$ and inverse modulus
   $c / w$, countable pairwise interior-disjoint decompositions with dense union, and rigid spines.

## Main definitions

- `PaperLib.Dynamics.Teichmuller.InfiniteSurface.dirVec`,
  `PaperLib.Dynamics.Teichmuller.InfiniteSurface.perpDirVec`,
  `PaperLib.Dynamics.Teichmuller.InfiniteSurface.dirFrame`,
  `PaperLib.Dynamics.Teichmuller.InfiniteSurface.rotMatrixSL2`,
  `PaperLib.Dynamics.Teichmuller.InfiniteSurface.upperShearSL2`,
  `PaperLib.Dynamics.Teichmuller.InfiniteSurface.parabolicShearSL2`,
  `PaperLib.Dynamics.Teichmuller.InfiniteSurface.IsParallelDir`.
- `PaperLib.Dynamics.Teichmuller.InfiniteSurface.InfiniteTranslationSurface`,
  `PaperLib.Dynamics.Teichmuller.InfiniteSurface.InfiniteTranslationSurface.singularSet`,
  `PaperLib.Dynamics.Teichmuller.InfiniteSurface.InfiniteTranslationSurface.totalArea`,
  `PaperLib.Dynamics.Teichmuller.InfiniteSurface.InfiniteTranslationSurface.HasFiniteArea`,
  `PaperLib.Dynamics.Teichmuller.InfiniteSurface.InfiniteTranslationSurface.IsStraightInDirection`.
- `PaperLib.Dynamics.Teichmuller.InfiniteSurface.SaddleConnection`,
  `PaperLib.Dynamics.Teichmuller.InfiniteSurface.SaddleConnection.image`,
  `PaperLib.Dynamics.Teichmuller.InfiniteSurface.SaddleConnection.holonomy`.
- `PaperLib.Dynamics.Teichmuller.InfiniteSurface.InfFlatCylinder`,
  `PaperLib.Dynamics.Teichmuller.InfiniteSurface.InfFlatCylinder.openImage`,
  `PaperLib.Dynamics.Teichmuller.InfiniteSurface.InfFlatCylinder.closedSet`,
  `PaperLib.Dynamics.Teichmuller.InfiniteSurface.InfFlatCylinder.area`,
  `PaperLib.Dynamics.Teichmuller.InfiniteSurface.InfFlatCylinder.modulus`,
  `PaperLib.Dynamics.Teichmuller.InfiniteSurface.InfFlatCylinder.invModulus`,
  `PaperLib.Dynamics.Teichmuller.InfiniteSurface.InfFlatCylinder.botSingSet`,
  `PaperLib.Dynamics.Teichmuller.InfiniteSurface.InfFlatCylinder.topSingSet`.
- `PaperLib.Dynamics.Teichmuller.InfiniteSurface.InfCylinderDecomposition`,
  `PaperLib.Dynamics.Teichmuller.InfiniteSurface.IsRigidSpine`,
  `PaperLib.Dynamics.Teichmuller.InfiniteSurface.HasRigidSpineDecomposition`,
  `PaperLib.Dynamics.Teichmuller.InfiniteSurface.rigidSpineHolonomies`.

## Main results

- `PaperLib.Dynamics.Teichmuller.InfiniteSurface.isParabolic_upperShearSL2`,
  `PaperLib.Dynamics.Teichmuller.InfiniteSurface.isParabolic_parabolicShearSL2`.
- `PaperLib.Dynamics.Teichmuller.InfiniteSurface.InfFlatCylinder.openImage_continuousOn`,
  `PaperLib.Dynamics.Teichmuller.InfiniteSurface.InfFlatCylinder.isOpen_openImage`,
  `PaperLib.Dynamics.Teichmuller.InfiniteSurface.InfFlatCylinder.areaMeasure_openImage`,
  `PaperLib.Dynamics.Teichmuller.InfiniteSurface.InfFlatCylinder`
  `.area_eq_modulus_mul_circumference_sq`,
  `PaperLib.Dynamics.Teichmuller.InfiniteSurface.InfFlatCylinder.area_mul_invModulus`,
  `PaperLib.Dynamics.Teichmuller.InfiniteSurface.InfFlatCylinder`
  `.invModulus_eq_circumference_sq_div_area`.
- `PaperLib.Dynamics.Teichmuller.InfiniteSurface.InfCylinderDecomposition.dense_unionOpen`.

## References

- K. Strebel, *Quadratic Differentials*, Ergebnisse der Mathematik und ihrer Grenzgebiete **5**,
  Springer-Verlag, Berlin, 1984, `doi:10.1007/978-3-662-02414-0`.
- Y. Imayoshi and M. Taniguchi, *An Introduction to Teichmüller Spaces*, Springer-Verlag, Tokyo,
  1992, `doi:10.1007/978-4-431-68174-8`.
- P. Hubert and T. A. Schmidt, *Infinitely generated Veech groups*, Duke Math. J. **123** (2004),
  no. 1, 49–69, `doi:10.1215/s0012-7094-04-12312-8`.
- P. Hubert and G. Schmithüsen, *Infinite translation surfaces with infinitely generated Veech
  groups*, J. Mod. Dyn. **4** (2010), no. 4, 715–732, `doi:10.3934/jmd.2010.4.715`.
- K. Frączek and C. Ulcigrai, *Non-ergodic $\mathbb{Z}$-periodic billiards and infinite
  translation surfaces*, Invent. Math. **197** (2014), no. 2, 241–298,
  `doi:10.1007/s00222-013-0482-z`.

## Tags

translation surface, infinite-type translation surface, saddle connection, flat cylinder,
conformal modulus, rigid spine
-/

public section

noncomputable section

universe u v

open Filter MeasureTheory Set Topology
open scoped Matrix MatrixGroups Topology

namespace PaperLib.Dynamics.Teichmuller.InfiniteSurface

/-! ### 1. Planar Direction Frames and $\mathrm{SL}_2(\mathbb{R})$ Shears -/

/-- The unit direction vector $(\cos \theta, \sin \theta) \in \mathbb{R}^2$ at angle $\theta$. -/
def dirVec (θ : ℝ) : Fin 2 → ℝ := ![Real.cos θ, Real.sin θ]

lemma dirVec_def (θ : ℝ) : dirVec θ = ![Real.cos θ, Real.sin θ] := by rfl

@[simp, grind =] lemma dirVec_zero (θ : ℝ) : dirVec θ 0 = Real.cos θ := by rfl

@[simp, grind =] lemma dirVec_one (θ : ℝ) : dirVec θ 1 = Real.sin θ := by rfl

/-- The counterclockwise unit normal vector $(-\sin \theta, \cos \theta) \in \mathbb{R}^2$ to
`dirVec θ`. -/
def perpDirVec (θ : ℝ) : Fin 2 → ℝ := ![-Real.sin θ, Real.cos θ]

lemma perpDirVec_def (θ : ℝ) : perpDirVec θ = ![-Real.sin θ, Real.cos θ] := by rfl

@[simp, grind =] lemma perpDirVec_zero (θ : ℝ) : perpDirVec θ 0 = -Real.sin θ := by rfl

@[simp, grind =] lemma perpDirVec_one (θ : ℝ) : perpDirVec θ 1 = Real.cos θ := by rfl

/-- The unit direction vector `dirVec θ` is never zero. -/
lemma dirVec_ne_zero (θ : ℝ) : dirVec θ ≠ 0 := by
  intro h
  have h0 : Real.cos θ = 0 := congrFun h 0
  have h1 : Real.sin θ = 0 := congrFun h 1
  have hsq := Real.cos_sq_add_sin_sq θ
  rw [h0, h1] at hsq
  norm_num at hsq

/-- The planar coordinate map $(s, t) \mapsto s \cdot e_\theta + t \cdot e_\theta^\perp$ adapted to
direction $\theta$. -/
def dirFrame (θ s t : ℝ) : Fin 2 → ℝ :=
  s • dirVec θ + t • perpDirVec θ

lemma dirFrame_def (θ s t : ℝ) : dirFrame θ s t = s • dirVec θ + t • perpDirVec θ := by rfl

@[simp, grind =] lemma dirFrame_zero (θ s t : ℝ) :
    dirFrame θ s t 0 = s * Real.cos θ - t * Real.sin θ := by
  simp [dirFrame, sub_eq_add_neg]

@[simp, grind =] lemma dirFrame_one (θ s t : ℝ) :
    dirFrame θ s t 1 = s * Real.sin θ + t * Real.cos θ := by
  simp [dirFrame]

@[simp] lemma dirFrame_zero_zero (θ : ℝ) : dirFrame θ 0 0 = 0 := by
  simp [dirFrame]

/-- The $2 \times 2$ rotation matrix $R_\theta \in \mathrm{SL}_2(\mathbb{R})$ sending the standard
basis to `(dirVec θ, perpDirVec θ)`. -/
def rotMatrixSL2 (θ : ℝ) : SL(2, ℝ) :=
  ⟨Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]], by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have h := Real.cos_sq_add_sin_sq θ
    linear_combination h⟩

lemma rotMatrixSL2_coe (θ : ℝ) :
    (rotMatrixSL2 θ : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]] := by rfl

lemma rotMatrixSL2_mulVec_e0 (θ : ℝ) :
    ((rotMatrixSL2 θ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).mulVec ![1, 0] = dirVec θ := by
  ext i; fin_cases i <;>
    simp [rotMatrixSL2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma rotMatrixSL2_mulVec_e1 (θ : ℝ) :
    ((rotMatrixSL2 θ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).mulVec ![0, 1] = perpDirVec θ := by
  ext i; fin_cases i <;>
    simp [rotMatrixSL2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Upper-triangular unipotent shear $\begin{pmatrix} 1 & p \\ 0 & 1 \end{pmatrix} \in
\mathrm{SL}_2(\mathbb{R})$. -/
def upperShearSL2 (p : ℝ) : SL(2, ℝ) :=
  ⟨Matrix.of ![![1, p], ![0, 1]], by simp [Matrix.det_fin_two]⟩

lemma upperShearSL2_coe (p : ℝ) :
    (upperShearSL2 p : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.of ![![1, p], ![0, 1]] := by rfl

/-- Conjugate shear $R_\theta \begin{pmatrix} 1 & p \\ 0 & 1 \end{pmatrix} R_\theta^{-1} \in
\mathrm{SL}_2(\mathbb{R})$ with eigendirection `dirVec θ` and shear parameter `p`. -/
def parabolicShearSL2 (θ p : ℝ) : SL(2, ℝ) :=
  rotMatrixSL2 θ * upperShearSL2 p * (rotMatrixSL2 θ)⁻¹

lemma parabolicShearSL2_def (θ p : ℝ) :
    parabolicShearSL2 θ p = rotMatrixSL2 θ * upperShearSL2 p * (rotMatrixSL2 θ)⁻¹ := by rfl

/-- Any nonzero upper-triangular shear is parabolic in $\mathrm{SL}_2(\mathbb{R})$. -/
theorem isParabolic_upperShearSL2 {p : ℝ} (hp : p ≠ 0) :
    (upperShearSL2 p : Matrix (Fin 2) (Fin 2) ℝ).IsParabolic := by
  rw [Matrix.isParabolic_iff_of_upperTriangular (by simp [upperShearSL2])]
  simp [upperShearSL2, hp]

/-- Any nonzero conjugate shear `parabolicShearSL2 θ p` is parabolic in
$\mathrm{SL}_2(\mathbb{R})$. -/
theorem isParabolic_parabolicShearSL2 (θ : ℝ) {p : ℝ} (hp : p ≠ 0) :
    (parabolicShearSL2 θ p : Matrix (Fin 2) (Fin 2) ℝ).IsParabolic := by
  let rGL : GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.toGL (rotMatrixSL2 θ)
  have hinv : rGL.val⁻¹ = ((rotMatrixSL2 θ)⁻¹ : SL(2, ℝ)).1 := by
    apply Matrix.inv_eq_right_inv
    change (rotMatrixSL2 θ).1 * ((rotMatrixSL2 θ)⁻¹ : SL(2, ℝ)).1 = 1
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one]
  have hr : (parabolicShearSL2 θ p : Matrix (Fin 2) (Fin 2) ℝ) =
      rGL.val * (upperShearSL2 p : Matrix (Fin 2) (Fin 2) ℝ) * rGL.val⁻¹ := by
    rw [parabolicShearSL2_def, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_mul, hinv]
    rfl
  rw [hr, Matrix.isParabolic_conj_iff]
  exact isParabolic_upperShearSL2 hp

/-- Two direction angles are parallel (represent the same unoriented line in $\mathbb{R}^2$) if
their difference is an integer multiple of $\pi$. -/
def IsParallelDir (θ₁ θ₂ : ℝ) : Prop :=
  ∃ k : ℤ, θ₁ - θ₂ = k * Real.pi

lemma isParallelDir_def (θ₁ θ₂ : ℝ) :
    IsParallelDir θ₁ θ₂ = (∃ k : ℤ, θ₁ - θ₂ = k * Real.pi) := by rfl

@[grind =] lemma isParallelDir_iff {θ₁ θ₂ : ℝ} :
    IsParallelDir θ₁ θ₂ ↔ ∃ k : ℤ, θ₁ - θ₂ = k * Real.pi := by exact Iff.rfl

lemma isParallelDir_refl (θ : ℝ) : IsParallelDir θ θ := ⟨0, by simp⟩

lemma isParallelDir_symm {θ₁ θ₂ : ℝ} (h : IsParallelDir θ₁ θ₂) : IsParallelDir θ₂ θ₁ := by
  obtain ⟨k, hk⟩ := h
  exact ⟨-k, by push_cast; linarith⟩

lemma isParallelDir_trans {θ₁ θ₂ θ₃ : ℝ} (h₁₂ : IsParallelDir θ₁ θ₂)
    (h₂₃ : IsParallelDir θ₂ θ₃) : IsParallelDir θ₁ θ₃ := by
  obtain ⟨k₁, hk₁⟩ := h₁₂
  obtain ⟨k₂, hk₂⟩ := h₂₃
  exact ⟨k₁ + k₂, by push_cast; linarith⟩

lemma isParallelDir_iff_sin_sub_eq_zero {θ₁ θ₂ : ℝ} :
    IsParallelDir θ₁ θ₂ ↔ Real.sin (θ₁ - θ₂) = 0 := by
  rw [Real.sin_eq_zero_iff, isParallelDir_iff]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩, fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩⟩

/-- Shifting a direction angle by an integer multiple of $\pi$ multiplies `dirVec θ` by
$(-1)^k$. -/
lemma dirVec_add_int_mul_pi (θ : ℝ) (k : ℤ) :
    dirVec (θ + k * Real.pi) = ((-1 : ℝ) ^ k) • dirVec θ := by
  have hcos : Real.cos (θ + k * Real.pi) = (-1 : ℝ) ^ k * Real.cos θ := by
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have h2m : ((m + m : ℤ) : ℝ) * Real.pi = (m : ℝ) * (2 * Real.pi) := by push_cast; ring
      rw [h2m, Real.cos_add_int_mul_two_pi, Even.neg_one_zpow ⟨m, rfl⟩, one_mul]
    · have h2m : ((2 * m + 1 : ℤ) : ℝ) * Real.pi = (m : ℝ) * (2 * Real.pi) + Real.pi := by
        push_cast; ring
      rw [h2m, ← add_assoc, Real.cos_add_pi, Real.cos_add_int_mul_two_pi,
        Odd.neg_one_zpow ⟨m, rfl⟩, neg_one_mul]
  have hsin : Real.sin (θ + k * Real.pi) = (-1 : ℝ) ^ k * Real.sin θ := by
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have h2m : ((m + m : ℤ) : ℝ) * Real.pi = (m : ℝ) * (2 * Real.pi) := by push_cast; ring
      rw [h2m, Real.sin_add_int_mul_two_pi, Even.neg_one_zpow ⟨m, rfl⟩, one_mul]
    · have h2m : ((2 * m + 1 : ℤ) : ℝ) * Real.pi = (m : ℝ) * (2 * Real.pi) + Real.pi := by
        push_cast; ring
      rw [h2m, ← add_assoc, Real.sin_add_pi, Real.sin_add_int_mul_two_pi,
        Odd.neg_one_zpow ⟨m, rfl⟩, neg_one_mul]
  ext i; fin_cases i
  · simp [hcos]
  · simp [hsin]

/-- Two parallel direction angles have unit direction vectors differing by a sign $\varepsilon \in
\{\pm 1\}$. -/
lemma dirVec_eq_sign_of_isParallelDir {θ₁ θ₂ : ℝ} (h : IsParallelDir θ₁ θ₂) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ dirVec θ₁ = ε • dirVec θ₂ := by
  obtain ⟨k, hk⟩ := h
  have hθ : θ₁ = θ₂ + k * Real.pi := by linarith
  refine ⟨(-1 : ℝ) ^ k, ?_, ?_⟩
  · rcases Int.even_or_odd k with hk_even | hk_odd
    · exact Or.inl hk_even.neg_one_zpow
    · exact Or.inr hk_odd.neg_one_zpow
  · rw [hθ, dirVec_add_int_mul_pi]

/-! ### 2. Infinite-Type Translation Surfaces -/

/-- An **infinite-type translation surface** (possibly of infinite genus and with wild
singularities in its metric completion):
- a Hausdorff topological $2$-manifold `Carrier` with a translation atlas into `Fin 2 → ℝ` whose
  chart transitions are locally translations;
- a complete ambient metric completion `Completion` containing `Carrier` via a dense open
  topological embedding `toCompletion` that is locally an Euclidean isometry on translation charts
  (whose complement `singularSet` consists of the singularities);
- a Borel flat Euclidean area measure `areaMeasure` agreeing with planar Lebesgue measure in
  every translation chart. -/
structure InfiniteTranslationSurface where
  /-- The underlying regular locus (the surface with all singularities removed). -/
  Carrier : Type u
  /-- Topology on the regular locus. -/
  topCarrier : TopologicalSpace Carrier
  /-- Hausdorff separation on the regular locus. -/
  t2Carrier : @T2Space Carrier topCarrier
  /-- Translation atlas of `Carrier` modeled on $\mathbb{R}^2 = \mathrm{Fin}\,2 \to \mathbb{R}$. -/
  atlas : @ChartedSpace (Fin 2 → ℝ) _ Carrier topCarrier
  /-- Every chart transition map is locally a translation $z \mapsto z + c$. -/
  trans_translation : ∀ e₁ ∈ @ChartedSpace.atlas (Fin 2 → ℝ) _ Carrier topCarrier atlas,
    ∀ e₂ ∈ @ChartedSpace.atlas (Fin 2 → ℝ) _ Carrier topCarrier atlas,
    ∀ z ∈ (e₁.symm.trans e₂).source,
      ∃ c : Fin 2 → ℝ, ∀ᶠ w in 𝓝 z, (e₁.symm.trans e₂) w = w + c
  /-- The metric completion $\widehat{X}$ obtained by adjoining all singularities (including wild
  singularities). -/
  Completion : Type u
  /-- Metric space structure on the completion $\widehat{X}$. -/
  metricCompletion : MetricSpace Completion
  /-- Completeness of the metric completion $\widehat{X}$. -/
  completeCompletion : @CompleteSpace Completion metricCompletion.toUniformSpace
  /-- Inclusion $X \hookrightarrow \widehat{X}$ of the regular locus into the completion. -/
  toCompletion : Carrier → Completion
  /-- The inclusion $X \hookrightarrow \widehat{X}$ is a topological embedding. -/
  isEmbedding_toCompletion : @Topology.IsEmbedding Carrier Completion topCarrier
    metricCompletion.toUniformSpace.toTopologicalSpace toCompletion
  /-- The regular locus is open in the completion $\widehat{X}$. -/
  isOpen_range_toCompletion : @IsOpen Completion
    metricCompletion.toUniformSpace.toTopologicalSpace (Set.range toCompletion)
  /-- The regular locus is dense in the completion $\widehat{X}$. -/
  dense_range_toCompletion : @Dense Completion
    metricCompletion.toUniformSpace.toTopologicalSpace (Set.range toCompletion)
  /-- Local Euclidean isometry of `toCompletion` in every translation chart. -/
  local_isometry_toCompletion :
    ∀ e ∈ @ChartedSpace.atlas (Fin 2 → ℝ) _ Carrier topCarrier atlas,
    ∀ x₀ ∈ e.source, ∃ U ∈ @nhds Carrier topCarrier x₀, U ⊆ e.source ∧
      ∀ x ∈ U, ∀ y ∈ U,
        @dist Completion metricCompletion.toPseudoMetricSpace.toDist
          (toCompletion x) (toCompletion y) =
          Real.sqrt ((e x 0 - e y 0) ^ 2 + (e x 1 - e y 1) ^ 2)
  /-- Measurable space on the regular locus. -/
  measCarrier : MeasurableSpace Carrier
  /-- Borel compatibility of the measurable structure with the manifold topology. -/
  borelCarrier : @BorelSpace Carrier topCarrier measCarrier
  /-- Flat Euclidean area measure $\mu_X$ on the regular locus. -/
  areaMeasure : @Measure Carrier measCarrier
  /-- Compatibility of `areaMeasure` with planar Lebesgue measure in every translation chart. -/
  areaMeasure_chart :
    ∀ e ∈ @ChartedSpace.atlas (Fin 2 → ℝ) _ Carrier topCarrier atlas,
    ∀ s : Set Carrier, @MeasurableSet Carrier measCarrier s → s ⊆ e.source →
      areaMeasure s = MeasureTheory.volume (e '' s)

attribute [instance] InfiniteTranslationSurface.topCarrier
attribute [instance] InfiniteTranslationSurface.t2Carrier
attribute [instance] InfiniteTranslationSurface.atlas
attribute [instance] InfiniteTranslationSurface.metricCompletion
attribute [instance] InfiniteTranslationSurface.completeCompletion
attribute [instance] InfiniteTranslationSurface.measCarrier
attribute [instance] InfiniteTranslationSurface.borelCarrier

namespace InfiniteTranslationSurface

/-- The singular locus $\Sigma = \widehat{X} \setminus \mathrm{range}(\mathrm{toCompletion})$
inside the metric completion. -/
def singularSet (X : InfiniteTranslationSurface.{u}) : Set X.Completion :=
  (Set.range X.toCompletion)ᶜ

lemma singularSet_def (X : InfiniteTranslationSurface.{u}) :
    X.singularSet = (Set.range X.toCompletion)ᶜ := by rfl

@[simp, grind =] lemma mem_singularSet_iff (X : InfiniteTranslationSurface.{u})
    (p : X.Completion) :
    p ∈ X.singularSet ↔ p ∉ Set.range X.toCompletion := by exact Iff.rfl

/-- Total flat area $\mu_X(X) \in [0, \infty]$. -/
def totalArea (X : InfiniteTranslationSurface.{u}) : ENNReal :=
  X.areaMeasure Set.univ

lemma totalArea_def (X : InfiniteTranslationSurface.{u}) :
    X.totalArea = X.areaMeasure Set.univ := by rfl

/-- Predicate that an infinite-type translation surface has finite total flat area. -/
def HasFiniteArea (X : InfiniteTranslationSurface.{u}) : Prop :=
  X.totalArea < ⊤

lemma hasFiniteArea_def (X : InfiniteTranslationSurface.{u}) :
    X.HasFiniteArea = (X.totalArea < ⊤) := by rfl

@[simp, grind =] lemma hasFiniteArea_iff (X : InfiniteTranslationSurface.{u}) :
    X.HasFiniteArea ↔ X.totalArea < ⊤ := by exact Iff.rfl

/-- A curve $\gamma : I \to X$ is a **straight segment in direction `v : Fin 2 → ℝ`** on a subset
`I : Set ℝ` if near every $t_0 \in I$, in the translation chart at $\gamma(t_0)$, $\gamma(t)$
moves as $\mathrm{chart}(\gamma(t_0)) + (t - t_0) \cdot v$. -/
def IsStraightInDirection (X : InfiniteTranslationSurface.{u}) (I : Set ℝ) (v : Fin 2 → ℝ)
    (γ : ℝ → X.Carrier) : Prop :=
  ∀ t₀ ∈ I, ∀ᶠ t in 𝓝[I] t₀,
    γ t ∈ (chartAt (Fin 2 → ℝ) (γ t₀)).source ∧
    chartAt (Fin 2 → ℝ) (γ t₀) (γ t) =
      chartAt (Fin 2 → ℝ) (γ t₀) (γ t₀) + (t - t₀) • v

lemma isStraightInDirection_def (X : InfiniteTranslationSurface.{u}) (I : Set ℝ) (v : Fin 2 → ℝ)
    (γ : ℝ → X.Carrier) :
    X.IsStraightInDirection I v γ =
      ∀ t₀ ∈ I, ∀ᶠ t in 𝓝[I] t₀,
        γ t ∈ (chartAt (Fin 2 → ℝ) (γ t₀)).source ∧
        chartAt (Fin 2 → ℝ) (γ t₀) (γ t) =
          chartAt (Fin 2 → ℝ) (γ t₀) (γ t₀) + (t - t₀) • v := by rfl

end InfiniteTranslationSurface

/-! ### 3. Saddle Connections, Flat Cylinders, Cylinder Decompositions, and Rigid Spines -/

/-- A **saddle connection** on an infinite-type translation surface `X`: an open unit-speed
straight-line segment $\sigma : (0, L) \to X$ in direction $\theta$ of length $L > 0$ whose
continuous extension $\widehat{\sigma} : [0, L] \to \widehat{X}$ has both endpoints in the singular
locus $\Sigma = \widehat{X} \setminus X$. -/
structure SaddleConnection (X : InfiniteTranslationSurface.{u}) where
  /-- Euclidean length $L > 0$ of the saddle connection. -/
  length : ℝ
  /-- Positivity of the length. -/
  length_pos : 0 < length
  /-- Direction angle $\theta \in \mathbb{R}$ of the saddle connection. -/
  angle : ℝ
  /-- Parametrization on the open interval $(0, L) \to X$. -/
  toFun : ℝ → X.Carrier
  /-- Unit-speed straight-line trajectory in direction `dirVec angle` on $(0, L)$. -/
  straight : X.IsStraightInDirection (Set.Ioo 0 length) (dirVec angle) toFun
  /-- Continuous extension $\widehat{\sigma} : [0, L] \to \widehat{X}$ to the metric completion. -/
  extFun : ℝ → X.Completion
  /-- Continuity of $\widehat{\sigma}$ on $[0, L]$. -/
  continuousOn_ext : ContinuousOn extFun (Set.Icc 0 length)
  /-- Agreement of $\widehat{\sigma}$ with `toCompletion ∘ toFun` on $(0, L)$. -/
  ext_eq_on_Ioo : ∀ t ∈ Set.Ioo 0 length, extFun t = X.toCompletion (toFun t)
  /-- The initial endpoint lies in the singular locus $\Sigma$. -/
  start_singular : extFun 0 ∈ X.singularSet
  /-- The terminal endpoint lies in the singular locus $\Sigma$. -/
  end_singular : extFun length ∈ X.singularSet

namespace SaddleConnection

/-- Open image $\sigma((0, L)) \subseteq X$ of a saddle connection on the regular locus. -/
def image {X : InfiniteTranslationSurface.{u}} (σ : SaddleConnection X) : Set X.Carrier :=
  σ.toFun '' Set.Ioo 0 σ.length

lemma image_def {X : InfiniteTranslationSurface.{u}} (σ : SaddleConnection X) :
    σ.image = σ.toFun '' Set.Ioo 0 σ.length := by rfl

@[grind =] lemma mem_image_iff {X : InfiniteTranslationSurface.{u}} (σ : SaddleConnection X)
    {x : X.Carrier} :
    x ∈ σ.image ↔ ∃ t ∈ Set.Ioo 0 σ.length, σ.toFun t = x := by exact Iff.rfl

/-- Developed holonomy vector $\mathrm{hol}(\sigma) = L \cdot (\cos \theta, \sin \theta) \in
\mathbb{R}^2 \setminus \{0\}$ of a saddle connection. -/
def holonomy {X : InfiniteTranslationSurface.{u}} (σ : SaddleConnection X) : Fin 2 → ℝ :=
  σ.length • dirVec σ.angle

lemma holonomy_def {X : InfiniteTranslationSurface.{u}} (σ : SaddleConnection X) :
    σ.holonomy = σ.length • dirVec σ.angle := by rfl

lemma holonomy_ne_zero {X : InfiniteTranslationSurface.{u}} (σ : SaddleConnection X) :
    σ.holonomy ≠ 0 :=
  smul_ne_zero σ.length_pos.ne' (dirVec_ne_zero σ.angle)

end SaddleConnection

/-- A **flat cylinder** on an infinite-type translation surface `X`:
a closed subset `closedSet = closure openImage ⊆ X` whose open core is the isometric translation
image of $(\mathbb{R}/c\mathbb{Z}) \times (0, w)$ in direction $\theta$ ($c, w > 0$), extending
continuously and periodically to $\mathbb{R} \times [0, w] \to \widehat{X}$ with singularities on
both boundary components, having derived flat area $c \cdot w$, standard conformal modulus $w / c$,
and inverse modulus $c / w$. -/
structure InfFlatCylinder (X : InfiniteTranslationSurface.{u}) where
  /-- Circumference $c > 0$ (length of a closed waist curve). -/
  circumference : ℝ
  /-- Positivity of the circumference. -/
  circumference_pos : 0 < circumference
  /-- Width $w > 0$ (transverse Euclidean distance between the boundary components). -/
  width : ℝ
  /-- Positivity of the width. -/
  width_pos : 0 < width
  /-- Direction angle $\theta \in \mathbb{R}$ of the closed waist curves. -/
  angle : ℝ
  /-- Universal-cover parametrization $\mathbb{R} \times (0, w) \to X$ of the open core. -/
  toFun : ℝ × ℝ → X.Carrier
  /-- Periodicity $s \mapsto s + c$ along waist curves. -/
  periodic : ∀ s t, t ∈ Set.Ioo 0 width → toFun (s + circumference, t) = toFun (s, t)
  /-- Injectivity on the fundamental open rectangle $[0, c) \times (0, w)$. -/
  injOn_strip : Set.InjOn toFun (Set.Ico 0 circumference ×ˢ Set.Ioo 0 width)
  /-- Local translation-chart isometry in the rotated frame `(dirVec angle, perpDirVec angle)`. -/
  local_translation : ∀ s₀ t₀, t₀ ∈ Set.Ioo 0 width →
    ∀ᶠ p in 𝓝 (s₀, t₀),
      toFun p ∈ (chartAt (Fin 2 → ℝ) (toFun (s₀, t₀))).source ∧
      chartAt (Fin 2 → ℝ) (toFun (s₀, t₀)) (toFun p) =
        chartAt (Fin 2 → ℝ) (toFun (s₀, t₀)) (toFun (s₀, t₀)) +
          dirFrame angle (p.1 - s₀) (p.2 - t₀)
  /-- Continuous extension $\widehat{C} : \mathbb{R} \times [0, w] \to \widehat{X}$ to the metric
  completion. -/
  extFun : ℝ × ℝ → X.Completion
  /-- Continuity of $\widehat{C}$ on $\mathbb{R} \times [0, w]$. -/
  continuousOn_ext : ContinuousOn extFun (Set.univ ×ˢ Set.Icc 0 width)
  /-- Agreement of $\widehat{C}$ with `toCompletion ∘ toFun` on the open strip. -/
  ext_eq_on_open : ∀ s t, t ∈ Set.Ioo 0 width → extFun (s, t) = X.toCompletion (toFun (s, t))
  /-- Periodicity of $\widehat{C}$ on $\mathbb{R} \times [0, w]$. -/
  ext_periodic : ∀ s t, t ∈ Set.Icc 0 width → extFun (s + circumference, t) = extFun (s, t)
  /-- The bottom boundary $t = 0$ contains at least one singularity in $[0, c)$. -/
  bot_singular : ∃ s ∈ Set.Ico 0 circumference, extFun (s, 0) ∈ X.singularSet
  /-- The top boundary $t = w$ contains at least one singularity in $[0, c)$. -/
  top_singular : ∃ s ∈ Set.Ico 0 circumference, extFun (s, width) ∈ X.singularSet

namespace InfFlatCylinder

/-- The open core $(\mathbb{R}/c\mathbb{Z}) \times (0, w)$ embedded in $X$. -/
def openImage {X : InfiniteTranslationSurface.{u}} (C : InfFlatCylinder X) : Set X.Carrier :=
  C.toFun '' (Set.univ ×ˢ Set.Ioo 0 C.width)

lemma openImage_def {X : InfiniteTranslationSurface.{u}} (C : InfFlatCylinder X) :
    C.openImage = C.toFun '' (Set.univ ×ˢ Set.Ioo 0 C.width) := by rfl

@[grind =] lemma mem_openImage_iff {X : InfiniteTranslationSurface.{u}}
    (C : InfFlatCylinder X) {x : X.Carrier} :
    x ∈ C.openImage ↔ ∃ s t, t ∈ Set.Ioo 0 C.width ∧ C.toFun (s, t) = x := by
  simp [openImage_def]

/-- The closed cylinder $\overline{\mathrm{openImage}(C)} \subseteq X$ inside the regular locus. -/
def closedSet {X : InfiniteTranslationSurface.{u}} (C : InfFlatCylinder X) : Set X.Carrier :=
  closure C.openImage

lemma closedSet_def {X : InfiniteTranslationSurface.{u}} (C : InfFlatCylinder X) :
    C.closedSet = closure C.openImage := by rfl

lemma isClosed_closedSet {X : InfiniteTranslationSurface.{u}} (C : InfFlatCylinder X) :
    IsClosed C.closedSet := by
  rw [C.closedSet_def]
  exact isClosed_closure

/-- Flat Euclidean area $c \cdot w$ of the cylinder. -/
def area {X : InfiniteTranslationSurface.{u}} (C : InfFlatCylinder X) : ℝ :=
  C.circumference * C.width

lemma area_def {X : InfiniteTranslationSurface.{u}} (C : InfFlatCylinder X) :
    C.area = C.circumference * C.width := by rfl

lemma area_pos {X : InfiniteTranslationSurface.{u}} (C : InfFlatCylinder X) : 0 < C.area :=
  mul_pos C.circumference_pos C.width_pos

/-- Standard conformal modulus $m(C) = w / c > 0$ of the cylinder. -/
def modulus {X : InfiniteTranslationSurface.{u}} (C : InfFlatCylinder X) : ℝ :=
  C.width / C.circumference

lemma modulus_def {X : InfiniteTranslationSurface.{u}} (C : InfFlatCylinder X) :
    C.modulus = C.width / C.circumference := by rfl

lemma modulus_pos {X : InfiniteTranslationSurface.{u}} (C : InfFlatCylinder X) : 0 < C.modulus :=
  div_pos C.width_pos C.circumference_pos

/-- The area equals the standard conformal modulus times the squared circumference. -/
theorem area_eq_modulus_mul_circumference_sq {X : InfiniteTranslationSurface.{u}}
    (C : InfFlatCylinder X) :
    C.area = C.modulus * C.circumference ^ 2 := by
  rw [area_def, modulus_def]
  have hc : C.circumference ≠ 0 := C.circumference_pos.ne'
  field_simp

/-- Inverse conformal modulus $m^{-1}(C) = c / w > 0$ (circumference-over-width ratio) of the
cylinder. -/
def invModulus {X : InfiniteTranslationSurface.{u}} (C : InfFlatCylinder X) : ℝ :=
  C.circumference / C.width

lemma invModulus_def {X : InfiniteTranslationSurface.{u}} (C : InfFlatCylinder X) :
    C.invModulus = C.circumference / C.width := by rfl

lemma invModulus_pos {X : InfiniteTranslationSurface.{u}} (C : InfFlatCylinder X) :
    0 < C.invModulus :=
  div_pos C.circumference_pos C.width_pos

/-- The inverse modulus is the reciprocal of the conformal modulus. -/
theorem invModulus_eq_inv_modulus {X : InfiniteTranslationSurface.{u}}
    (C : InfFlatCylinder X) :
    C.invModulus = C.modulus⁻¹ := by
  rw [C.invModulus_def, C.modulus_def, inv_div]

/-- The product of the conformal modulus and inverse modulus equals $1$. -/
theorem modulus_mul_invModulus {X : InfiniteTranslationSurface.{u}}
    (C : InfFlatCylinder X) :
    C.modulus * C.invModulus = 1 := by
  rw [modulus_def, invModulus_def]
  have hc : C.circumference ≠ 0 := C.circumference_pos.ne'
  have hw : C.width ≠ 0 := C.width_pos.ne'
  field_simp

/-- The product of area and inverse modulus equals the squared circumference. -/
theorem area_mul_invModulus {X : InfiniteTranslationSurface.{u}} (C : InfFlatCylinder X) :
    C.area * C.invModulus = C.circumference ^ 2 := by
  rw [area_def, invModulus_def]
  have hw : C.width ≠ 0 := C.width_pos.ne'
  field_simp

/-- The inverse modulus equals $c^2 / \mathrm{area}(C)$. -/
theorem invModulus_eq_circumference_sq_div_area {X : InfiniteTranslationSurface.{u}}
    (C : InfFlatCylinder X) :
    C.invModulus = C.circumference ^ 2 / C.area := by
  rw [area_def, invModulus_def]
  have hc : C.circumference ≠ 0 := C.circumference_pos.ne'
  have hw : C.width ≠ 0 := C.width_pos.ne'
  field_simp

/-- Singular parameters on the bottom boundary $[0, c) \times \{0\}$ of `C`. -/
def botSingSet {X : InfiniteTranslationSurface.{u}} (C : InfFlatCylinder X) : Set ℝ :=
  { s ∈ Set.Ico 0 C.circumference | C.extFun (s, 0) ∈ X.singularSet }

lemma botSingSet_def {X : InfiniteTranslationSurface.{u}} (C : InfFlatCylinder X) :
    C.botSingSet = { s ∈ Set.Ico 0 C.circumference | C.extFun (s, 0) ∈ X.singularSet } := by rfl

@[grind =] lemma mem_botSingSet_iff {X : InfiniteTranslationSurface.{u}}
    (C : InfFlatCylinder X) {s : ℝ} :
    s ∈ C.botSingSet ↔ s ∈ Set.Ico 0 C.circumference ∧ C.extFun (s, 0) ∈ X.singularSet :=
  by exact Iff.rfl

lemma botSingSet_nonempty {X : InfiniteTranslationSurface.{u}} (C : InfFlatCylinder X) :
    C.botSingSet.Nonempty := C.bot_singular

/-- Singular parameters on the top boundary $[0, c) \times \{w\}$ of `C`. -/
def topSingSet {X : InfiniteTranslationSurface.{u}} (C : InfFlatCylinder X) : Set ℝ :=
  { s ∈ Set.Ico 0 C.circumference | C.extFun (s, C.width) ∈ X.singularSet }

lemma topSingSet_def {X : InfiniteTranslationSurface.{u}} (C : InfFlatCylinder X) :
    C.topSingSet = { s ∈ Set.Ico 0 C.circumference | C.extFun (s, C.width) ∈ X.singularSet } :=
  by rfl

@[grind =] lemma mem_topSingSet_iff {X : InfiniteTranslationSurface.{u}}
    (C : InfFlatCylinder X) {s : ℝ} :
    s ∈ C.topSingSet ↔ s ∈ Set.Ico 0 C.circumference ∧ C.extFun (s, C.width) ∈ X.singularSet :=
  by exact Iff.rfl

lemma topSingSet_nonempty {X : InfiniteTranslationSurface.{u}} (C : InfFlatCylinder X) :
    C.topSingSet.Nonempty := C.top_singular

/-- Integer-periodicity of `C.toFun` on the open strip. -/
lemma periodic_zsmul {X : InfiniteTranslationSurface.{u}} (C : InfFlatCylinder X)
    (k : ℤ) (s t : ℝ) (ht : t ∈ Set.Ioo 0 C.width) :
    C.toFun (s + (k : ℝ) * C.circumference, t) = C.toFun (s, t) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [Int.cast_add, Int.cast_natCast, Int.cast_one,
      show s + ((n : ℝ) + 1) * C.circumference =
        (s + (n : ℝ) * C.circumference) + C.circumference by ring, C.periodic _ t ht]
    simpa only [Int.cast_natCast] using ih
  | pred n ih =>
    have hstep := C.periodic (s + (-(n : ℝ) - 1) * C.circumference) t ht
    rw [show s + (-(n : ℝ) - 1) * C.circumference + C.circumference =
      s + (-(n : ℝ)) * C.circumference by ring] at hstep
    rw [Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_one]
    exact hstep.symm.trans (by simpa only [Int.cast_neg, Int.cast_natCast] using ih)

/-- Integer-periodicity of the completion extension `C.extFun` on the closed strip. -/
lemma ext_periodic_zsmul {X : InfiniteTranslationSurface.{u}} (C : InfFlatCylinder X)
    (k : ℤ) (s t : ℝ) (ht : t ∈ Set.Icc 0 C.width) :
    C.extFun (s + (k : ℝ) * C.circumference, t) = C.extFun (s, t) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [Int.cast_add, Int.cast_natCast, Int.cast_one,
      show s + ((n : ℝ) + 1) * C.circumference =
        (s + (n : ℝ) * C.circumference) + C.circumference by ring, C.ext_periodic _ t ht]
    simpa only [Int.cast_natCast] using ih
  | pred n ih =>
    have hstep := C.ext_periodic (s + (-(n : ℝ) - 1) * C.circumference) t ht
    rw [show s + (-(n : ℝ) - 1) * C.circumference + C.circumference =
      s + (-(n : ℝ)) * C.circumference by ring] at hstep
    rw [Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_one]
    exact hstep.symm.trans (by simpa only [Int.cast_neg, Int.cast_natCast] using ih)

/-- Continuity of a flat cylinder parametrization on its open strip. -/
theorem openImage_continuousOn {X : InfiniteTranslationSurface.{u}} (C : InfFlatCylinder X) :
    ContinuousOn C.toFun (Set.univ ×ˢ Set.Ioo 0 C.width) := by
  intro ⟨s₀, t₀⟩ ⟨_, ht₀⟩
  have hloc := C.local_translation s₀ t₀ ht₀
  set e := chartAt (Fin 2 → ℝ) (C.toFun (s₀, t₀))
  have hcont_rhs : ContinuousAt (fun p : ℝ × ℝ ↦
      e (C.toFun (s₀, t₀)) + dirFrame C.angle (p.1 - s₀) (p.2 - t₀)) (s₀, t₀) :=
    (continuous_const.add (((continuous_fst.sub continuous_const).smul continuous_const).add
      ((continuous_snd.sub continuous_const).smul continuous_const))).continuousAt
  have hmem_tgt : e (C.toFun (s₀, t₀)) + dirFrame C.angle (s₀ - s₀) (t₀ - t₀) ∈ e.target := by
    have h0 : dirFrame C.angle (s₀ - s₀) (t₀ - t₀) = 0 := by simp [dirFrame]
    rw [h0, add_zero]
    exact e.map_source (mem_chart_source _ _)
  have hcont_symm : ContinuousAt (fun p : ℝ × ℝ ↦
      e.symm (e (C.toFun (s₀, t₀)) + dirFrame C.angle (p.1 - s₀) (p.2 - t₀))) (s₀, t₀) :=
    ContinuousAt.comp (e.continuousAt_symm hmem_tgt) hcont_rhs
  have hev : (fun p : ℝ × ℝ ↦
      e.symm (e (C.toFun (s₀, t₀)) + dirFrame C.angle (p.1 - s₀) (p.2 - t₀))) =ᶠ[𝓝 (s₀, t₀)]
      C.toFun := by
    filter_upwards [hloc] with p ⟨hp_src, hp_eq⟩
    change e.symm (e (C.toFun (s₀, t₀)) + dirFrame C.angle (p.1 - s₀) (p.2 - t₀)) = C.toFun p
    rw [← hp_eq]
    exact e.left_inv hp_src
  exact (hcont_symm.congr hev).continuousWithinAt

/-- The open core `C.openImage` of a flat cylinder is open in `X.Carrier`. -/
theorem isOpen_openImage {X : InfiniteTranslationSurface.{u}} (C : InfFlatCylinder X) :
    IsOpen C.openImage := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨⟨s₀, t₀⟩, ⟨_, ht₀⟩, rfl⟩
  have hloc := C.local_translation s₀ t₀ ht₀
  set e := chartAt (Fin 2 → ℝ) (C.toFun (s₀, t₀))
  have hopen_ioo : Set.univ ×ˢ Set.Ioo 0 C.width ∈ 𝓝 (s₀, t₀) :=
    (isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, ht₀⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hloc hopen_ioo)
  let invFrame : (Fin 2 → ℝ) → ℝ × ℝ := fun v ↦
    (v 0 * Real.cos C.angle + v 1 * Real.sin C.angle,
     -v 0 * Real.sin C.angle + v 1 * Real.cos C.angle)
  have hframe_inv : ∀ v : Fin 2 → ℝ,
      dirFrame C.angle (invFrame v).1 (invFrame v).2 = v := fun v ↦ by
    have hcs := Real.cos_sq_add_sin_sq C.angle
    ext i; fin_cases i
    · change dirFrame C.angle (invFrame v).1 (invFrame v).2 0 = v 0
      rw [dirFrame_zero]; dsimp only [invFrame]; linear_combination (v 0) * hcs
    · change dirFrame C.angle (invFrame v).1 (invFrame v).2 1 = v 1
      rw [dirFrame_one]; dsimp only [invFrame]; linear_combination (v 1) * hcs
  let g : X.Carrier → ℝ × ℝ := fun y ↦
    let d := invFrame (e y - e (C.toFun (s₀, t₀)))
    (s₀ + d.1, t₀ + d.2)
  have hg_cont : ContinuousAt g (C.toFun (s₀, t₀)) := by
    have h_e : ContinuousAt e (C.toFun (s₀, t₀)) := e.continuousAt (mem_chart_source _ _)
    have h_inv : Continuous invFrame := by
      refine Continuous.prodMk ?_ ?_
      · exact ((continuous_apply 0).mul continuous_const).add
          ((continuous_apply 1).mul continuous_const)
      · exact (((continuous_apply 0).neg).mul continuous_const).add
          ((continuous_apply 1).mul continuous_const)
    have h_d : ContinuousAt (fun y ↦ invFrame (e y - e (C.toFun (s₀, t₀))))
        (C.toFun (s₀, t₀)) := h_inv.continuousAt.comp (h_e.sub continuousAt_const)
    exact (continuousAt_const.add (continuous_fst.continuousAt.comp h_d)).prodMk
      (continuousAt_const.add (continuous_snd.continuousAt.comp h_d))
  have hg_val : g (C.toFun (s₀, t₀)) = (s₀, t₀) := by simp [g, invFrame]
  have hmem_nhds : e.source ∩ g ⁻¹' Metric.ball (s₀, t₀) ε ∈ 𝓝 (C.toFun (s₀, t₀)) :=
    Filter.inter_mem (e.open_source.mem_nhds (mem_chart_source _ _))
      (hg_cont.preimage_mem_nhds (by rw [hg_val]; exact Metric.ball_mem_nhds _ hε))
  refine Filter.mem_of_superset hmem_nhds fun y ⟨hy_src, hy_ball⟩ ↦ ?_
  have hgb := hball hy_ball
  have hmap : e (C.toFun (g y)) = e y := by
    rw [hgb.1.2]
    have hsub1 : (g y).1 - s₀ = (invFrame (e y - e (C.toFun (s₀, t₀)))).1 := by simp [g]
    have hsub2 : (g y).2 - t₀ = (invFrame (e y - e (C.toFun (s₀, t₀)))).2 := by simp [g]
    rw [hsub1, hsub2, hframe_inv]
    abel
  have hy_eq : C.toFun (g y) = y := e.injOn hgb.1.1 hy_src hmap
  exact ⟨g y, hgb.2, hy_eq⟩

lemma measurableSet_openImage {X : InfiniteTranslationSurface.{u}} (C : InfFlatCylinder X) :
    MeasurableSet C.openImage :=
  C.isOpen_openImage.measurableSet

private lemma measurableSet_inter_preimage_chart {X : InfiniteTranslationSurface.{u}}
    (e : OpenPartialHomeomorph X.Carrier (Fin 2 → ℝ)) {A : Set (Fin 2 → ℝ)}
    (hA : MeasurableSet A) :
    MeasurableSet (e.source ∩ e ⁻¹' A) := by
  have hsub_emb : MeasurableEmbedding (Subtype.val : e.source → X.Carrier) :=
    e.open_source.isOpenEmbedding_subtypeVal.measurableEmbedding
  have hcont : Continuous (e.source.domRestrict e) :=
    continuousOn_iff_continuous_domRestrict.mp e.continuousOn
  have hpre : MeasurableSet ((e.source.domRestrict e) ⁻¹' A) := hA.preimage hcont.measurable
  have himg : Subtype.val '' ((e.source.domRestrict e) ⁻¹' A) = e.source ∩ e ⁻¹' A := by
    ext x
    constructor
    · rintro ⟨⟨y, hy⟩, hyA, rfl⟩
      exact ⟨hy, hyA⟩
    · rintro ⟨hx, hxA⟩
      exact ⟨⟨x, hx⟩, hxA, rfl⟩
  rw [← himg]
  exact hsub_emb.measurableSet_image.mpr hpre

private def rotMeasEquiv (θ : ℝ) : (Fin 2 → ℝ) ≃ᵐ (Fin 2 → ℝ) where
  toFun := Matrix.toLin' (rotMatrixSL2 θ : Matrix (Fin 2) (Fin 2) ℝ)
  invFun := Matrix.toLin' (((rotMatrixSL2 θ)⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)
  left_inv x := by
    rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, ← Matrix.SpecialLinearGroup.coe_mul,
      inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.toLin'_one, LinearMap.id_apply]
  right_inv x := by
    rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, ← Matrix.SpecialLinearGroup.coe_mul,
      mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.toLin'_one, LinearMap.id_apply]
  measurable_toFun :=
    (Matrix.toLin'
      (rotMatrixSL2 θ : Matrix (Fin 2) (Fin 2) ℝ)).continuous_of_finiteDimensional.measurable
  measurable_invFun :=
    (Matrix.toLin'
      (((rotMatrixSL2 θ)⁻¹ : SL(2, ℝ)) :
        Matrix (Fin 2) (Fin 2) ℝ)).continuous_of_finiteDimensional.measurable

private lemma rotMeasEquiv_finTwoArrow_symm (θ : ℝ) (p : ℝ × ℝ) :
    rotMeasEquiv θ ((MeasurableEquiv.finTwoArrow (α := ℝ)).symm p) = dirFrame θ p.1 p.2 := by
  change Matrix.toLin' (rotMatrixSL2 θ : Matrix (Fin 2) (Fin 2) ℝ)
    ((MeasurableEquiv.finTwoArrow (α := ℝ)).symm p) = dirFrame θ p.1 p.2
  ext i
  fin_cases i
  · simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, rotMatrixSL2_coe,
      dirFrame_zero, sub_eq_add_neg, mul_comm]
  · simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, rotMatrixSL2_coe,
      dirFrame_one, mul_comm]

/-- The flat area measure of the open core `C.openImage` equals `ENNReal.ofReal C.area`. -/
theorem areaMeasure_openImage {X : InfiniteTranslationSurface.{u}} (C : InfFlatCylinder X) :
    X.areaMeasure C.openImage = ENNReal.ofReal C.area := by
  let R : Set (ℝ × ℝ) := Set.Ico 0 C.circumference ×ˢ Set.Ioo 0 C.width
  have hopen_eq : C.openImage = C.toFun '' R := by
    apply Set.Subset.antisymm
    · rintro x ⟨⟨s, t⟩, ⟨_, ht⟩, rfl⟩
      let k : ℤ := ⌊s / C.circumference⌋
      let s' : ℝ := s - (k : ℝ) * C.circumference
      have hc : 0 < C.circumference := C.circumference_pos
      have hs'_nonneg : 0 ≤ s' := by
        have hk : (k : ℝ) ≤ s / C.circumference := Int.floor_le (s / C.circumference)
        have hmul : (k : ℝ) * C.circumference ≤ s := (le_div_iff₀ hc).mp hk
        linarith [show s' = s - (k : ℝ) * C.circumference from rfl]
      have hs'_lt : s' < C.circumference := by
        have hk : s / C.circumference < (k : ℝ) + 1 := Int.lt_floor_add_one (s / C.circumference)
        have hmul : s < ((k : ℝ) + 1) * C.circumference := (div_lt_iff₀ hc).mp hk
        linarith [show s' = s - (k : ℝ) * C.circumference from rfl]
      refine ⟨(s', t), ⟨⟨hs'_nonneg, hs'_lt⟩, ht⟩, ?_⟩
      have hper := C.periodic_zsmul k s' t ht
      have hs_eq : s' + (k : ℝ) * C.circumference = s := sub_add_cancel s _
      simpa only [hs_eq] using hper.symm
    · exact Set.image_mono (Set.prod_mono (Set.subset_univ _) le_rfl)
  have hR_meas : MeasurableSet R := measurableSet_Ico.prod measurableSet_Ioo
  have hR_ne : R.Nonempty :=
    ⟨(0, C.width / 2), ⟨le_rfl, C.circumference_pos⟩,
      ⟨half_pos C.width_pos, half_lt_self C.width_pos⟩⟩
  let W : R → Set (ℝ × ℝ) := fun p₀ ↦
    Classical.choose (mem_nhds_iff.mp (C.local_translation p₀.1.1 p₀.1.2 p₀.2.2))
  have hW_spec : ∀ p₀ : R,
      W p₀ ⊆ {p : ℝ × ℝ | C.toFun p ∈ (chartAt (Fin 2 → ℝ) (C.toFun p₀.1)).source ∧
        chartAt (Fin 2 → ℝ) (C.toFun p₀.1) (C.toFun p) =
          chartAt (Fin 2 → ℝ) (C.toFun p₀.1) (C.toFun p₀.1) +
            dirFrame C.angle (p.1 - p₀.1.1) (p.2 - p₀.1.2)} ∧
      IsOpen (W p₀) ∧ p₀.1 ∈ W p₀ := fun p₀ ↦
    Classical.choose_spec (mem_nhds_iff.mp (C.local_translation p₀.1.1 p₀.1.2 p₀.2.2))
  obtain ⟨T, hT_count, hT_eq⟩ :=
    TopologicalSpace.isOpen_iUnion_countable W fun p₀ ↦ (hW_spec p₀).2.1
  have hT_ne : T.Nonempty := by
    obtain ⟨p₀, hp₀⟩ := hR_ne
    have hp₀_mem : p₀ ∈ ⋃ q : R, W q := Set.mem_iUnion.mpr ⟨⟨p₀, hp₀⟩, (hW_spec ⟨p₀, hp₀⟩).2.2⟩
    rw [← hT_eq] at hp₀_mem
    obtain ⟨q, hqT, _⟩ := Set.mem_iUnion₂.mp hp₀_mem
    exact ⟨q, hqT⟩
  obtain ⟨q, hq_range⟩ := hT_count.exists_eq_range hT_ne
  let V : ℕ → Set (ℝ × ℝ) := fun n ↦ W (q n)
  have hR_cover : R ⊆ ⋃ n, V n := by
    intro p hp
    have hp_mem : p ∈ ⋃ r : R, W r := Set.mem_iUnion.mpr ⟨⟨p, hp⟩, (hW_spec ⟨p, hp⟩).2.2⟩
    rw [← hT_eq, hq_range] at hp_mem
    obtain ⟨r, ⟨n, rfl⟩, hpr⟩ := Set.mem_iUnion₂.mp hp_mem
    exact Set.mem_iUnion.mpr ⟨n, hpr⟩
  let S : ℕ → Set (ℝ × ℝ) := fun n ↦ R ∩ disjointed V n
  have hS_sub_R : ∀ n, S n ⊆ R := fun _ ↦ Set.inter_subset_left
  have hS_sub_V : ∀ n, S n ⊆ V n := fun n ↦ Set.inter_subset_right.trans (disjointed_subset V n)
  have hS_meas : ∀ n, MeasurableSet (S n) := fun n ↦
    hR_meas.inter (MeasurableSet.disjointed (fun m ↦ (hW_spec (q m)).2.1.measurableSet) n)
  have hS_disj : Pairwise (Function.onFun Disjoint S) := by
    intro m n hmn
    exact (disjoint_disjointed V hmn).mono Set.inter_subset_right Set.inter_subset_right
  have hS_union : ⋃ n, S n = R := by
    rw [← Set.inter_iUnion, iUnion_disjointed, Set.inter_eq_left.mpr hR_cover]
  have hImg_union : C.openImage = ⋃ n, C.toFun '' S n := by
    rw [hopen_eq, ← hS_union, Set.image_iUnion]
  have hImg_disj : Pairwise (Function.onFun Disjoint fun n ↦ C.toFun '' S n) := by
    intro m n hmn
    rw [Function.onFun, Set.disjoint_left]
    rintro x ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩
    have hab : a = b := C.injOn_strip (hS_sub_R m ha) (hS_sub_R n hb) hba.symm
    exact (hS_disj hmn).le_bot ⟨ha, hab ▸ hb⟩
  have h_step : ∀ n, MeasurableSet (C.toFun '' S n) ∧
      X.areaMeasure (C.toFun '' S n) = MeasureTheory.volume (S n) := by
    intro n
    set p₀ := (q n).1
    set e := chartAt (Fin 2 → ℝ) (C.toFun p₀)
    have he_atlas : e ∈ ChartedSpace.atlas (H := Fin 2 → ℝ) (M := X.Carrier) :=
      chart_mem_atlas _ _
    let φ : (ℝ × ℝ) ≃ᵐ (Fin 2 → ℝ) := (MeasurableEquiv.finTwoArrow (α := ℝ)).symm
    let c : Fin 2 → ℝ := e (C.toFun p₀) - dirFrame C.angle p₀.1 p₀.2
    have h_aff : ∀ p : ℝ × ℝ,
        e (C.toFun p₀) + dirFrame C.angle (p.1 - p₀.1) (p.2 - p₀.2) =
          c + rotMeasEquiv C.angle (φ p) := by
      intro p
      rw [rotMeasEquiv_finTwoArrow_symm]
      ext i
      simp only [Pi.add_apply, Pi.sub_apply, c, dirFrame_def, Pi.smul_apply, smul_eq_mul]
      ring
    let A₁ : Set (Fin 2 → ℝ) := φ '' S n
    let A₂ : Set (Fin 2 → ℝ) := rotMeasEquiv C.angle '' A₁
    let A₃ : Set (Fin 2 → ℝ) := (fun v : Fin 2 → ℝ ↦ (-c) + v) ⁻¹' A₂
    have hA₁_eq : A₁ = MeasurableEquiv.finTwoArrow (α := ℝ) ⁻¹' S n := by
      ext v
      constructor
      · rintro ⟨p, hp, rfl⟩
        simpa [φ] using hp
      · intro hv
        exact ⟨MeasurableEquiv.finTwoArrow (α := ℝ) v, hv,
          (MeasurableEquiv.finTwoArrow (α := ℝ)).symm_apply_apply v⟩
    have hA₁_meas : MeasurableSet A₁ := φ.measurableSet_image.mpr (hS_meas n)
    have hA₁_vol : MeasureTheory.volume A₁ = MeasureTheory.volume (S n) := by
      rw [hA₁_eq]
      exact (MeasureTheory.volume_preserving_finTwoArrow ℝ).measure_preimage
        (hS_meas n).nullMeasurableSet
    have hA₂_meas : MeasurableSet A₂ := (rotMeasEquiv C.angle).measurableSet_image.mpr hA₁_meas
    have hA₂_vol : MeasureTheory.volume A₂ = MeasureTheory.volume A₁ := by
      change MeasureTheory.volume
        (Matrix.toLin' (rotMatrixSL2 C.angle : Matrix (Fin 2) (Fin 2) ℝ) '' A₁) =
        MeasureTheory.volume A₁
      rw [MeasureTheory.Measure.addHaar_image_linearMap, LinearMap.det_toLin',
        (rotMatrixSL2 C.angle).prop, abs_one, ENNReal.ofReal_one, one_mul]
    have hA₃_meas : MeasurableSet A₃ := hA₂_meas.preimage (continuous_const_add (-c)).measurable
    have hA₃_vol : MeasureTheory.volume A₃ = MeasureTheory.volume A₂ :=
      measure_preimage_add MeasureTheory.volume (-c) A₂
    have h_img_sub : C.toFun '' S n ⊆ e.source := by
      rintro x ⟨p, hp, rfl⟩
      exact ((hW_spec (q n)).1 (hS_sub_V n hp)).1
    have h_eimg_eq : e '' (C.toFun '' S n) = A₃ := by
      ext w
      constructor
      · rintro ⟨x, ⟨p, hp, rfl⟩, rfl⟩
        have hloc := ((hW_spec (q n)).1 (hS_sub_V n hp)).2
        rw [hloc, h_aff p]
        change (-c) + (c + rotMeasEquiv C.angle (φ p)) ∈ A₂
        rw [neg_add_cancel_left]
        exact ⟨φ p, ⟨p, hp, rfl⟩, rfl⟩
      · intro hw
        change (-c) + w ∈ A₂ at hw
        obtain ⟨u, ⟨p, hp, rfl⟩, hu⟩ := hw
        refine ⟨C.toFun p, ⟨p, hp, rfl⟩, ?_⟩
        have hloc := ((hW_spec (q n)).1 (hS_sub_V n hp)).2
        rw [hloc, h_aff p, hu]
        abel
    have h_pre_eq : C.toFun '' S n = e.source ∩ e ⁻¹' A₃ := by
      ext x
      constructor
      · intro hx
        exact ⟨h_img_sub hx, h_eimg_eq ▸ Set.mem_image_of_mem e hx⟩
      · rintro ⟨hx_src, hx_pre⟩
        rw [← h_eimg_eq] at hx_pre
        obtain ⟨y, hy, hy_eq⟩ := hx_pre
        rwa [e.injOn (h_img_sub hy) hx_src hy_eq] at hy
    have hmeas : MeasurableSet (C.toFun '' S n) := by
      rw [h_pre_eq]
      exact measurableSet_inter_preimage_chart e hA₃_meas
    refine ⟨hmeas, ?_⟩
    rw [X.areaMeasure_chart e he_atlas (C.toFun '' S n) hmeas h_img_sub, h_eimg_eq, hA₃_vol,
      hA₂_vol, hA₁_vol]
  rw [hImg_union, measure_iUnion hImg_disj (fun n ↦ (h_step n).1)]
  simp_rw [(h_step _).2]
  rw [← measure_iUnion hS_disj hS_meas, hS_union]
  change (MeasureTheory.volume.prod MeasureTheory.volume)
    (Set.Ico 0 C.circumference ×ˢ Set.Ioo 0 C.width) = ENNReal.ofReal C.area
  rw [MeasureTheory.Measure.prod_prod, Real.volume_Ico, Real.volume_Ioo, sub_zero, sub_zero,
    ← ENNReal.ofReal_mul C.circumference_pos.le, area_def]

end InfFlatCylinder

/-- A countable **cylinder decomposition** $\mathcal{C} = \{C_i\}_{i \in I}$ of an infinite-type
translation surface `X` in direction $\theta$:
- all cylinders have waist curves parallel to direction $\theta$;
- distinct cylinders have disjoint open cores (so their closures intersect at most along
  boundaries);
- the closure of the union of the closed cylinders covers $X$. -/
structure InfCylinderDecomposition (X : InfiniteTranslationSurface.{u}) (θ : ℝ) where
  /-- Countable index type of cylinders in the decomposition. -/
  Index : Type v
  /-- Countability of the index type. -/
  countableIndex : Countable Index
  /-- Family of flat cylinders indexed by `Index`. -/
  cyl : Index → InfFlatCylinder X
  /-- Every cylinder has waist curves parallel to direction $\theta$. -/
  parallel : ∀ i, IsParallelDir (cyl i).angle θ
  /-- Open cores of distinct cylinders are pairwise disjoint. -/
  pairwise_disjoint : Pairwise fun i j ↦ Disjoint (cyl i).openImage (cyl j).openImage
  /-- The union of the closed cylinders is dense in $X$. -/
  dense_union : closure (⋃ i, (cyl i).closedSet) = Set.univ

attribute [instance] InfCylinderDecomposition.countableIndex

namespace InfCylinderDecomposition

/-- The union $\bigcup_{i \in I} C_i$ of the closed cylinders in the decomposition. -/
def unionClosed {X : InfiniteTranslationSurface.{u}} {θ : ℝ}
    (D : InfCylinderDecomposition.{u, v} X θ) : Set X.Carrier :=
  ⋃ i, (D.cyl i).closedSet

lemma unionClosed_def {X : InfiniteTranslationSurface.{u}} {θ : ℝ}
    (D : InfCylinderDecomposition.{u, v} X θ) :
    D.unionClosed = ⋃ i, (D.cyl i).closedSet := by rfl

/-- The union $\bigcup_{i \in I} \mathrm{Int}(C_i)$ of the open cylinder cores. -/
def unionOpen {X : InfiniteTranslationSurface.{u}} {θ : ℝ}
    (D : InfCylinderDecomposition.{u, v} X θ) : Set X.Carrier :=
  ⋃ i, (D.cyl i).openImage

lemma unionOpen_def {X : InfiniteTranslationSurface.{u}} {θ : ℝ}
    (D : InfCylinderDecomposition.{u, v} X θ) :
    D.unionOpen = ⋃ i, (D.cyl i).openImage := by rfl

/-- The union of the open cylinder cores is also dense in $X$. -/
theorem dense_unionOpen {X : InfiniteTranslationSurface.{u}} {θ : ℝ}
    (D : InfCylinderDecomposition.{u, v} X θ) :
    closure D.unionOpen = Set.univ := by
  refine Set.eq_univ_of_univ_subset ?_
  rw [← D.dense_union]
  refine closure_minimal (Set.iUnion_subset fun i ↦ ?_) isClosed_closure
  exact closure_mono (Set.subset_iUnion (fun j ↦ (D.cyl j).openImage) i)

end InfCylinderDecomposition

/-- A saddle connection `σ` is a **rigid spine** of a cylinder decomposition `D` in direction `θ`
if `σ` is parallel to `θ` and its open image $\sigma((0, L)) \subseteq X$ is completely disjoint
from every closed cylinder in `D`. -/
def IsRigidSpine {X : InfiniteTranslationSurface.{u}} {θ : ℝ}
    (D : InfCylinderDecomposition.{u, v} X θ) (σ : SaddleConnection X) : Prop :=
  IsParallelDir σ.angle θ ∧ Disjoint σ.image D.unionClosed

lemma isRigidSpine_def {X : InfiniteTranslationSurface.{u}} {θ : ℝ}
    (D : InfCylinderDecomposition.{u, v} X θ) (σ : SaddleConnection X) :
    IsRigidSpine D σ = (IsParallelDir σ.angle θ ∧ Disjoint σ.image D.unionClosed) := by rfl

@[grind =] lemma isRigidSpine_iff {X : InfiniteTranslationSurface.{u}} {θ : ℝ}
    (D : InfCylinderDecomposition.{u, v} X θ) (σ : SaddleConnection X) :
    IsRigidSpine D σ ↔ IsParallelDir σ.angle θ ∧ Disjoint σ.image D.unionClosed := by exact Iff.rfl

/-- A saddle connection `σ` is a **rigid spine on `X`** if there exists a cylinder decomposition
`D` of `X` in direction `σ.angle` for which `σ` is a rigid spine. -/
def HasRigidSpineDecomposition {X : InfiniteTranslationSurface.{u}} (σ : SaddleConnection X) :
    Prop :=
  ∃ D : InfCylinderDecomposition.{u, u} X σ.angle, IsRigidSpine D σ

lemma hasRigidSpineDecomposition_def {X : InfiniteTranslationSurface.{u}} (σ : SaddleConnection X) :
    HasRigidSpineDecomposition σ =
      ∃ D : InfCylinderDecomposition.{u, u} X σ.angle, IsRigidSpine D σ := by rfl

/-- The set of developed holonomy vectors $\mathrm{hol}(\sigma) \in \mathbb{R}^2$ of all rigid
spines on an infinite-type translation surface `X`. -/
def rigidSpineHolonomies (X : InfiniteTranslationSurface.{u}) : Set (Fin 2 → ℝ) :=
  {v | ∃ σ : SaddleConnection X, HasRigidSpineDecomposition σ ∧ σ.holonomy = v}

lemma rigidSpineHolonomies_def (X : InfiniteTranslationSurface.{u}) :
    rigidSpineHolonomies X =
      {v | ∃ σ : SaddleConnection X, HasRigidSpineDecomposition σ ∧ σ.holonomy = v} := by rfl

@[grind =] lemma mem_rigidSpineHolonomies_iff (X : InfiniteTranslationSurface.{u})
    {v : Fin 2 → ℝ} :
    v ∈ rigidSpineHolonomies X ↔
      ∃ σ : SaddleConnection X, HasRigidSpineDecomposition σ ∧ σ.holonomy = v := by exact Iff.rfl

/-! ### 4. Non-Vacuity Check on the Doubly-Punctured Euclidean Plane -/

private def puncturedPlaneP0 : EuclideanSpace ℝ (Fin 2) := 0

private def puncturedPlaneP1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]

private abbrev puncturedPlaneSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  ({puncturedPlaneP0, puncturedPlaneP1} : Set (EuclideanSpace ℝ (Fin 2)))ᶜ

private lemma isOpen_puncturedPlaneSet : IsOpen puncturedPlaneSet :=
  (Set.toFinite
    ({puncturedPlaneP0, puncturedPlaneP1} :
      Set (EuclideanSpace ℝ (Fin 2)))).isClosed.isOpen_compl

private lemma dense_puncturedPlaneSet : Dense puncturedPlaneSet := by
  rw [Metric.dense_iff]
  intro x r hr
  have hp1_norm : ‖puncturedPlaneP1‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [puncturedPlaneP1, Fin.sum_univ_two]
  let a : EuclideanSpace ℝ (Fin 2) := x + (r / 4) • puncturedPlaneP1
  let b : EuclideanSpace ℝ (Fin 2) := x + (r / 2) • puncturedPlaneP1
  let c : EuclideanSpace ℝ (Fin 2) := x + (3 * r / 4) • puncturedPlaneP1
  have hab : a ≠ b := by
    intro h
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
    simp [a, b, puncturedPlaneP1] at h0
    linarith
  have hac : a ≠ c := by
    intro h
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
    simp [a, c, puncturedPlaneP1] at h0
    linarith
  have hbc : b ≠ c := by
    intro h
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
    simp [b, c, puncturedPlaneP1] at h0
    linarith
  have ha_ball : a ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by linarith), hp1_norm, mul_one]
    linarith
  have hb_ball : b ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by linarith), hp1_norm, mul_one]
    linarith
  have hc_ball : c ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by linarith), hp1_norm, mul_one]
    linarith
  by_cases ha : a ∈ puncturedPlaneSet
  · exact ⟨a, ha_ball, ha⟩
  · by_cases hb : b ∈ puncturedPlaneSet
    · exact ⟨b, hb_ball, hb⟩
    · by_cases hc : c ∈ puncturedPlaneSet
      · exact ⟨c, hc_ball, hc⟩
      · exfalso
        simp only [puncturedPlaneSet, Set.mem_compl_iff, Set.mem_insert_iff,
          Set.mem_singleton_iff, not_not] at ha hb hc
        rcases ha with ha0 | ha1 <;> rcases hb with hb0 | hb1 <;> rcases hc with hc0 | hc1
        · exact hab (ha0.trans hb0.symm)
        · exact hab (ha0.trans hb0.symm)
        · exact hac (ha0.trans hc0.symm)
        · exact hbc (hb1.trans hc1.symm)
        · exact hbc (hb0.trans hc0.symm)
        · exact hac (ha1.trans hc1.symm)
        · exact hab (ha1.trans hb1.symm)
        · exact hab (ha1.trans hb1.symm)

private def puncturedPlaneCoord : puncturedPlaneSet → (Fin 2 → ℝ) :=
  fun x ↦ (EuclideanSpace.equiv (Fin 2) ℝ) x.1

private lemma isOpenEmbedding_puncturedPlaneCoord : IsOpenEmbedding puncturedPlaneCoord :=
  (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.isOpenEmbedding.comp
    isOpen_puncturedPlaneSet.isOpenEmbedding_subtypeVal

private lemma mem_puncturedPlaneSet_two :
    WithLp.toLp 2 ![2, 0] ∈ puncturedPlaneSet := by
  simp only [puncturedPlaneSet, Set.mem_compl_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff, not_or]
  constructor
  · intro h
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
    simp [puncturedPlaneP0] at h0
  · intro h
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
    simp [puncturedPlaneP1] at h0

private instance instNonemptyPuncturedPlaneSet : Nonempty puncturedPlaneSet :=
  ⟨⟨WithLp.toLp 2 ![2, 0], mem_puncturedPlaneSet_two⟩⟩

private def puncturedPlaneChart : OpenPartialHomeomorph puncturedPlaneSet (Fin 2 → ℝ) :=
  isOpenEmbedding_puncturedPlaneCoord.toOpenPartialHomeomorph puncturedPlaneCoord

private theorem nonvacuous_infiniteTranslationSurface_and_saddleConnection :
    ∃ X : InfiniteTranslationSurface.{0}, Nonempty (SaddleConnection X) := by
  let X : InfiniteTranslationSurface.{0} :=
    { Carrier := puncturedPlaneSet
      topCarrier := inferInstance
      t2Carrier := inferInstance
      atlas :=
        { atlas := {puncturedPlaneChart}
          chartAt _ := puncturedPlaneChart
          mem_chart_source _ := by
            rw [puncturedPlaneChart, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source]
            exact Set.mem_univ _
          chart_mem_atlas _ := Set.mem_singleton _ }
      trans_translation := fun e₁ he₁ e₂ he₂ z hz ↦ by
        dsimp only at he₁ he₂
        rw [Set.mem_singleton_iff] at he₁ he₂
        subst he₁; subst he₂
        refine ⟨0, ?_⟩
        filter_upwards
          [(puncturedPlaneChart.symm.trans puncturedPlaneChart).open_source.mem_nhds hz]
          with w hw
        change puncturedPlaneChart (puncturedPlaneChart.symm w) = w + 0
        rw [puncturedPlaneChart.right_inv hw.1, add_zero]
      Completion := EuclideanSpace ℝ (Fin 2)
      metricCompletion := inferInstance
      completeCompletion := inferInstance
      toCompletion := Subtype.val
      isEmbedding_toCompletion := Topology.IsEmbedding.subtypeVal
      isOpen_range_toCompletion := by
        simpa only [Subtype.range_coe_subtype, Set.ofPred_mem_eq] using isOpen_puncturedPlaneSet
      dense_range_toCompletion := by
        simpa only [Subtype.range_coe_subtype, Set.ofPred_mem_eq] using dense_puncturedPlaneSet
      local_isometry_toCompletion := fun e he x₀ hx₀ ↦ by
        dsimp only at he
        rw [Set.mem_singleton_iff] at he
        subst he
        refine ⟨Set.univ, Filter.univ_mem, ?_, fun x _ y _ ↦ ?_⟩
        · rw [puncturedPlaneChart, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source]
        · change dist x.1 y.1 =
            Real.sqrt ((puncturedPlaneChart x 0 - puncturedPlaneChart y 0) ^ 2 +
              (puncturedPlaneChart x 1 - puncturedPlaneChart y 1) ^ 2)
          rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
          simp only [puncturedPlaneChart, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply,
            puncturedPlaneCoord, Real.dist_eq, sq_abs]
          rfl
      measCarrier := borel puncturedPlaneSet
      borelCarrier := @BorelSpace.mk _ _ (borel puncturedPlaneSet) rfl
      areaMeasure :=
        @MeasureTheory.Measure.comap puncturedPlaneSet (Fin 2 → ℝ) (borel puncturedPlaneSet)
          inferInstance puncturedPlaneCoord MeasureTheory.volume
      areaMeasure_chart := fun e he s hs _ ↦ by
        dsimp only at he
        rw [Set.mem_singleton_iff] at he
        subst he
        have h_emb : @MeasurableEmbedding puncturedPlaneSet (Fin 2 → ℝ)
            (borel puncturedPlaneSet) inferInstance puncturedPlaneCoord :=
          @Topology.IsOpenEmbedding.measurableEmbedding _ _ _ (borel puncturedPlaneSet)
            (@BorelSpace.mk _ _ (borel puncturedPlaneSet) rfl)
            _ _ _ puncturedPlaneCoord isOpenEmbedding_puncturedPlaneCoord
        rw [@MeasureTheory.Measure.comap_apply puncturedPlaneSet (Fin 2 → ℝ) s
          (borel puncturedPlaneSet) inferInstance puncturedPlaneCoord
          isOpenEmbedding_puncturedPlaneCoord.injective
          (fun t (ht : @MeasurableSet puncturedPlaneSet (borel puncturedPlaneSet) t) ↦
            (@MeasurableEmbedding.measurableSet_image _ _ t
              (borel puncturedPlaneSet) inferInstance puncturedPlaneCoord h_emb).mpr ht)
          MeasureTheory.volume hs,
          puncturedPlaneChart, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply] }
  let σ : SaddleConnection X :=
    { length := 1
      length_pos := one_pos
      angle := 0
      toFun := fun t ↦
        if ht : t ∈ Set.Ioo (0 : ℝ) 1 then
          ⟨WithLp.toLp 2 ![t, 0], by
            simp only [puncturedPlaneSet, Set.mem_compl_iff, Set.mem_insert_iff,
              Set.mem_singleton_iff, not_or]
            constructor
            · intro h
              have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
              simp [puncturedPlaneP0] at h0
              linarith [ht.1]
            · intro h
              have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
              simp [puncturedPlaneP1] at h0
              linarith [ht.2]⟩
        else
          ⟨WithLp.toLp 2 ![2, 0], mem_puncturedPlaneSet_two⟩
      straight := fun t₀ ht₀ ↦ by
        have hIoo_mem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[Set.Ioo (0 : ℝ) 1] t₀ := self_mem_nhdsWithin
        filter_upwards [hIoo_mem] with t ht
        refine ⟨?_, ?_⟩
        · change _ ∈ puncturedPlaneChart.source
          rw [puncturedPlaneChart, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source]
          exact Set.mem_univ _
        · change puncturedPlaneChart _ = puncturedPlaneChart _ + (t - t₀) • dirVec 0
          simp only [ht, ht₀, ↓reduceDIte, puncturedPlaneChart,
            Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply, puncturedPlaneCoord]
          ext i
          fin_cases i
          · change t = t₀ + (t - t₀) * dirVec 0 0
            simp [dirVec_zero]
          · change (0 : ℝ) = 0 + (t - t₀) * dirVec 0 1
            simp [dirVec_one]
      extFun := fun t ↦ WithLp.toLp 2 ![t, 0]
      continuousOn_ext := by
        have hcont : Continuous
            (fun t : ℝ ↦ (WithLp.toLp 2 ![t, 0] : EuclideanSpace ℝ (Fin 2))) := by
          refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp ?_
          rw [continuous_pi_iff]
          intro i
          fin_cases i
          · exact continuous_id
          · exact continuous_const
        exact hcont.continuousOn
      ext_eq_on_Ioo := fun t ht ↦ by
        change WithLp.toLp 2 ![t, 0] = _
        simp [X, ht]
      start_singular := by
        rw [InfiniteTranslationSurface.mem_singularSet_iff]
        rintro ⟨x, hx⟩
        have hx_mem : x.1 ∈ puncturedPlaneSet := x.2
        change x.1 = WithLp.toLp 2 ![0, 0] at hx
        have hx_eq : x.1 = puncturedPlaneP0 := by
          rw [hx]
          ext i
          fin_cases i <;> rfl
        exact hx_mem (hx_eq ▸ Set.mem_insert _ _)
      end_singular := by
        rw [InfiniteTranslationSurface.mem_singularSet_iff]
        rintro ⟨x, hx⟩
        have hx_mem : x.1 ∈ puncturedPlaneSet := x.2
        change x.1 = WithLp.toLp 2 ![1, 0] at hx
        have hx_eq : x.1 = puncturedPlaneP1 := by
          rw [hx]
          ext i
          fin_cases i <;> rfl
        exact hx_mem (hx_eq ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _)) }
  exact ⟨X, ⟨σ⟩⟩

example : ∃ X : InfiniteTranslationSurface.{0}, Nonempty (SaddleConnection X) :=
  nonvacuous_infiniteTranslationSurface_and_saddleConnection

end PaperLib.Dynamics.Teichmuller.InfiniteSurface
