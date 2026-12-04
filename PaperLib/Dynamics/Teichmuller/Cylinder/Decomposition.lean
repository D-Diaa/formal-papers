module

public import PaperLib.AlgebraicGeometry.ProfiniteRigidityLattices.DiscreteLattice
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.UnimodularLattice
public import PaperLib.Dynamics.Teichmuller.Cylinder.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Cylinder Decompositions, Periodic and Parabolic Directions, and Veech Groups

Foundations (under standard Lean axioms) for cylinder areas, parallel directions, cylinder
decompositions, periodic and
parabolic directions, complete periodicity/parabolicity, and Veech groups on marked translation
surfaces `Dynamics.TranslationStructure`, together with stratum-level Veech surfaces and the
finite-fiber equivalence on `Dynamics.IsAbelianStratum`.

## Main declarations

- `Dynamics.cylinderAreas`, `Dynamics.IsParallelAngle`, `Dynamics.linearDeformAngle`,
  `Dynamics.linearDeformAngle_eq_arg`, `Dynamics.HasCylinderInDirection`,
  `Dynamics.IsCylinderDecomposition`,
  `Dynamics.areaMeasure_compl_iUnion_eq_zero_of_isCylinderDecomposition`.
- `Dynamics.IsPeriodicDirection`, `Dynamics.IsParabolicDirection`,
  `Dynamics.IsCompletelyPeriodic`, `Dynamics.IsCompletelyParabolic`, together with invariance under
  marked $C^1$-diffeomorphisms and $\mathrm{GL}_2^+(\mathbb{R})$ linear deformations.
- `Dynamics.translationVeechGroup`, `Dynamics.IsVeechTranslation`, `Dynamics.IsVeechSurface`,
  `Dynamics.isVeechSurface_smul_iff`, `Dynamics.isVeechSurface_posReal_smul_iff`,
  `Dynamics.isVeechSurface_iff_isVeechTranslation`, and
  `Dynamics.isVeechSurface_unitArea_iff_isVeechTranslation`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff Dynamics ENNReal Manifold Matrix MatrixGroups Pointwise

namespace Dynamics

private lemma det_inv_pos {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : 0 < B.det) : 0 < B⁻¹.det := by
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_pos.mpr hB

/-! ### 3. Cylinder areas, parallel directions, cylinder decompositions, and Veech groups -/

section DirectionsAndVeechGroup

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀]
  {m : ℕ} {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-- The set of flat areas attained by maximal flat cylinders on `α`. -/
def cylinderAreas (α : TranslationStructure S₀ p₀ κ) : Set ℝ :=
  {a : ℝ | ∃ C : FlatCylinder α, C.area = a}

/-- Definitional unfolding of `Dynamics.cylinderAreas`. -/
lemma cylinderAreas_def (α : TranslationStructure S₀ p₀ κ) :
    cylinderAreas α = {a : ℝ | ∃ C : FlatCylinder α, C.area = a} := rfl

/-- Membership characterization of `Dynamics.cylinderAreas`. -/
@[simp, grind =] lemma mem_cylinderAreas_iff {α : TranslationStructure S₀ p₀ κ} {a : ℝ} :
    a ∈ cylinderAreas α ↔ ∃ C : FlatCylinder α, C.area = a := Iff.rfl

/-- Marked $C^1$-diffeomorphism equivalent translation structures have identical cylinder areas. -/
theorem cylinderAreas_eq_of_isMarkedDiffeoEquiv {α₁ α₂ : TranslationStructure S₀ p₀ κ}
    (h : α₁.IsMarkedDiffeoEquiv α₂) : cylinderAreas α₁ = cylinderAreas α₂ := by
  have hsub : ∀ {β₁ β₂ : TranslationStructure S₀ p₀ κ}, β₁.IsMarkedDiffeoEquiv β₂ →
      cylinderAreas β₁ ⊆ cylinderAreas β₂ :=
    fun ⟨f, hfp, hfω⟩ _ ⟨C, hC⟩ ↦ ⟨C.mapDiffeo f hfp hfω, hC⟩
  exact Subset.antisymm (hsub h) (hsub h.symm)

/-- Under a positive-determinant linear deformation `α₁.IsLinearlyDeformedBy B α₂`, cylinder areas
scale by `B.det`. -/
theorem cylinderAreas_of_linearDeform {α₁ α₂ : TranslationStructure S₀ p₀ κ}
    {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : 0 < B.det) (hdef : α₁.IsLinearlyDeformedBy B α₂) :
    cylinderAreas α₂ = (B.det * ·) '' cylinderAreas α₁ := by
  ext a; simp only [mem_cylinderAreas_iff, Set.mem_image]
  refine ⟨fun ⟨C, hC⟩ ↦ ⟨(C.linearDeform (det_inv_pos hB)
      (TranslationStructure.isLinearlyDeformedBy_inv hB.ne' hdef)).area, ⟨_, rfl⟩, by
        rw [FlatCylinder.linearDeform_area, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
          mul_inv_cancel_left₀ hB.ne', hC]⟩,
    fun ⟨_, ⟨C, rfl⟩, h⟩ ↦ ⟨C.linearDeform hB hdef,
      (FlatCylinder.linearDeform_area hB hdef C).trans h⟩⟩

/-- Under an $\mathrm{SL}_2(\mathbb{R})$ linear deformation (`B.det = 1`), `cylinderAreas` is
invariant. -/
theorem cylinderAreas_eq_of_sl2_linearDeform {α₁ α₂ : TranslationStructure S₀ p₀ κ}
    {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.det = 1) (hdef : α₁.IsLinearlyDeformedBy B α₂) :
    cylinderAreas α₂ = cylinderAreas α₁ := by
  rw [cylinderAreas_of_linearDeform (by linarith) hdef, hB]; simp

/-- Two real angles represent the same unoriented direction in $\mathbb{R} / \pi\mathbb{Z}$ if
their difference is an integer multiple of $\pi$. -/
def IsParallelAngle (θ₁ θ₂ : ℝ) : Prop :=
  ∃ k : ℤ, θ₁ - θ₂ = k * Real.pi

/-- Definitional unfolding of `Dynamics.IsParallelAngle`. -/
lemma isParallelAngle_def (θ₁ θ₂ : ℝ) :
    IsParallelAngle θ₁ θ₂ = ∃ k : ℤ, θ₁ - θ₂ = k * Real.pi := rfl

/-- Characterization of `Dynamics.IsParallelAngle`. -/
@[simp, grind =] lemma isParallelAngle_iff {θ₁ θ₂ : ℝ} :
    IsParallelAngle θ₁ θ₂ ↔ ∃ k : ℤ, θ₁ - θ₂ = k * Real.pi := Iff.rfl

/-- Reflexivity of `Dynamics.IsParallelAngle`. -/
lemma IsParallelAngle.refl (θ : ℝ) : IsParallelAngle θ θ := ⟨0, by simp⟩

/-- Symmetry of `Dynamics.IsParallelAngle`. -/
lemma IsParallelAngle.symm {θ₁ θ₂ : ℝ} (h : IsParallelAngle θ₁ θ₂) : IsParallelAngle θ₂ θ₁ :=
  let ⟨k, hk⟩ := h; ⟨-k, by push_cast; linarith⟩

/-- Transitivity of `Dynamics.IsParallelAngle`. -/
lemma IsParallelAngle.trans {θ₁ θ₂ θ₃ : ℝ} (h₁₂ : IsParallelAngle θ₁ θ₂)
    (h₂₃ : IsParallelAngle θ₂ θ₃) : IsParallelAngle θ₁ θ₃ :=
  let ⟨k₁, hk₁⟩ := h₁₂; let ⟨k₂, hk₂⟩ := h₂₃; ⟨k₁ + k₂, by push_cast; linarith⟩

/-- Two angles are parallel if and only if $\sin(\theta_1 - \theta_2) = 0$. -/
theorem isParallelAngle_iff_sin_sub_eq_zero {θ₁ θ₂ : ℝ} :
    IsParallelAngle θ₁ θ₂ ↔ Real.sin (θ₁ - θ₂) = 0 := by
  rw [Real.sin_eq_zero_iff, isParallelAngle_iff]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩, fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩⟩

/-- Direction angle $\arg(B e^{i\theta})$ obtained by applying an invertible matrix `B` to the
direction $\theta$. -/
def linearDeformAngle (B : Matrix (Fin 2) (Fin 2) ℝ) (θ : ℝ) : ℝ :=
  Complex.arg (matRealCLM B (Complex.exp ((θ : ℂ) * Complex.I)))

/-- Definitional unfolding of `Dynamics.linearDeformAngle`. -/
lemma linearDeformAngle_def (B : Matrix (Fin 2) (Fin 2) ℝ) (θ : ℝ) :
    linearDeformAngle B θ = Complex.arg (matRealCLM B (Complex.exp ((θ : ℂ) * Complex.I))) := rfl

/-- Formula expressing `Dynamics.linearDeformAngle` as the complex argument of
`matRealCLM B (exp (θ * I))`. -/
lemma linearDeformAngle_eq_arg (B : Matrix (Fin 2) (Fin 2) ℝ) (θ : ℝ) :
    linearDeformAngle B θ = Complex.arg (matRealCLM B (Complex.exp ((θ : ℂ) * Complex.I))) := rfl

private lemma exp_eq_neg_one_zpow_smul_of_isParallelAngle {θ₁ θ₂ : ℝ} (h : IsParallelAngle θ₁ θ₂) :
    ∃ k : ℤ, Complex.exp ((θ₁ : ℂ) * Complex.I) =
      ((-1 : ℝ) ^ k) • Complex.exp ((θ₂ : ℂ) * Complex.I) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ?_⟩
  have hθ₁ : (θ₁ : ℂ) = (θ₂ : ℂ) + (k : ℂ) * Real.pi := by
    exact_mod_cast show θ₁ = θ₂ + k * Real.pi by linarith
  rw [hθ₁, add_mul, Complex.exp_add, Complex.real_smul, mul_comm (Complex.exp ((θ₂ : ℂ) * _))]
  congr 1; rw [mul_assoc, Complex.exp_int_mul, Complex.exp_pi_mul_I]; push_cast; rfl

/-- Parallel angles map to parallel angles under any invertible $2 \times 2$ matrix `B`. -/
lemma isParallelAngle_linearDeformAngle {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.det ≠ 0)
    {θ₁ θ₂ : ℝ} (h : IsParallelAngle θ₁ θ₂) :
    IsParallelAngle (linearDeformAngle B θ₁) (linearDeformAngle B θ₂) := by
  obtain ⟨k, hexp⟩ := exp_eq_neg_one_zpow_smul_of_isParallelAngle h
  set u₁ := matRealCLM B (Complex.exp ((θ₁ : ℂ) * Complex.I))
  set u₂ := matRealCLM B (Complex.exp ((θ₂ : ℂ) * Complex.I))
  have hu₁ := FlatCylinder.matRealCLM_exp_ne_zero hB θ₁
  have hu₂ := FlatCylinder.matRealCLM_exp_ne_zero hB θ₂
  have h1 : u₁.im * u₂.re - u₁.re * u₂.im = 0 := by
    have : u₁ = ((-1 : ℝ) ^ k) • u₂ := by change matRealCLM B _ = _; rw [hexp, map_smul]
    rw [this, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im]; ring
  rw [isParallelAngle_iff_sin_sub_eq_zero, Real.sin_sub, linearDeformAngle_def,
    linearDeformAngle_def, Complex.sin_arg, Complex.cos_arg hu₁, Complex.sin_arg,
    Complex.cos_arg hu₂]
  change u₁.im / ‖u₁‖ * (u₂.re / ‖u₂‖) - u₁.re / ‖u₁‖ * (u₂.im / ‖u₂‖) = 0
  rw [div_mul_div_comm, div_mul_div_comm, ← sub_div, h1, zero_div]

/-- Parallel angles have equal `‖matRealCLM B (exp (θ * I))‖`. -/
lemma norm_matRealCLM_exp_eq_of_isParallelAngle (B : Matrix (Fin 2) (Fin 2) ℝ)
    {θ₁ θ₂ : ℝ} (h : IsParallelAngle θ₁ θ₂) :
    ‖matRealCLM B (Complex.exp ((θ₁ : ℂ) * Complex.I))‖ =
      ‖matRealCLM B (Complex.exp ((θ₂ : ℂ) * Complex.I))‖ := by
  obtain ⟨k, hexp⟩ := exp_eq_neg_one_zpow_smul_of_isParallelAngle h
  rw [hexp, map_smul, norm_smul, Real.norm_eq_abs, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]

/-- The translation structure `α` admits at least one flat cylinder in direction `θ`. -/
def HasCylinderInDirection (α : TranslationStructure S₀ p₀ κ) (θ : ℝ) : Prop :=
  ∃ C : FlatCylinder α, IsParallelAngle C.angle θ

/-- Definitional unfolding of `Dynamics.HasCylinderInDirection`. -/
lemma hasCylinderInDirection_def (α : TranslationStructure S₀ p₀ κ) (θ : ℝ) :
    HasCylinderInDirection α θ = ∃ C : FlatCylinder α, IsParallelAngle C.angle θ := rfl

/-- Characterization of `Dynamics.HasCylinderInDirection`. -/
@[simp, grind =] lemma hasCylinderInDirection_iff {α : TranslationStructure S₀ p₀ κ} {θ : ℝ} :
    HasCylinderInDirection α θ ↔ ∃ C : FlatCylinder α, IsParallelAngle C.angle θ := Iff.rfl

/-- A finite family `C : Fin n → FlatCylinder α` is a **cylinder decomposition** of `α` in
direction `θ` if `n > 0`, all cylinders are parallel to `θ`, their open images are pairwise
disjoint, and their areas sum to `flatArea α`. -/
def IsCylinderDecomposition (α : TranslationStructure S₀ p₀ κ) (θ : ℝ) {n : ℕ}
    (C : Fin n → FlatCylinder α) : Prop :=
  0 < n ∧ (∀ i, IsParallelAngle (C i).angle θ) ∧
    Pairwise (fun i j ↦ Disjoint (C i).image (C j).image) ∧ ∑ i, (C i).area = flatArea α

/-- Definitional unfolding of `Dynamics.IsCylinderDecomposition`. -/
lemma isCylinderDecomposition_def (α : TranslationStructure S₀ p₀ κ) (θ : ℝ) {n : ℕ}
    (C : Fin n → FlatCylinder α) :
    IsCylinderDecomposition α θ C = (0 < n ∧ (∀ i, IsParallelAngle (C i).angle θ) ∧
      Pairwise (fun i j ↦ Disjoint (C i).image (C j).image) ∧ ∑ i, (C i).area = flatArea α) := rfl

/-- Characterization of `Dynamics.IsCylinderDecomposition`. -/
@[simp, grind =] lemma isCylinderDecomposition_iff {α : TranslationStructure S₀ p₀ κ} {θ : ℝ}
    {n : ℕ} {C : Fin n → FlatCylinder α} :
    IsCylinderDecomposition α θ C ↔ 0 < n ∧ (∀ i, IsParallelAngle (C i).angle θ) ∧
      Pairwise (fun i j ↦ Disjoint (C i).image (C j).image) ∧ ∑ i, (C i).area = flatArea α :=
  Iff.rfl

/-- For a cylinder decomposition `C` on a second-countable surface, the union of open cylinder
images has full `areaMeasure α`-measure. -/
theorem areaMeasure_compl_iUnion_eq_zero_of_isCylinderDecomposition
    [MeasurableSpace S₀] [BorelSpace S₀] [SecondCountableTopology S₀]
    {α : TranslationStructure S₀ p₀ κ} {θ : ℝ} {n : ℕ} {C : Fin n → FlatCylinder α}
    (hC : IsCylinderDecomposition α θ C) :
    areaMeasure α (⋃ i, (C i).image)ᶜ = 0 := by
  have _ : IsFiniteMeasure (areaMeasure α) := isFiniteMeasure_areaMeasure α
  have hmeas : ∀ i : Fin n, MeasurableSet (C i).image := fun i ↦ by
    rw [(C i).image_eq_strip]
    exact (measurableSet_Ico.prod measurableSet_Ioo).image_of_continuousOn_injOn
      ((C i).contMDiffOn.continuousOn.mono (Set.prod_mono (Set.subset_univ _) Subset.rfl))
      (C i).injOn_strip
  have hsum : areaMeasure α (⋃ i, (C i).image) = ENNReal.ofReal (flatArea α) := by
    rw [measure_iUnion hC.2.2.1 hmeas]
    simp_rw [FlatCylinder.areaMeasure_image]
    rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ (C i).area_pos.le), hC.2.2.2]
  have huniv : areaMeasure α Set.univ = ENNReal.ofReal (flatArea α) := by
    rw [← areaMeasure_univ α, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [measure_compl (MeasurableSet.iUnion hmeas) (measure_ne_top _ _), huniv, hsum, tsub_self]

/-- Direction `θ` is **periodic** on `α` if `α` admits a cylinder decomposition in direction `θ`. -/
def IsPeriodicDirection (α : TranslationStructure S₀ p₀ κ) (θ : ℝ) : Prop :=
  ∃ (n : ℕ) (C : Fin n → FlatCylinder α), IsCylinderDecomposition α θ C

/-- Definitional unfolding of `Dynamics.IsPeriodicDirection`. -/
lemma isPeriodicDirection_def (α : TranslationStructure S₀ p₀ κ) (θ : ℝ) :
    IsPeriodicDirection α θ =
      ∃ (n : ℕ) (C : Fin n → FlatCylinder α), IsCylinderDecomposition α θ C := rfl

/-- Characterization of `Dynamics.IsPeriodicDirection`. -/
@[simp, grind =] lemma isPeriodicDirection_iff {α : TranslationStructure S₀ p₀ κ} {θ : ℝ} :
    IsPeriodicDirection α θ ↔
      ∃ (n : ℕ) (C : Fin n → FlatCylinder α), IsCylinderDecomposition α θ C := Iff.rfl

/-- Direction `θ` is **parabolic** on `α` if `α` admits a cylinder decomposition in direction `θ`
whose cylinder moduli are pairwise rationally commensurable. -/
def IsParabolicDirection (α : TranslationStructure S₀ p₀ κ) (θ : ℝ) : Prop :=
  ∃ (n : ℕ) (C : Fin n → FlatCylinder α), IsCylinderDecomposition α θ C ∧
    ∀ i j : Fin n, ∃ q : ℚ, (C i).modulus = (q : ℝ) * (C j).modulus

/-- Definitional unfolding of `Dynamics.IsParabolicDirection`. -/
lemma isParabolicDirection_def (α : TranslationStructure S₀ p₀ κ) (θ : ℝ) :
    IsParabolicDirection α θ = (∃ (n : ℕ) (C : Fin n → FlatCylinder α),
      IsCylinderDecomposition α θ C ∧
      ∀ i j : Fin n, ∃ q : ℚ, (C i).modulus = (q : ℝ) * (C j).modulus) := rfl

/-- Characterization of `Dynamics.IsParabolicDirection`. -/
@[simp, grind =] lemma isParabolicDirection_iff {α : TranslationStructure S₀ p₀ κ} {θ : ℝ} :
    IsParabolicDirection α θ ↔ ∃ (n : ℕ) (C : Fin n → FlatCylinder α),
      IsCylinderDecomposition α θ C ∧
      ∀ i j : Fin n, ∃ q : ℚ, (C i).modulus = (q : ℝ) * (C j).modulus := Iff.rfl

/-- Every parabolic direction is periodic. -/
theorem IsParabolicDirection.isPeriodicDirection {α : TranslationStructure S₀ p₀ κ} {θ : ℝ}
    (h : IsParabolicDirection α θ) : IsPeriodicDirection α θ :=
  let ⟨n, C, hC, _⟩ := h; ⟨n, C, hC⟩

/-- Every periodic direction admits a flat cylinder. -/
theorem IsPeriodicDirection.hasCylinderInDirection {α : TranslationStructure S₀ p₀ κ} {θ : ℝ}
    (h : IsPeriodicDirection α θ) : HasCylinderInDirection α θ :=
  let ⟨_, C, hC⟩ := h; ⟨C ⟨0, hC.1⟩, hC.2.1 ⟨0, hC.1⟩⟩

/-- A translation structure `α` is **completely periodic** if every direction admitting a flat
cylinder decomposes `α` into cylinders. -/
def IsCompletelyPeriodic (α : TranslationStructure S₀ p₀ κ) : Prop :=
  ∀ θ : ℝ, HasCylinderInDirection α θ → IsPeriodicDirection α θ

/-- Definitional unfolding of `Dynamics.IsCompletelyPeriodic`. -/
lemma isCompletelyPeriodic_def (α : TranslationStructure S₀ p₀ κ) :
    IsCompletelyPeriodic α = ∀ θ : ℝ, HasCylinderInDirection α θ → IsPeriodicDirection α θ := rfl

/-- Characterization of `Dynamics.IsCompletelyPeriodic`. -/
@[simp, grind =] lemma isCompletelyPeriodic_iff {α : TranslationStructure S₀ p₀ κ} :
    IsCompletelyPeriodic α ↔ ∀ θ : ℝ, HasCylinderInDirection α θ → IsPeriodicDirection α θ :=
  Iff.rfl

/-- A translation structure `α` is **completely parabolic** if every direction admitting a flat
cylinder is parabolic. -/
def IsCompletelyParabolic (α : TranslationStructure S₀ p₀ κ) : Prop :=
  ∀ θ : ℝ, HasCylinderInDirection α θ → IsParabolicDirection α θ

/-- Definitional unfolding of `Dynamics.IsCompletelyParabolic`. -/
lemma isCompletelyParabolic_def (α : TranslationStructure S₀ p₀ κ) :
    IsCompletelyParabolic α = ∀ θ : ℝ, HasCylinderInDirection α θ → IsParabolicDirection α θ := rfl

/-- Characterization of `Dynamics.IsCompletelyParabolic`. -/
@[simp, grind =] lemma isCompletelyParabolic_iff {α : TranslationStructure S₀ p₀ κ} :
    IsCompletelyParabolic α ↔ ∀ θ : ℝ, HasCylinderInDirection α θ → IsParabolicDirection α θ :=
  Iff.rfl

/-- Every completely parabolic translation structure is completely periodic. -/
theorem IsCompletelyParabolic.isCompletelyPeriodic {α : TranslationStructure S₀ p₀ κ}
    (h : IsCompletelyParabolic α) : IsCompletelyPeriodic α :=
  fun θ hθ ↦ (h θ hθ).isPeriodicDirection

private lemma isCylinderDecomposition_mapDiffeo {α₁ α₂ : TranslationStructure S₀ p₀ κ}
    (f : S₀ ≃ₘ^(1 : WithTop ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S₀) (hfp : ∀ i, f (p₀ i) = p₀ i)
    (hfω : ∀ (x : S₀) (v : TangentSpace 𝓘(ℝ, ℂ) x),
      α₂.realCovector (f x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x v) = α₁.realCovector x v)
    {θ : ℝ} {n : ℕ} {C : Fin n → FlatCylinder α₁} (hC : IsCylinderDecomposition α₁ θ C) :
    IsCylinderDecomposition α₂ θ (fun i ↦ (C i).mapDiffeo f hfp hfω) :=
  ⟨hC.1, hC.2.1, fun i j hij ↦ by
    change Disjoint ((C i).mapDiffeo f hfp hfω).image ((C j).mapDiffeo f hfp hfω).image
    rw [FlatCylinder.mapDiffeo_image, FlatCylinder.mapDiffeo_image]
    exact Set.disjoint_image_of_injective f.injective (hC.2.2.1 hij),
   by simpa [flatArea_eq_of_diffeo f hfω] using hC.2.2.2⟩

/-- Invariance of `HasCylinderInDirection` under marked $C^1$-diffeomorphism equivalence. -/
theorem hasCylinderInDirection_iff_of_isMarkedDiffeoEquiv {α₁ α₂ : TranslationStructure S₀ p₀ κ}
    (h : α₁.IsMarkedDiffeoEquiv α₂) (θ : ℝ) :
    HasCylinderInDirection α₁ θ ↔ HasCylinderInDirection α₂ θ :=
  ⟨fun ⟨C, hC⟩ ↦ let ⟨f, hfp, hfω⟩ := h; ⟨C.mapDiffeo f hfp hfω, hC⟩,
   fun ⟨C, hC⟩ ↦ let ⟨f, hfp, hfω⟩ := h.symm; ⟨C.mapDiffeo f hfp hfω, hC⟩⟩

/-- Invariance of `IsPeriodicDirection` under marked $C^1$-diffeomorphism equivalence. -/
theorem isPeriodicDirection_iff_of_isMarkedDiffeoEquiv {α₁ α₂ : TranslationStructure S₀ p₀ κ}
    (h : α₁.IsMarkedDiffeoEquiv α₂) (θ : ℝ) :
    IsPeriodicDirection α₁ θ ↔ IsPeriodicDirection α₂ θ :=
  ⟨fun ⟨n, _, hC⟩ ↦ let ⟨f, hfp, hfω⟩ := h; ⟨n, _, isCylinderDecomposition_mapDiffeo f hfp hfω hC⟩,
   fun ⟨n, _, hC⟩ ↦
    let ⟨f, hfp, hfω⟩ := h.symm; ⟨n, _, isCylinderDecomposition_mapDiffeo f hfp hfω hC⟩⟩

/-- Invariance of `IsParabolicDirection` under marked $C^1$-diffeomorphism equivalence. -/
theorem isParabolicDirection_iff_of_isMarkedDiffeoEquiv {α₁ α₂ : TranslationStructure S₀ p₀ κ}
    (h : α₁.IsMarkedDiffeoEquiv α₂) (θ : ℝ) :
    IsParabolicDirection α₁ θ ↔ IsParabolicDirection α₂ θ :=
  ⟨fun ⟨n, _, hC, hm⟩ ↦
    let ⟨f, hfp, hfω⟩ := h; ⟨n, _, isCylinderDecomposition_mapDiffeo f hfp hfω hC, hm⟩,
   fun ⟨n, _, hC, hm⟩ ↦
    let ⟨f, hfp, hfω⟩ := h.symm; ⟨n, _, isCylinderDecomposition_mapDiffeo f hfp hfω hC, hm⟩⟩

/-- Invariance of `IsCompletelyPeriodic` under marked $C^1$-diffeomorphism equivalence. -/
theorem isCompletelyPeriodic_iff_of_isMarkedDiffeoEquiv {α₁ α₂ : TranslationStructure S₀ p₀ κ}
    (h : α₁.IsMarkedDiffeoEquiv α₂) : IsCompletelyPeriodic α₁ ↔ IsCompletelyPeriodic α₂ :=
  ⟨fun h₁ θ hθ ↦ (isPeriodicDirection_iff_of_isMarkedDiffeoEquiv h θ).mp
      (h₁ θ ((hasCylinderInDirection_iff_of_isMarkedDiffeoEquiv h θ).mpr hθ)),
   fun h₂ θ hθ ↦ (isPeriodicDirection_iff_of_isMarkedDiffeoEquiv h θ).mpr
      (h₂ θ ((hasCylinderInDirection_iff_of_isMarkedDiffeoEquiv h θ).mp hθ))⟩

/-- Invariance of `IsCompletelyParabolic` under marked $C^1$-diffeomorphism equivalence. -/
theorem isCompletelyParabolic_iff_of_isMarkedDiffeoEquiv {α₁ α₂ : TranslationStructure S₀ p₀ κ}
    (h : α₁.IsMarkedDiffeoEquiv α₂) : IsCompletelyParabolic α₁ ↔ IsCompletelyParabolic α₂ :=
  ⟨fun h₁ θ hθ ↦ (isParabolicDirection_iff_of_isMarkedDiffeoEquiv h θ).mp
      (h₁ θ ((hasCylinderInDirection_iff_of_isMarkedDiffeoEquiv h θ).mpr hθ)),
   fun h₂ θ hθ ↦ (isParabolicDirection_iff_of_isMarkedDiffeoEquiv h θ).mpr
      (h₂ θ ((hasCylinderInDirection_iff_of_isMarkedDiffeoEquiv h θ).mp hθ))⟩

private lemma isParallelAngle_linearDeformAngle_inv {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.det ≠ 0)
    (θ : ℝ) : IsParallelAngle (linearDeformAngle B⁻¹ (linearDeformAngle B θ)) θ := by
  set u := matRealCLM B (Complex.exp ((θ : ℂ) * Complex.I))
  have hr : 0 < ‖u‖ := norm_pos_iff.mpr (FlatCylinder.matRealCLM_exp_ne_zero hB θ)
  have hexp : Complex.exp ((linearDeformAngle B θ : ℂ) * Complex.I) = (‖u‖⁻¹ : ℝ) • u := by
    rw [linearDeformAngle_def, Complex.real_smul]
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne')
    rw [Complex.norm_mul_exp_arg_mul_I u, ← mul_assoc, ← Complex.ofReal_mul,
      mul_inv_cancel₀ hr.ne', Complex.ofReal_one, one_mul]
  have hinv_u : matRealCLM B⁻¹ (Complex.exp ((linearDeformAngle B θ : ℂ) * Complex.I)) =
      ((‖u‖⁻¹ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [hexp, map_smul, Complex.real_smul]; congr 1; exact (matRealCLE B hB).symm_apply_apply _
  rw [linearDeformAngle_def, hinv_u, Complex.arg_real_mul _ (inv_pos.mpr hr),
    isParallelAngle_iff_sin_sub_eq_zero, Real.sin_sub, Complex.sin_arg,
    Complex.cos_arg (Complex.exp_ne_zero _), Complex.norm_exp_ofReal_mul_I, div_one, div_one,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]; ring

private lemma isCylinderDecomposition_linearDeform {α₁ α₂ : TranslationStructure S₀ p₀ κ}
    {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : 0 < B.det) (hdef : α₁.IsLinearlyDeformedBy B α₂)
    {θ : ℝ} {n : ℕ} {C : Fin n → FlatCylinder α₁} (hC : IsCylinderDecomposition α₁ θ C) :
    IsCylinderDecomposition α₂ (linearDeformAngle B θ) (fun i ↦ (C i).linearDeform hB hdef) :=
  ⟨hC.1, fun i ↦ isParallelAngle_linearDeformAngle hB.ne' (hC.2.1 i),
   fun _ _ hij ↦ by simpa only [FlatCylinder.linearDeform_image] using hC.2.2.1 hij,
   by simp_rw [FlatCylinder.linearDeform_area, ← Finset.mul_sum, hC.2.2.2,
     flatArea_of_linearDeform hB hdef]⟩

private lemma isCylinderDecomposition_congr_angle {α : TranslationStructure S₀ p₀ κ}
    {θ₁ θ₂ : ℝ} (h : IsParallelAngle θ₁ θ₂) {n : ℕ} {C : Fin n → FlatCylinder α}
    (hC : IsCylinderDecomposition α θ₁ C) : IsCylinderDecomposition α θ₂ C :=
  ⟨hC.1, fun i ↦ (hC.2.1 i).trans h, hC.2.2.1, hC.2.2.2⟩

/-- Positive-determinant linear deformation equivariance for `HasCylinderInDirection`. -/
theorem hasCylinderInDirection_of_linearDeform {α₁ α₂ : TranslationStructure S₀ p₀ κ}
    {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : 0 < B.det) (hdef : α₁.IsLinearlyDeformedBy B α₂) (θ : ℝ) :
    HasCylinderInDirection α₁ θ ↔ HasCylinderInDirection α₂ (linearDeformAngle B θ) :=
  ⟨fun ⟨C, hC⟩ ↦ ⟨C.linearDeform hB hdef, isParallelAngle_linearDeformAngle hB.ne' hC⟩,
   fun ⟨C, hC⟩ ↦ ⟨C.linearDeform (det_inv_pos hB)
      (TranslationStructure.isLinearlyDeformedBy_inv hB.ne' hdef),
     (isParallelAngle_linearDeformAngle (det_inv_pos hB).ne' hC).trans
       (isParallelAngle_linearDeformAngle_inv hB.ne' θ)⟩⟩

/-- Positive-determinant linear deformation equivariance for `IsPeriodicDirection`. -/
theorem isPeriodicDirection_of_linearDeform {α₁ α₂ : TranslationStructure S₀ p₀ κ}
    {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : 0 < B.det) (hdef : α₁.IsLinearlyDeformedBy B α₂) (θ : ℝ) :
    IsPeriodicDirection α₁ θ ↔ IsPeriodicDirection α₂ (linearDeformAngle B θ) :=
  ⟨fun ⟨n, _, hC⟩ ↦ ⟨n, _, isCylinderDecomposition_linearDeform hB hdef hC⟩,
   fun ⟨n, _, hC⟩ ↦ ⟨n, _, isCylinderDecomposition_congr_angle
     (isParallelAngle_linearDeformAngle_inv hB.ne' θ)
     (isCylinderDecomposition_linearDeform (det_inv_pos hB)
       (TranslationStructure.isLinearlyDeformedBy_inv hB.ne' hdef) hC)⟩⟩

/-- Positive-determinant linear deformation equivariance for `IsParabolicDirection`. -/
theorem isParabolicDirection_of_linearDeform {α₁ α₂ : TranslationStructure S₀ p₀ κ}
    {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : 0 < B.det) (hdef : α₁.IsLinearlyDeformedBy B α₂) (θ : ℝ) :
    IsParabolicDirection α₁ θ ↔ IsParabolicDirection α₂ (linearDeformAngle B θ) := by
  have hmod_push : ∀ {β₁ β₂ : TranslationStructure S₀ p₀ κ} {M : Matrix (Fin 2) (Fin 2) ℝ}
      (hM : 0 < M.det) (hd : β₁.IsLinearlyDeformedBy M β₂) {φ : ℝ} {n : ℕ}
      {C : Fin n → FlatCylinder β₁},
      IsCylinderDecomposition β₁ φ C →
      (∀ i j, ∃ q : ℚ, (C i).modulus = (q : ℝ) * (C j).modulus) →
      ∀ i j, ∃ q : ℚ, ((C i).linearDeform hM hd).modulus =
        (q : ℝ) * ((C j).linearDeform hM hd).modulus := by
    intro β₁ β₂ M hM hd φ n C hC hm i j
    obtain ⟨q, hq⟩ := hm i j
    refine ⟨q, ?_⟩
    rw [FlatCylinder.linearDeform_modulus, FlatCylinder.linearDeform_modulus, hq,
      norm_matRealCLM_exp_eq_of_isParallelAngle M ((hC.2.1 i).trans (hC.2.1 j).symm)]; ring
  exact ⟨fun ⟨n, _, hC, hm⟩ ↦ ⟨n, _, isCylinderDecomposition_linearDeform hB hdef hC,
      hmod_push hB hdef hC hm⟩,
    fun ⟨n, _, hC, hm⟩ ↦ ⟨n, _, isCylinderDecomposition_congr_angle
      (isParallelAngle_linearDeformAngle_inv hB.ne' θ)
      (isCylinderDecomposition_linearDeform (det_inv_pos hB)
        (TranslationStructure.isLinearlyDeformedBy_inv hB.ne' hdef) hC),
      hmod_push (det_inv_pos hB)
        (TranslationStructure.isLinearlyDeformedBy_inv hB.ne' hdef) hC hm⟩⟩

/-- Invariance of `IsCompletelyPeriodic` under positive-determinant linear deformations. -/
theorem isCompletelyPeriodic_of_linearDeform {α₁ α₂ : TranslationStructure S₀ p₀ κ}
    {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : 0 < B.det) (hdef : α₁.IsLinearlyDeformedBy B α₂) :
    IsCompletelyPeriodic α₁ ↔ IsCompletelyPeriodic α₂ :=
  have hBinv := det_inv_pos hB
  have hdef_inv := TranslationStructure.isLinearlyDeformedBy_inv hB.ne' hdef
  ⟨fun h₁ θ hθ ↦ (isPeriodicDirection_of_linearDeform hBinv hdef_inv θ).mpr
      (h₁ _ ((hasCylinderInDirection_of_linearDeform hBinv hdef_inv θ).mp hθ)),
   fun h₂ θ hθ ↦ (isPeriodicDirection_of_linearDeform hB hdef θ).mpr
      (h₂ _ ((hasCylinderInDirection_of_linearDeform hB hdef θ).mp hθ))⟩

/-- Invariance of `IsCompletelyParabolic` under positive-determinant linear deformations. -/
theorem isCompletelyParabolic_of_linearDeform {α₁ α₂ : TranslationStructure S₀ p₀ κ}
    {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : 0 < B.det) (hdef : α₁.IsLinearlyDeformedBy B α₂) :
    IsCompletelyParabolic α₁ ↔ IsCompletelyParabolic α₂ :=
  have hBinv := det_inv_pos hB
  have hdef_inv := TranslationStructure.isLinearlyDeformedBy_inv hB.ne' hdef
  ⟨fun h₁ θ hθ ↦ (isParabolicDirection_of_linearDeform hBinv hdef_inv θ).mpr
      (h₁ _ ((hasCylinderInDirection_of_linearDeform hBinv hdef_inv θ).mp hθ)),
   fun h₂ θ hθ ↦ (isParabolicDirection_of_linearDeform hB hdef θ).mpr
      (h₂ _ ((hasCylinderInDirection_of_linearDeform hB hdef θ).mp hθ))⟩

/-- The **Veech group** $\mathrm{SL}(\alpha) \le \mathrm{SL}_2(\mathbb{R})$ of a marked
translation structure `α`. -/
def translationVeechGroup (α : TranslationStructure S₀ p₀ κ) : Subgroup SL(2, ℝ) where
  carrier := {B : SL(2, ℝ) | ∃ f : S₀ ≃ₘ^(1 : WithTop ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S₀,
    (∀ i, f (p₀ i) = p₀ i) ∧ ∀ (x : S₀) (v : TangentSpace 𝓘(ℝ, ℂ) x),
      α.realCovector (f x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x v) = B.1.mulVec (α.realCovector x v)}
  one_mem' := ⟨Diffeomorph.refl 𝓘(ℝ, ℂ) S₀ 1, fun _ ↦ rfl, fun x v ↦ by
    change α.realCovector x (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) id x v) =
      (1 : Matrix (Fin 2) (Fin 2) ℝ).mulVec (α.realCovector x v)
    rw [mfderiv_id, Matrix.one_mulVec]; rfl⟩
  mul_mem' {A B} hA hB := by
    obtain ⟨fA, hfAp, hfAω⟩ := hA; obtain ⟨fB, hfBp, hfBω⟩ := hB
    refine ⟨fB.trans fA, fun i ↦ by change fA (fB (p₀ i)) = p₀ i; rw [hfBp i, hfAp i], fun x v ↦ ?_⟩
    have hcomp : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fB.trans fA) x v =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) fA (fB x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) fB x v) := by
      change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((fA : S₀ → S₀) ∘ fB) x v = _
      rw [fA.mfderiv_diffeomorph_comp (by simp : (1 : WithTop ℕ∞) ≠ 0),
        ContinuousLinearMap.comp_apply]
    change α.realCovector (fA (fB x)) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fB.trans fA) x v) = _
    rw [hcomp, hfAω, hfBω, Matrix.mulVec_mulVec]; rfl
  inv_mem' {A} hA := by
    obtain ⟨f, hfp, hfω⟩ := hA
    refine ⟨f.symm, fun i ↦ f.symm_apply_eq.mpr (hfp i).symm, fun y w ↦ ?_⟩
    obtain ⟨x, rfl⟩ := f.surjective y
    have heq := hfω x (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f.symm (f x) w)
    rw [f.mfderiv_apply_mfderiv_symm_apply (by simp : (1 : WithTop ℕ∞) ≠ 0) x w] at heq
    have h1 := congrArg A⁻¹.1.mulVec heq
    rw [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec] at h1
    exact (show α.realCovector (f.symm (f x)) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f.symm (f x) w) =
      α.realCovector x (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f.symm (f x) w) by rw [f.symm_apply_apply]).trans
      h1.symm

/-- Membership characterization of `Dynamics.translationVeechGroup`. -/
@[simp, grind =] lemma mem_translationVeechGroup_iff {α : TranslationStructure S₀ p₀ κ}
    {B : SL(2, ℝ)} :
    B ∈ translationVeechGroup α ↔
      ∃ f : S₀ ≃ₘ^(1 : WithTop ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S₀, (∀ i, f (p₀ i) = p₀ i) ∧
        ∀ (x : S₀) (v : TangentSpace 𝓘(ℝ, ℂ) x),
          α.realCovector (f x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x v) = B.1.mulVec (α.realCovector x v) :=
  Iff.rfl

/-- Marked $C^1$-diffeomorphism equivalent translation structures have identical Veech groups. -/
theorem translationVeechGroup_eq_of_isMarkedDiffeoEquiv {α₁ α₂ : TranslationStructure S₀ p₀ κ}
    (h : α₁.IsMarkedDiffeoEquiv α₂) : translationVeechGroup α₁ = translationVeechGroup α₂ := by
  have hle : ∀ {β₁ β₂ : TranslationStructure S₀ p₀ κ}, β₁.IsMarkedDiffeoEquiv β₂ →
      translationVeechGroup β₁ ≤ translationVeechGroup β₂ := by
    rintro β₁ β₂ ⟨g, hgp, hgω⟩ B ⟨f, hfp, hfω⟩
    refine ⟨g.symm.trans (f.trans g), fun i ↦ by
      have hg_inv : g.symm (p₀ i) = p₀ i := g.symm_apply_eq.mpr (hgp i).symm
      change g (f (g.symm (p₀ i))) = p₀ i
      rw [hg_inv, hfp i, hgp i], fun y w ↦ ?_⟩
    obtain ⟨x, rfl⟩ := g.surjective y
    have hcomp1 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (g.symm.trans (f.trans g)) (g x) w =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g (f (g.symm (g x)))
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (g.symm (g x)) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g.symm (g x) w)) := by
      change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (((g : S₀ → S₀) ∘ f) ∘ g.symm) (g x) w = _
      rw [mfderiv_comp_apply (g x)
          (((g.contMDiff.mdifferentiable one_ne_zero) _).comp _
            ((f.contMDiff.mdifferentiable one_ne_zero) _))
          ((g.symm.contMDiff.mdifferentiable one_ne_zero) _),
        mfderiv_comp_apply (g.symm (g x)) ((g.contMDiff.mdifferentiable one_ne_zero) _)
          ((f.contMDiff.mdifferentiable one_ne_zero) _)]
    change β₂.realCovector (g (f (g.symm (g x))))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (g.symm.trans (f.trans g)) (g x) w) = _
    rw [hcomp1, hgω, hfω]
    have hback := hgω x (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g.symm (g x) w)
    rw [g.mfderiv_apply_mfderiv_symm_apply (by simp : (1 : WithTop ℕ∞) ≠ 0) x w] at hback
    rw [show β₁.realCovector (g.symm (g x)) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g.symm (g x) w) =
        β₁.realCovector x (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g.symm (g x) w) by rw [g.symm_apply_apply],
      ← hback]; rfl
  exact le_antisymm (hle h) (hle h.symm)

/-- Under a positive-determinant linear deformation `α₁.IsLinearlyDeformedBy B α₂`, the Veech group
conjugates by the normalized matrix `B₀ = (√B.det)⁻¹ • B ∈ SL(2, ℝ)`. -/
theorem translationVeechGroup_of_linearDeform {α₁ α₂ : TranslationStructure S₀ p₀ κ}
    {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : 0 < B.det) (hdef : α₁.IsLinearlyDeformedBy B α₂) :
    let B₀ : SL(2, ℝ) := ⟨(Real.sqrt B.det)⁻¹ • B, by
      rw [Matrix.det_smul, Fintype.card_fin, inv_pow, Real.sq_sqrt hB.le, inv_mul_cancel₀ hB.ne']⟩
    translationVeechGroup α₂ = ConjAct.toConjAct B₀ • translationVeechGroup α₁ := by
  intro B₀; have hsq : 0 < Real.sqrt B.det := Real.sqrt_pos.mpr hB
  have hB₀_inv : (B₀⁻¹ : SL(2, ℝ)).1 = Real.sqrt B.det • B⁻¹ := by
    have hmul : (Real.sqrt B.det • B⁻¹) * B₀.1 = 1 := by
      change (Real.sqrt B.det • B⁻¹) * ((Real.sqrt B.det)⁻¹ • B) = 1
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hsq.ne', one_smul,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB.ne')]
    have h1 : (B₀⁻¹ : SL(2, ℝ)).1 * B₀.1 = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    have hunit : IsUnit B₀.1 :=
      (Matrix.isUnit_iff_isUnit_det B₀.1).mpr (by rw [B₀.2]; exact isUnit_one)
    exact hunit.mul_right_cancel (h1.trans hmul.symm)
  ext M
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv,
    ConjAct.toConjAct_smul, inv_inv, mem_translationVeechGroup_iff, mem_translationVeechGroup_iff]
  have hconj_coe : (B₀⁻¹ * M * B₀ : SL(2, ℝ)).1 = B⁻¹ * M.1 * B := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, hB₀_inv]
    change (Real.sqrt B.det • B⁻¹) * M.1 * ((Real.sqrt B.det)⁻¹ • B) = B⁻¹ * M.1 * B
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hsq.ne',
      one_smul]
  refine ⟨fun ⟨f, hfp, hfω⟩ ↦ ⟨f, hfp, fun x v ↦ ?_⟩, fun ⟨f, hfp, hfω⟩ ↦ ⟨f, hfp, fun x v ↦ ?_⟩⟩
  · have h1 := hfω x v; rw [hdef (f x), hdef x] at h1
    have h2 := congrArg B⁻¹.mulVec h1
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB.ne'),
      Matrix.one_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at h2
    rw [h2, hconj_coe]
  · rw [hdef (f x), hdef x, hfω x v, hconj_coe, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hB.ne'), Matrix.one_mul]

/-- A marked translation structure `α` is a **Veech translation surface** if its Veech group is a
finite-covolume measure lattice in $\mathrm{SL}_2(\mathbb{R})$ for some left Haar measure `μ`. -/
def IsVeechTranslation (α : TranslationStructure S₀ p₀ κ) : Prop :=
  ∃ μ : Measure SL(2, ℝ), μ.IsHaarMeasure ∧ (translationVeechGroup α).IsMeasureLattice μ

/-- Definitional unfolding of `Dynamics.IsVeechTranslation`. -/
lemma isVeechTranslation_def (α : TranslationStructure S₀ p₀ κ) :
    IsVeechTranslation α =
      ∃ μ : Measure SL(2, ℝ), μ.IsHaarMeasure ∧ (translationVeechGroup α).IsMeasureLattice μ := rfl

/-- Characterization of `Dynamics.IsVeechTranslation`. -/
@[simp, grind =] lemma isVeechTranslation_iff {α : TranslationStructure S₀ p₀ κ} :
    IsVeechTranslation α ↔
      ∃ μ : Measure SL(2, ℝ), μ.IsHaarMeasure ∧ (translationVeechGroup α).IsMeasureLattice μ :=
  Iff.rfl

/-- Marked $C^1$-diffeomorphism invariance of `Dynamics.IsVeechTranslation`. -/
theorem isVeechTranslation_iff_of_isMarkedDiffeoEquiv {α₁ α₂ : TranslationStructure S₀ p₀ κ}
    (h : α₁.IsMarkedDiffeoEquiv α₂) : IsVeechTranslation α₁ ↔ IsVeechTranslation α₂ := by
  simp only [isVeechTranslation_iff, translationVeechGroup_eq_of_isMarkedDiffeoEquiv h]

/-- $\mathrm{GL}_2^+(\mathbb{R})$ linear-deformation invariance of `Dynamics.IsVeechTranslation`. -/
theorem isVeechTranslation_iff_of_linearDeform {α₁ α₂ : TranslationStructure S₀ p₀ κ}
    {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : 0 < B.det) (hdef : α₁.IsLinearlyDeformedBy B α₂) :
    IsVeechTranslation α₁ ↔ IsVeechTranslation α₂ := by
  have hconj := translationVeechGroup_of_linearDeform hB hdef; dsimp only at hconj
  constructor <;> rintro ⟨μ, hHaar, hLat⟩ <;> refine ⟨μ, hHaar, ?_⟩
  · have _ : μ.IsHaarMeasure := hHaar; rw [hconj]; exact hLat.conjAct_smul _
  · have _ : μ.IsHaarMeasure := hHaar; rw [hconj] at hLat
    exact (Subgroup.isMeasureLattice_conjAct_smul_iff (translationVeechGroup α₁) _).mp hLat

end DirectionsAndVeechGroup

/-! ### 4. Stratum-level Veech surfaces and finite-fiber equivalence -/

section VeechSurfaceStratum

/-- A point `x : X` in an $\mathrm{SL}_2(\mathbb{R})$-space is a **Veech surface** if its
stabilizer `MulAction.stabilizer SL(2, ℝ) x` is a finite-covolume measure lattice in
$\mathrm{SL}_2(\mathbb{R})$ for some left Haar measure `μ`. -/
def IsVeechSurface {X : Type*} [MulAction SL(2, ℝ) X] (x : X) : Prop :=
  ∃ μ : Measure SL(2, ℝ), μ.IsHaarMeasure ∧ (MulAction.stabilizer SL(2, ℝ) x).IsMeasureLattice μ

/-- Definitional unfolding of `Dynamics.IsVeechSurface`. -/
lemma isVeechSurface_def {X : Type*} [MulAction SL(2, ℝ) X] (x : X) :
    IsVeechSurface x = (∃ μ : Measure SL(2, ℝ), μ.IsHaarMeasure ∧
      (MulAction.stabilizer SL(2, ℝ) x).IsMeasureLattice μ) := rfl

/-- Characterization of `Dynamics.IsVeechSurface`. -/
@[simp, grind =] lemma isVeechSurface_iff {X : Type*} [MulAction SL(2, ℝ) X] {x : X} :
    IsVeechSurface x ↔ ∃ μ : Measure SL(2, ℝ), μ.IsHaarMeasure ∧
      (MulAction.stabilizer SL(2, ℝ) x).IsMeasureLattice μ := Iff.rfl

/-- $\mathrm{SL}_2(\mathbb{R})$-invariance of `Dynamics.IsVeechSurface`. -/
theorem isVeechSurface_smul_iff {X : Type*} [MulAction SL(2, ℝ) X] (g : SL(2, ℝ)) (x : X) :
    IsVeechSurface (g • x) ↔ IsVeechSurface x := by
  have hstab : MulAction.stabilizer SL(2, ℝ) (g • x) =
      ConjAct.toConjAct g • MulAction.stabilizer SL(2, ℝ) x := by
    ext h; rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv,
      ConjAct.toConjAct_smul, inv_inv, MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff,
      mul_smul, mul_smul, inv_smul_eq_iff]
  constructor <;> rintro ⟨μ, hHaar, hLat⟩ <;> refine ⟨μ, hHaar, ?_⟩
  · have _ : μ.IsHaarMeasure := hHaar; rw [hstab] at hLat
    exact (Subgroup.isMeasureLattice_conjAct_smul_iff _ g).mp hLat
  · have _ : μ.IsHaarMeasure := hHaar; rw [hstab]; exact hLat.conjAct_smul g

/-- Radial scaling invariance of `Dynamics.IsVeechSurface` when the `{r : ℝ // 0 < r}`-action
commutes with the $\mathrm{SL}_2(\mathbb{R})$-action. -/
theorem isVeechSurface_posReal_smul_iff {X : Type*} [MulAction SL(2, ℝ) X]
    [MulAction {r : ℝ // 0 < r} X]
    (hcomm : ∀ (g : SL(2, ℝ)) (r : {r : ℝ // 0 < r}) (x : X), g • (r • x) = r • (g • x))
    (r : {r : ℝ // 0 < r}) (x : X) :
    IsVeechSurface (r • x) ↔ IsVeechSurface x := by
  have hstab : MulAction.stabilizer SL(2, ℝ) (r • x) = MulAction.stabilizer SL(2, ℝ) x := by
    ext g; simp only [MulAction.mem_stabilizer_iff, hcomm g r x]
    exact ⟨fun h ↦ by simpa [inv_smul_smul] using congrArg (r⁻¹ • ·) h, fun h ↦ by rw [h]⟩
  simp only [isVeechSurface_iff, hstab]

/-- **Bridge between stratum Veech surfaces and translation-surface Veech groups.**
If `α : X → TranslationStructure S₀ p₀ κ` is a finite-fiber $\mathrm{SL}_2(\mathbb{R})$-equivariant
moduli map (as in `Dynamics.IsAbelianStratum.surfaceModel`), then `MulAction.stabilizer SL(2, ℝ) x`
has finite index in `translationVeechGroup (α x)`, and hence
`IsVeechSurface x ↔ IsVeechTranslation (α x)`. -/
theorem isVeechSurface_iff_isVeechTranslation
    {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
    [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀]
    {m : ℕ} {p₀ : Fin m → S₀} {κ : Fin m → ℕ} {X : Type*} [MulAction SL(2, ℝ) X]
    (α : X → TranslationStructure S₀ p₀ κ)
    (hfin : ∀ q : TranslationStructure S₀ p₀ κ, {y : X | (α y).IsMarkedDiffeoEquiv q}.Finite)
    (hequiv : ∀ (B : SL(2, ℝ)) (y : X), ∃ β : TranslationStructure S₀ p₀ κ,
      (α y).IsLinearlyDeformedBy B.1 β ∧ (α (B • y)).IsMarkedDiffeoEquiv β)
    (x : X) :
    IsVeechSurface x ↔ IsVeechTranslation (α x) := by
  have _ : SecondCountableTopology SL(2, ℝ) := by
    have _ : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℝ) :=
      inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℝ))
    exact Matrix.SpecialLinearGroup.isClosedEmbedding_val.isInducing.secondCountableTopology
  let S := MulAction.stabilizer SL(2, ℝ) x; let V := translationVeechGroup (α x)
  have hSV : S ≤ V := fun B hB ↦ by
    obtain ⟨β, hβdef, hβeq⟩ := hequiv B x
    rw [MulAction.mem_stabilizer_iff.mp hB] at hβeq; obtain ⟨f, hfp, hfω⟩ := hβeq.symm
    exact ⟨f, hfp, fun z v ↦ (hfω z v).trans (hβdef z v)⟩
  have hrel_fin : S.IsFiniteRelIndex V := by
    let F : Set X := {y : X | (α y).IsMarkedDiffeoEquiv (α x)}
    have hmemF : ∀ B : V, (B : SL(2, ℝ)) • x ∈ F := fun B ↦ by
      obtain ⟨β, hβdef, hβeq⟩ := hequiv (B : SL(2, ℝ)) x; obtain ⟨f, hfp, hfω⟩ := B.2
      exact hβeq.trans ⟨f, hfp, fun z v ↦ (hfω z v).trans (hβdef z v).symm⟩
    let ψ : V ⧸ S.subgroupOf V → F :=
      Quotient.lift (fun B : V ↦ (⟨(B : SL(2, ℝ)) • x, hmemF B⟩ : F)) fun B₁ B₂ h12 ↦
        Subtype.ext <| by
          have hstab : ((B₁ : SL(2, ℝ))⁻¹ * (B₂ : SL(2, ℝ))) • x = x :=
            QuotientGroup.leftRel_apply.mp h12
          rw [mul_smul, inv_smul_eq_iff] at hstab; exact hstab.symm
    have hψ_inj : Function.Injective ψ := fun q₁ q₂ hq ↦ by
      obtain ⟨B₁, rfl⟩ := Quotient.exists_rep q₁; obtain ⟨B₂, rfl⟩ := Quotient.exists_rep q₂
      refine QuotientGroup.eq.mpr ?_
      change ((B₁ : SL(2, ℝ))⁻¹ * (B₂ : SL(2, ℝ))) • x = x
      have hB : (B₁ : SL(2, ℝ)) • x = (B₂ : SL(2, ℝ)) • x := congrArg Subtype.val hq
      rw [mul_smul, ← hB, inv_smul_smul]
    have _ : Finite F := (hfin (α x)).to_subtype
    have _ : Finite (V ⧸ S.subgroupOf V) := Finite.of_injective ψ hψ_inj
    exact ⟨by
      change (S.subgroupOf V).index ≠ 0
      rw [Subgroup.index_ne_zero_iff_finite]; infer_instance⟩
  constructor <;> rintro ⟨μ, hHaar, hLat⟩ <;> refine ⟨μ, hHaar, ?_⟩
  · have _ : μ.IsHaarMeasure := hHaar
    have hLV : V.IsLattice μ := (Subgroup.isLattice_iff_of_isFiniteRelIndex hSV μ).mp hLat.isLattice
    have _ : DiscreteTopology V := hLV.discreteTopology
    have _ : Countable V := V.countable_of_discreteTopology
    have _ : MeasureTheory.HasFundamentalDomain V SL(2, ℝ) μ := hLV.hasFundamentalDomain
    exact (Subgroup.isMeasureLattice_iff_isLattice V μ).mpr
      ⟨inferInstance, (Subgroup.IsLattice.covolume_pos V μ (NeZero.ne μ)).ne', hLV⟩
  · have _ : μ.IsHaarMeasure := hHaar; exact hLat.of_isFiniteRelIndex hSV

/-- Unit-area locus specialization of `Dynamics.isVeechSurface_iff_isVeechTranslation`: for any
`SL(2, ℝ)`-invariant area functional `A : X → ℝ`, a point `x : unitAreaLocus A` is a Veech surface
under `unitAreaSpecialLinearAct A hA_inv` if and only if its translation structure `α x.1` is a
Veech translation surface. -/
theorem isVeechSurface_unitArea_iff_isVeechTranslation
    {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
    [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀]
    {m : ℕ} {p₀ : Fin m → S₀} {κ : Fin m → ℕ} {X : Type*} [MulAction SL(2, ℝ) X]
    {A : X → ℝ} (hA_inv : ∀ (g : SL(2, ℝ)) (y : X), A (g • y) = A y)
    (α : X → TranslationStructure S₀ p₀ κ)
    (hfin : ∀ q : TranslationStructure S₀ p₀ κ, {y : X | (α y).IsMarkedDiffeoEquiv q}.Finite)
    (hequiv : ∀ (B : SL(2, ℝ)) (y : X), ∃ β : TranslationStructure S₀ p₀ κ,
      (α y).IsLinearlyDeformedBy B.1 β ∧ (α (B • y)).IsMarkedDiffeoEquiv β)
    (x : unitAreaLocus A) :
    let instAct : MulAction SL(2, ℝ) (unitAreaLocus A) := unitAreaSpecialLinearAct A hA_inv
    @IsVeechSurface _ instAct x ↔ IsVeechTranslation (α x.1) := by
  intro instAct
  have hstab_eq : @MulAction.stabilizer SL(2, ℝ) _ _ instAct x =
      MulAction.stabilizer SL(2, ℝ) x.1 := by
    ext g
    simp only [MulAction.mem_stabilizer_iff]
    exact ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩
  have h1 : @IsVeechSurface _ instAct x ↔ IsVeechSurface x.1 := by
    simp only [@isVeechSurface_iff _ instAct, isVeechSurface_iff, hstab_eq]
  exact h1.trans (isVeechSurface_iff_isVeechTranslation α hfin hequiv x.1)

end VeechSurfaceStratum

end Dynamics
end
