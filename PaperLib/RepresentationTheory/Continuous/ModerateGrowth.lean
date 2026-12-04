/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.Completion
public import PaperLib.RepresentationTheory.Continuous.StronglyContinuous
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Group Scales and Moderate Growth for Continuous Representations

Symmetric submultiplicative weights (`ContRepresentation.IsGroupScale`) on groups and moderate
polynomial growth (`ContRepresentation.IsModerateGrowth`) for continuous representations on locally
convex spaces, proved under standard Lean axioms:

1. **Group scales (`ContRepresentation.IsGroupScale`)**:
   Closure under homomorphisms, products, suprema, and natural-number powers; concrete scales
   `trivialScale`, `polyAbsScale`, `expAbsScale`, `glOpScale`, and `slOpScale`; and strict
   separation between polynomial and exponential scales on `Multiplicative ℝ`.
2. **Moderate growth (`ContRepresentation.IsModerateGrowth`)**:
   Uniform seminorm polynomial growth bounds in a scale `σ`, characterizations for
   `WithSeminorms`, monotone countable seminorm families, and normed/operator-norm spaces,
   together with permanence under scale domination, trivial and unitary representations,
   homomorphism restriction, invariant submodules on `PolynormableSpace`, and
   `ContRepresentation.Equiv`.
-/

public section

open Filter Set Topology
open scoped BigOperators NNReal

namespace ContRepresentation

/-! ### 1. Group scales -/

section GroupScales

/-- A **group scale** on a group `G` is a symmetric submultiplicative weight `σ : G → ℝ` bounded
below by `1`. -/
structure IsGroupScale {G : Type*} [Group G] (σ : G → ℝ) : Prop where
  /-- Every group element has scale at least `1`. -/
  one_le : ∀ g : G, 1 ≤ σ g
  /-- Submultiplicativity under group multiplication. -/
  mul_le : ∀ g h : G, σ (g * h) ≤ σ g * σ h
  /-- Inversion symmetry `σ g⁻¹ = σ g`. -/
  inv_eq : ∀ g : G, σ g⁻¹ = σ g

/-- Equivalence characterization of `ContRepresentation.IsGroupScale`. -/
@[simp, grind =]
theorem isGroupScale_iff {G : Type*} [Group G] {σ : G → ℝ} :
    IsGroupScale σ ↔
      (∀ g : G, 1 ≤ σ g) ∧ (∀ g h : G, σ (g * h) ≤ σ g * σ h) ∧ (∀ g : G, σ g⁻¹ = σ g) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2⟩⟩

/-- Every value of a group scale is strictly positive. -/
theorem IsGroupScale.pos {G : Type*} [Group G] {σ : G → ℝ} (hσ : IsGroupScale σ) (g : G) :
    0 < σ g :=
  lt_of_lt_of_le zero_lt_one (hσ.one_le g)

/-- Every value of a group scale is nonnegative. -/
theorem IsGroupScale.nonneg {G : Type*} [Group G] {σ : G → ℝ} (hσ : IsGroupScale σ) (g : G) :
    0 ≤ σ g :=
  (hσ.pos g).le

/-- Pulling back a group scale along a group homomorphism preserves `IsGroupScale`. -/
theorem IsGroupScale.of_monoidHom {H G : Type*} [Group H] [Group G] {σ : G → ℝ}
    (φ : H →* G) (hσ : IsGroupScale σ) : IsGroupScale (σ ∘ φ) where
  one_le h := hσ.one_le (φ h)
  mul_le h₁ h₂ := by simpa [Function.comp_apply, map_mul] using hσ.mul_le (φ h₁) (φ h₂)
  inv_eq h := by simpa [Function.comp_apply, map_inv] using hσ.inv_eq (φ h)

/-- The pointwise product of two group scales is a group scale. -/
theorem IsGroupScale.mul {G : Type*} [Group G] {σ₁ σ₂ : G → ℝ}
    (h₁ : IsGroupScale σ₁) (h₂ : IsGroupScale σ₂) :
    IsGroupScale (fun g ↦ σ₁ g * σ₂ g) where
  one_le g := one_le_mul_of_one_le_of_one_le (h₁.one_le g) (h₂.one_le g)
  mul_le g h := by
    calc σ₁ (g * h) * σ₂ (g * h)
        ≤ (σ₁ g * σ₁ h) * (σ₂ g * σ₂ h) :=
          mul_le_mul (h₁.mul_le g h) (h₂.mul_le g h) (h₂.nonneg _)
            (mul_nonneg (h₁.nonneg g) (h₁.nonneg h))
      _ = (σ₁ g * σ₂ g) * (σ₁ h * σ₂ h) := by ring
  inv_eq g := by simp [h₁.inv_eq g, h₂.inv_eq g]

/-- The pointwise maximum of two group scales is a group scale. -/
theorem IsGroupScale.max {G : Type*} [Group G] {σ₁ σ₂ : G → ℝ}
    (h₁ : IsGroupScale σ₁) (h₂ : IsGroupScale σ₂) :
    IsGroupScale (fun g ↦ max (σ₁ g) (σ₂ g)) where
  one_le g := le_max_of_le_left (h₁.one_le g)
  mul_le g h := max_le
    ((h₁.mul_le g h).trans (mul_le_mul (le_max_left _ _) (le_max_left _ _) (h₁.nonneg h)
      (le_max_of_le_left (h₁.nonneg g))))
    ((h₂.mul_le g h).trans (mul_le_mul (le_max_right _ _) (le_max_right _ _) (h₂.nonneg h)
      (le_max_of_le_right (h₂.nonneg g))))
  inv_eq g := by simp [h₁.inv_eq g, h₂.inv_eq g]

/-- Raising a group scale to any natural-number power yields a group scale. -/
theorem IsGroupScale.pow {G : Type*} [Group G] {σ : G → ℝ} (hσ : IsGroupScale σ) (k : ℕ) :
    IsGroupScale (fun g ↦ σ g ^ k) where
  one_le g := one_le_pow₀ (hσ.one_le g)
  mul_le g h := by
    calc σ (g * h) ^ k ≤ (σ g * σ h) ^ k :=
          pow_le_pow_left₀ (hσ.nonneg _) (hσ.mul_le g h) k
      _ = σ g ^ k * σ h ^ k := mul_pow _ _ k
  inv_eq g := by simp [hσ.inv_eq g]

/-- The trivial constant-`1` scale on any type `G`. -/
def trivialScale (G : Type*) : G → ℝ := fun _ ↦ 1

/-- Pointwise evaluation of `ContRepresentation.trivialScale`. -/
@[simp, grind =]
theorem trivialScale_apply (G : Type*) (g : G) : trivialScale G g = 1 := by
  rw [trivialScale]

/-- The trivial scale is a group scale on any group `G`. -/
theorem isGroupScale_trivialScale (G : Type*) [Group G] : IsGroupScale (trivialScale G) where
  one_le _ := by simp
  mul_le _ _ := by simp
  inv_eq _ := rfl

/-- The polynomial additive-value scale `1 + |x|` on `Multiplicative ℝ`. -/
def polyAbsScale (g : Multiplicative ℝ) : ℝ := 1 + |Multiplicative.toAdd g|

/-- Definitional unfolding of `ContRepresentation.polyAbsScale`. -/
theorem polyAbsScale_def :
    polyAbsScale = fun g : Multiplicative ℝ ↦ 1 + |Multiplicative.toAdd g| := by
  funext g; rw [polyAbsScale]

/-- Evaluation of `ContRepresentation.polyAbsScale` on `Multiplicative.ofAdd x`. -/
@[simp, grind =]
theorem polyAbsScale_apply (x : ℝ) : polyAbsScale (Multiplicative.ofAdd x) = 1 + |x| := by
  rw [polyAbsScale_def]; simp

/-- `polyAbsScale` is a group scale on `Multiplicative ℝ`. -/
theorem isGroupScale_polyAbsScale : IsGroupScale polyAbsScale where
  one_le g := by simp [polyAbsScale_def, abs_nonneg]
  mul_le g h := by
    simp only [polyAbsScale_def, toAdd_mul]
    have htri : |Multiplicative.toAdd g + Multiplicative.toAdd h| ≤
        |Multiplicative.toAdd g| + |Multiplicative.toAdd h| := abs_add_le _ _
    have hmul : 0 ≤ |Multiplicative.toAdd g| * |Multiplicative.toAdd h| := by positivity
    linarith
  inv_eq g := by simp [polyAbsScale_def]

/-- The exponential additive-value scale `exp |x|` on `Multiplicative ℝ`. -/
noncomputable def expAbsScale (g : Multiplicative ℝ) : ℝ :=
  Real.exp |Multiplicative.toAdd g|

/-- Definitional unfolding of `ContRepresentation.expAbsScale`. -/
theorem expAbsScale_def :
    expAbsScale = fun g : Multiplicative ℝ ↦ Real.exp |Multiplicative.toAdd g| := by
  funext g; rw [expAbsScale]

/-- Evaluation of `ContRepresentation.expAbsScale` on `Multiplicative.ofAdd x`. -/
@[simp, grind =]
theorem expAbsScale_apply (x : ℝ) : expAbsScale (Multiplicative.ofAdd x) = Real.exp |x| := by
  rw [expAbsScale_def]; simp

/-- `expAbsScale` is a group scale on `Multiplicative ℝ`. -/
theorem isGroupScale_expAbsScale : IsGroupScale expAbsScale where
  one_le g := by rw [expAbsScale_def]; exact Real.one_le_exp (abs_nonneg _)
  mul_le g h := by
    simp only [expAbsScale_def, toAdd_mul, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (abs_add_le _ _)
  inv_eq g := by simp [expAbsScale_def]

/-- The symmetric Euclidean operator-norm scale `max ‖g‖ ‖g⁻¹‖` on `GL (Fin n) ℝ`. -/
noncomputable def glOpScale {n : ℕ} (g : Matrix.GeneralLinearGroup (Fin n) ℝ) : ℝ :=
  max ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (g : Matrix (Fin n) (Fin n) ℝ))‖
    ‖LinearMap.toContinuousLinearMap
      (Matrix.toEuclideanLin ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) :
        Matrix (Fin n) (Fin n) ℝ))‖

/-- Definitional unfolding of `ContRepresentation.glOpScale`. -/
theorem glOpScale_def {n : ℕ} (g : Matrix.GeneralLinearGroup (Fin n) ℝ) :
    glOpScale g =
      max ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (g : Matrix (Fin n) (Fin n) ℝ))‖
        ‖LinearMap.toContinuousLinearMap
          (Matrix.toEuclideanLin ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) :
            Matrix (Fin n) (Fin n) ℝ))‖ := by
  rw [glOpScale]

private lemma glToEuclideanCLM_one (n : ℕ) :
    LinearMap.toContinuousLinearMap
      (Matrix.toEuclideanLin ((1 : Matrix.GeneralLinearGroup (Fin n) ℝ) :
        Matrix (Fin n) (Fin n) ℝ)) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
  ext x i
  simp [Matrix.toEuclideanLin_eq_toLin_orthonormal]

private lemma glToEuclideanCLM_mul {n : ℕ} (g h : Matrix.GeneralLinearGroup (Fin n) ℝ) :
    LinearMap.toContinuousLinearMap
      (Matrix.toEuclideanLin ((g * h : Matrix.GeneralLinearGroup (Fin n) ℝ) :
        Matrix (Fin n) (Fin n) ℝ)) =
    (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (g : Matrix (Fin n) (Fin n) ℝ))).comp
      (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (h : Matrix (Fin n) (Fin n) ℝ))) := by
  ext x i
  simp [Matrix.toEuclideanLin_eq_toLin_orthonormal,
    Matrix.toLin_mul (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis]

/-- `glOpScale` is a group scale on `GL (Fin n) ℝ` whenever `n ≠ 0`. -/
theorem isGroupScale_glOpScale {n : ℕ} [NeZero n] :
    IsGroupScale (@glOpScale n) where
  one_le g := by
    rw [glOpScale_def]
    let A := LinearMap.toContinuousLinearMap
      (Matrix.toEuclideanLin (g : Matrix (Fin n) (Fin n) ℝ))
    let B := LinearMap.toContinuousLinearMap
      (Matrix.toEuclideanLin ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) :
        Matrix (Fin n) (Fin n) ℝ))
    have hcomp : A.comp B = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
      rw [← glToEuclideanCLM_mul, mul_inv_cancel, glToEuclideanCLM_one]
    have hnt : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
      let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
      refine ⟨⟨EuclideanSpace.single i₀ 1, 0, fun h ↦ ?_⟩⟩
      have hi := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i₀) h
      simp at hi
    have h1 : (1 : ℝ) ≤ ‖A‖ * ‖B‖ := by
      calc (1 : ℝ) = ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))‖ := by
            simp [ContinuousLinearMap.norm_id]
        _ = ‖A.comp B‖ := by rw [hcomp]
        _ ≤ ‖A‖ * ‖B‖ := ContinuousLinearMap.opNorm_comp_le A B
    have hm : ‖A‖ * ‖B‖ ≤ max ‖A‖ ‖B‖ * max ‖A‖ ‖B‖ :=
      mul_le_mul (le_max_left _ _) (le_max_right _ _) (norm_nonneg _)
        (le_max_of_le_left (norm_nonneg _))
    have hmax_nn : 0 ≤ max ‖A‖ ‖B‖ := le_max_of_le_left (norm_nonneg A)
    change 1 ≤ max ‖A‖ ‖B‖
    nlinarith
  mul_le g h := by
    simp only [glOpScale_def]
    let φ (x : Matrix.GeneralLinearGroup (Fin n) ℝ) :=
      LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (x : Matrix (Fin n) (Fin n) ℝ))
    refine max_le ?_ ?_
    · calc ‖φ (g * h)‖ = ‖(φ g).comp (φ h)‖ := by
            rw [show φ (g * h) = (φ g).comp (φ h) from glToEuclideanCLM_mul g h]
        _ ≤ ‖φ g‖ * ‖φ h‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ max ‖φ g‖ ‖φ g⁻¹‖ * max ‖φ h‖ ‖φ h⁻¹‖ :=
          mul_le_mul (le_max_left _ _) (le_max_left _ _) (norm_nonneg _)
            (le_max_of_le_left (norm_nonneg _))
    · have hinv : (g * h)⁻¹ = h⁻¹ * g⁻¹ := mul_inv_rev g h
      calc ‖φ (g * h)⁻¹‖ = ‖(φ h⁻¹).comp (φ g⁻¹)‖ := by
            rw [hinv, show φ (h⁻¹ * g⁻¹) = (φ h⁻¹).comp (φ g⁻¹) from glToEuclideanCLM_mul h⁻¹ g⁻¹]
        _ ≤ ‖φ h⁻¹‖ * ‖φ g⁻¹‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ = ‖φ g⁻¹‖ * ‖φ h⁻¹‖ := mul_comm _ _
        _ ≤ max ‖φ g‖ ‖φ g⁻¹‖ * max ‖φ h‖ ‖φ h⁻¹‖ :=
          mul_le_mul (le_max_right _ _) (le_max_right _ _) (norm_nonneg _)
            (le_max_of_le_right (norm_nonneg _))
  inv_eq g := by
    simp only [glOpScale_def, inv_inv]
    exact max_comm _ _

/-- The symmetric Euclidean operator-norm scale on `SL (Fin n) ℝ`, pulled back from
`GL (Fin n) ℝ`. -/
noncomputable def slOpScale {n : ℕ} (g : Matrix.SpecialLinearGroup (Fin n) ℝ) : ℝ :=
  glOpScale g.toGL

/-- Definitional unfolding of `ContRepresentation.slOpScale`. -/
theorem slOpScale_def {n : ℕ} (g : Matrix.SpecialLinearGroup (Fin n) ℝ) :
    slOpScale g = glOpScale g.toGL := by
  rw [slOpScale]

/-- `slOpScale` is a group scale on `SL (Fin n) ℝ` whenever `n ≠ 0`. -/
theorem isGroupScale_slOpScale {n : ℕ} [NeZero n] :
    IsGroupScale (@slOpScale n) := by
  have h : @slOpScale n = @glOpScale n ∘ Matrix.SpecialLinearGroup.toGL := funext slOpScale_def
  rw [h]
  exact isGroupScale_glOpScale.of_monoidHom Matrix.SpecialLinearGroup.toGL

/-- Pointwise domination `polyAbsScale g ≤ expAbsScale g` on `Multiplicative ℝ`. -/
theorem polyAbsScale_le_expAbsScale (g : Multiplicative ℝ) :
    polyAbsScale g ≤ expAbsScale g := by
  simpa [polyAbsScale_def, expAbsScale_def, add_comm] using
    Real.add_one_le_exp |Multiplicative.toAdd g|

/-- `expAbsScale` strictly dominates all polynomial powers of `polyAbsScale` on
`Multiplicative ℝ`. -/
theorem not_exists_expAbsScale_le_polyAbsScale :
    ¬ ∃ (C : ℝ) (N : ℕ), 0 < C ∧
      ∀ g : Multiplicative ℝ, expAbsScale g ≤ C * (polyAbsScale g) ^ N := by
  rintro ⟨C, N, -, hle⟩
  have hlim : Tendsto (fun x : ℝ ↦ (1 + x) ^ N * Real.exp (-x)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun y : ℝ ↦ y ^ N * Real.exp (-y)) atTop (𝓝 0) :=
      Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero N
    have hshift := hpow.comp (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id)
    simpa only [mul_zero] using (hshift.const_mul (Real.exp 1)).congr'
      (Eventually.of_forall fun x ↦ by
        simp only [Function.comp_apply, id_eq]
        rw [show Real.exp 1 * ((1 + x) ^ N * Real.exp (-(1 + x))) =
            (1 + x) ^ N * (Real.exp 1 * Real.exp (-(1 + x))) by ring,
          ← Real.exp_add, show (1 : ℝ) + -(1 + x) = -x by ring])
  have hbound : ∀ x : ℝ, 0 ≤ x → (1 : ℝ) ≤ C * ((1 + x) ^ N * Real.exp (-x)) := by
    intro x hx
    have hxle := hle (Multiplicative.ofAdd x)
    simp only [expAbsScale_apply, polyAbsScale_apply, abs_of_nonneg hx] at hxle
    calc (1 : ℝ) = Real.exp x * Real.exp (-x) := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      _ ≤ (C * (1 + x) ^ N) * Real.exp (-x) :=
          mul_le_mul_of_nonneg_right hxle (Real.exp_pos _).le
      _ = C * ((1 + x) ^ N * Real.exp (-x)) := by ring
  have hzero : Tendsto (fun x : ℝ ↦ C * ((1 + x) ^ N * Real.exp (-x))) atTop (𝓝 0) := by
    simpa [mul_zero] using hlim.const_mul C
  obtain ⟨x, hxlt, hx0⟩ := (hzero.eventually (Iio_mem_nhds one_pos) |>.and
    (eventually_ge_atTop (0 : ℝ))).exists
  linarith [hbound x hx0, hxlt]

end GroupScales

/-! ### 2. Moderate growth -/

section ModerateGrowth

/-- A continuous representation `π : ContRepresentation 𝕜 G V` has **moderate growth** relative to
a scale `σ : G → ℝ` if for every continuous seminorm `q` on `V`, there exist a continuous seminorm
`r`, `C > 0`, and `N : ℕ` with `q (π g v) ≤ C * (σ g) ^ N * r v` for all `g : G` and `v : V`. -/
def IsModerateGrowth {𝕜 G V : Type*} [NormedField 𝕜] [Monoid G] [AddCommGroup V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [Module 𝕜 V]
    (π : ContRepresentation 𝕜 G V) (σ : G → ℝ) : Prop :=
  ∀ q : Seminorm 𝕜 V, Continuous q →
    ∃ (r : Seminorm 𝕜 V), Continuous r ∧ ∃ (C : ℝ) (N : ℕ), 0 < C ∧
      ∀ (g : G) (v : V), q (π g v) ≤ C * (σ g) ^ N * r v

/-- Definitional unfolding of `ContRepresentation.IsModerateGrowth`. -/
@[simp, grind =]
theorem isModerateGrowth_iff {𝕜 G V : Type*} [NormedField 𝕜] [Monoid G] [AddCommGroup V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [Module 𝕜 V]
    (π : ContRepresentation 𝕜 G V) (σ : G → ℝ) :
    π.IsModerateGrowth σ ↔
      ∀ q : Seminorm 𝕜 V, Continuous q →
        ∃ (r : Seminorm 𝕜 V), Continuous r ∧ ∃ (C : ℝ) (N : ℕ), 0 < C ∧
          ∀ (g : G) (v : V), q (π g v) ≤ C * (σ g) ^ N * r v :=
  Iff.rfl

/-- Characterization of `IsModerateGrowth` on a generating seminorm family `WithSeminorms p`
when `∀ g, 1 ≤ σ g`. -/
theorem isModerateGrowth_iff_withSeminorms {𝕜 G V ι : Type*} [NontriviallyNormedField 𝕜]
    [Monoid G] [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [Module 𝕜 V]
    {p : SeminormFamily 𝕜 V ι} (hp : WithSeminorms p)
    (π : ContRepresentation 𝕜 G V) {σ : G → ℝ} (hσ : ∀ g : G, 1 ≤ σ g) :
    π.IsModerateGrowth σ ↔
      ∀ i : ι, ∃ (s : Finset ι) (C : ℝ) (N : ℕ), 0 < C ∧
        ∀ (g : G) (v : V), p i (π g v) ≤ C * (σ g) ^ N * (s.sup p) v := by
  classical
  constructor
  · intro h i
    obtain ⟨r, hr, C, N, hC, hbound⟩ := h (p i) (hp.continuous_seminorm i)
    obtain ⟨s, c, _, hrc⟩ := Seminorm.bound_of_continuous hp r hr
    refine ⟨s, C * max (c : ℝ) 1, N, by positivity, fun g v ↦ ?_⟩
    have hcn : 0 ≤ C * σ g ^ N := mul_nonneg hC.le (pow_nonneg (zero_le_one.trans (hσ g)) N)
    calc p i (π g v) ≤ C * σ g ^ N * r v := hbound g v
      _ ≤ C * σ g ^ N * ((c : ℝ) * (s.sup p) v) := mul_le_mul_of_nonneg_left (hrc v) hcn
      _ ≤ C * σ g ^ N * (max (c : ℝ) 1 * (s.sup p) v) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (apply_nonneg _ _)) hcn
      _ = (C * max (c : ℝ) 1) * σ g ^ N * (s.sup p) v := by ring
  · intro h q hq
    obtain ⟨t, c, _, hqt⟩ := Seminorm.bound_of_continuous hp q hq
    choose s C N hC hs using h
    refine ⟨(t.biUnion s).sup p, Seminorm.continuous_finsetSup fun _ _ ↦ hp.continuous_seminorm _,
      max (c : ℝ) 1 * (∑ i ∈ t, C i) + 1, t.sup N, ?_, fun g v ↦ ?_⟩
    · have hsum_nn : 0 ≤ ∑ i ∈ t, C i := Finset.sum_nonneg fun i _ ↦ (hC i).le
      positivity
    have hsum_apply : ∀ (u : Finset ι) (x : V), (∑ i ∈ u, p i) x = ∑ i ∈ u, p i x := by
      intro u x
      induction u using Finset.induction with
      | empty => simp
      | @insert a u ha ih =>
        rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]
    have hsum : (t.sup p) (π g v) ≤ ∑ i ∈ t, p i (π g v) := by
      simpa only [hsum_apply t (π g v)] using Seminorm.finset_sup_le_sum p t (π g v)
    have hitem : ∑ i ∈ t, p i (π g v) ≤
        (∑ i ∈ t, C i) * σ g ^ (t.sup N) * ((t.biUnion s).sup p) v := by
      calc ∑ i ∈ t, p i (π g v)
          ≤ ∑ i ∈ t, C i * σ g ^ N i * ((s i).sup p) v :=
            Finset.sum_le_sum fun i _ ↦ hs i g v
        _ ≤ ∑ i ∈ t, C i * σ g ^ (t.sup N) * ((t.biUnion s).sup p) v := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hpow : σ g ^ N i ≤ σ g ^ (t.sup N) :=
              pow_le_pow_right₀ (hσ g) (Finset.le_sup hi)
            have hmono : (s i).sup p ≤ (t.biUnion s).sup p :=
              Finset.sup_mono (Finset.subset_biUnion_of_mem s hi)
            have hsup : ((s i).sup p) v ≤ ((t.biUnion s).sup p) v := hmono v
            exact mul_le_mul (mul_le_mul_of_nonneg_left hpow (hC i).le) hsup (apply_nonneg _ _)
              (mul_nonneg (hC i).le (pow_nonneg (zero_le_one.trans (hσ g)) (t.sup N)))
        _ = (∑ i ∈ t, C i) * σ g ^ (t.sup N) * ((t.biUnion s).sup p) v := by
            rw [← Finset.sum_mul, ← Finset.sum_mul]
    have hpow_ge : 1 ≤ σ g ^ (t.sup N) := one_le_pow₀ (hσ g)
    have hsum_nn : 0 ≤ ∑ i ∈ t, C i := Finset.sum_nonneg fun i _ ↦ (hC i).le
    have hr_nn : 0 ≤ σ g ^ (t.sup N) * ((t.biUnion s).sup p) v :=
      mul_nonneg (zero_le_one.trans hpow_ge) (apply_nonneg _ _)
    calc q (π g v) ≤ (c : ℝ) * (t.sup p) (π g v) := hqt (π g v)
      _ ≤ (c : ℝ) * ((∑ i ∈ t, C i) * σ g ^ (t.sup N) * ((t.biUnion s).sup p) v) :=
          mul_le_mul_of_nonneg_left (hsum.trans hitem) c.coe_nonneg
      _ ≤ max (c : ℝ) 1 * ((∑ i ∈ t, C i) * σ g ^ (t.sup N) * ((t.biUnion s).sup p) v) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _)
            (mul_nonneg (mul_nonneg hsum_nn (zero_le_one.trans hpow_ge)) (apply_nonneg _ _))
      _ = (max (c : ℝ) 1 * (∑ i ∈ t, C i)) * (σ g ^ (t.sup N) * ((t.biUnion s).sup p) v) := by
          ring
      _ ≤ (max (c : ℝ) 1 * (∑ i ∈ t, C i) + 1) *
            (σ g ^ (t.sup N) * ((t.biUnion s).sup p) v) :=
          mul_le_mul_of_nonneg_right (by linarith) hr_nn
      _ = (max (c : ℝ) 1 * (∑ i ∈ t, C i) + 1) * σ g ^ (t.sup N) *
            ((t.biUnion s).sup p) v := by ring

/-- Characterization of `IsModerateGrowth` on a countable monotone seminorm family. -/
theorem isModerateGrowth_iff_monotone {𝕜 G V : Type*} [NontriviallyNormedField 𝕜]
    [Monoid G] [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [Module 𝕜 V]
    {p : ℕ → Seminorm 𝕜 V} (hp : WithSeminorms p) (hmono : Monotone p)
    (π : ContRepresentation 𝕜 G V) {σ : G → ℝ} (hσ : ∀ g : G, 1 ≤ σ g) :
    π.IsModerateGrowth σ ↔
      ∀ k : ℕ, ∃ (m : ℕ) (C : ℝ) (N : ℕ), 0 < C ∧
        ∀ (g : G) (v : V), p k (π g v) ≤ C * (σ g) ^ N * p m v := by
  rw [isModerateGrowth_iff_withSeminorms hp π hσ]
  constructor
  · intro h k
    obtain ⟨s, C, N, hC, hs⟩ := h k
    refine ⟨s.sup id, C, N, hC, fun g v ↦ (hs g v).trans ?_⟩
    have hsup : (s.sup p) v ≤ p (s.sup id) v :=
      (Finset.sup_le fun i hi ↦ hmono (Finset.le_sup (f := id) hi) : s.sup p ≤ p (s.sup id)) v
    exact mul_le_mul_of_nonneg_left hsup
      (mul_nonneg hC.le (pow_nonneg (zero_le_one.trans (hσ g)) N))
  · intro h k
    obtain ⟨m, C, N, hC, hm⟩ := h k
    refine ⟨{m}, C, N, hC, fun g v ↦ ?_⟩
    simpa using hm g v

/-- On a normed space over a nontrivially normed field, `IsModerateGrowth` reduces to a single
norm bound `‖π g v‖ ≤ C * (σ g) ^ N * ‖v‖`. -/
theorem isModerateGrowth_iff_normedSpace {𝕜 G V : Type*} [NontriviallyNormedField 𝕜]
    [Monoid G] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    (π : ContRepresentation 𝕜 G V) {σ : G → ℝ} (hσ : ∀ g : G, 1 ≤ σ g) :
    π.IsModerateGrowth σ ↔
      ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ (g : G) (v : V), ‖π g v‖ ≤ C * (σ g) ^ N * ‖v‖ := by
  have hp : WithSeminorms (fun _ : Unit ↦ normSeminorm 𝕜 V) := norm_withSeminorms 𝕜 V
  rw [isModerateGrowth_iff_withSeminorms hp π hσ]
  constructor
  · intro h
    obtain ⟨s, C, N, hC, hs⟩ := h ()
    refine ⟨C, N, hC, fun g v ↦ (hs g v).trans ?_⟩
    have hsup : (s.sup fun _ : Unit ↦ normSeminorm 𝕜 V) v ≤ ‖v‖ :=
      (Finset.sup_le fun _ _ ↦ le_rfl : (s.sup fun _ : Unit ↦ normSeminorm 𝕜 V) ≤
        normSeminorm 𝕜 V) v
    exact mul_le_mul_of_nonneg_left hsup
      (mul_nonneg hC.le (pow_nonneg (zero_le_one.trans (hσ g)) N))
  · rintro ⟨C, N, hC, hbound⟩ _
    refine ⟨{()}, C, N, hC, fun g v ↦ ?_⟩
    simpa using hbound g v

/-- On a normed space over a nontrivially normed field, `IsModerateGrowth` is equivalent to
operator-norm polynomial growth `‖π g‖ ≤ C * (σ g) ^ N`. -/
theorem isModerateGrowth_iff_opNorm {𝕜 G V : Type*} [NontriviallyNormedField 𝕜]
    [Monoid G] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    (π : ContRepresentation 𝕜 G V) {σ : G → ℝ} (hσ : ∀ g : G, 1 ≤ σ g) :
    π.IsModerateGrowth σ ↔
      ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ g : G, ‖π g‖ ≤ C * (σ g) ^ N := by
  rw [isModerateGrowth_iff_normedSpace π hσ]
  refine ⟨fun ⟨C, N, hC, h⟩ ↦ ⟨C, N, hC, fun g ↦
    ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg hC.le (pow_nonneg (zero_le_one.trans (hσ g)) N)) (h g)⟩,
    fun ⟨C, N, hC, h⟩ ↦ ⟨C, N, hC, fun g v ↦
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (h g) (norm_nonneg v))⟩⟩

/-- Passing to a polynomially larger scale preserves `IsModerateGrowth`. -/
theorem IsModerateGrowth.mono_scale {𝕜 G V : Type*} [NormedField 𝕜] [Monoid G]
    [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [Module 𝕜 V]
    {π : ContRepresentation 𝕜 G V} {σ₁ σ₂ : G → ℝ}
    (hπ : π.IsModerateGrowth σ₁) (h1 : ∀ g : G, 0 ≤ σ₁ g)
    {C₀ : ℝ} {k : ℕ} (hC₀ : 0 < C₀) (hle : ∀ g : G, σ₁ g ≤ C₀ * (σ₂ g) ^ k) :
    π.IsModerateGrowth σ₂ := by
  intro q hq
  obtain ⟨r, hr, C, N, hC, hb⟩ := hπ q hq
  refine ⟨r, hr, C * C₀ ^ N, k * N, by positivity, fun g v ↦ (hb g v).trans ?_⟩
  have hpow : σ₁ g ^ N ≤ (C₀ * σ₂ g ^ k) ^ N := pow_le_pow_left₀ (h1 g) (hle g) N
  rw [mul_pow, ← pow_mul] at hpow
  calc C * σ₁ g ^ N * r v
      ≤ C * (C₀ ^ N * σ₂ g ^ (k * N)) * r v :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC.le) (apply_nonneg r v)
    _ = C * C₀ ^ N * σ₂ g ^ (k * N) * r v := by ring

/-- The trivial representation has moderate growth for any scale. -/
theorem isModerateGrowth_trivial {𝕜 G V : Type*} [NormedField 𝕜] [Monoid G]
    [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [Module 𝕜 V]
    (σ : G → ℝ) : (ContRepresentation.trivial 𝕜 G V).IsModerateGrowth σ := by
  intro q hq
  refine ⟨q, hq, 1, 0, one_pos, fun g v ↦ ?_⟩
  simp

/-- Every unitary representation has moderate growth for any scale. -/
theorem IsUnitary.isModerateGrowth {𝕜 G H : Type*} [RCLike 𝕜] [Monoid G]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {π : ContRepresentation 𝕜 G H}
    (hπ : π.IsUnitary) (σ : G → ℝ) : π.IsModerateGrowth σ := by
  intro q hq
  obtain ⟨C, hC, hq_le⟩ := Seminorm.bound_of_continuous_normedSpace q hq
  refine ⟨normSeminorm 𝕜 H, continuous_norm, C, 0, hC, fun g v ↦ ?_⟩
  simpa [hπ.norm_map g v] using hq_le (π g v)

/-- Restricting a moderate-growth representation along a monoid homomorphism `φ : H →* G`
yields moderate growth for the pulled-back scale `σ ∘ φ`. -/
theorem IsModerateGrowth.restrict {𝕜 H G V : Type*} [NormedField 𝕜] [Monoid H] [Monoid G]
    [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [Module 𝕜 V]
    {π : ContRepresentation 𝕜 G V} {σ : G → ℝ} (hπ : π.IsModerateGrowth σ) (φ : H →* G) :
    (π.restrict φ).IsModerateGrowth (σ ∘ φ) := by
  intro q hq
  obtain ⟨r, hr, C, N, hC, hb⟩ := hπ q hq
  exact ⟨r, hr, C, N, hC, fun h v ↦ hb (φ h) v⟩

/-- Passing to an invariant submodule of a `PolynormableSpace` preserves moderate growth. -/
theorem IsModerateGrowth.subrepresentation {𝕜 G V : Type*} [NontriviallyNormedField 𝕜]
    [Monoid G] [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [Module 𝕜 V]
    [PolynormableSpace 𝕜 V] {π : ContRepresentation 𝕜 G V} {σ : G → ℝ}
    (hπ : π.IsModerateGrowth σ) (W : Submodule 𝕜 V) (hW : ∀ g, ∀ w ∈ W, π g w ∈ W) :
    (π.subrepresentation W hW).IsModerateGrowth σ := by
  let p0 : SeminormFamily 𝕜 V {q : Seminorm 𝕜 V // Continuous q} := fun q ↦ q.1
  have hp0 : WithSeminorms p0 := PolynormableSpace.withSeminorms 𝕜 V
  have hpW : WithSeminorms (p0.comp W.subtype) := W.subtype.withSeminorms_induced hp0
  intro q hq
  obtain ⟨t, c, _, hqt⟩ := Seminorm.bound_of_continuous hpW q hq
  let Q : Seminorm 𝕜 V := t.sup p0
  have hQ_cont : Continuous Q := Seminorm.continuous_finsetSup fun s _ ↦ s.2
  obtain ⟨R, hR_cont, C, N, hC, hbound⟩ := hπ Q hQ_cont
  refine ⟨R.comp W.subtype, hR_cont.comp continuous_subtype_val, max (c : ℝ) 1 * C, N,
    by positivity, fun g w ↦ ?_⟩
  have hQeq : (t.sup (p0.comp W.subtype)) ((π.subrepresentation W hW) g w) = Q (π g (w : V)) := by
    rw [← SeminormFamily.finset_sup_comp, Seminorm.comp_apply]
    change (t.sup p0) (((π.subrepresentation W hW) g w : W) : V) = Q (π g (w : V))
    rw [coe_subrepresentation_apply]
  calc q ((π.subrepresentation W hW) g w)
      ≤ (c : ℝ) * (t.sup (p0.comp W.subtype)) ((π.subrepresentation W hW) g w) := hqt _
    _ = (c : ℝ) * Q (π g (w : V)) := by rw [hQeq]
    _ ≤ max (c : ℝ) 1 * Q (π g (w : V)) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (apply_nonneg Q _)
    _ ≤ max (c : ℝ) 1 * (C * σ g ^ N * R (w : V)) :=
        mul_le_mul_of_nonneg_left (hbound g w) (le_max_of_le_right zero_le_one)
    _ = (max (c : ℝ) 1 * C) * σ g ^ N * (R.comp W.subtype) w := by
        rw [Seminorm.comp_apply, Submodule.coe_subtype]; ring

private lemma isModerateGrowth_of_equiv {𝕜 G V W : Type*} [NormedField 𝕜] [Monoid G]
    [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [Module 𝕜 V]
    [AddCommGroup W] [TopologicalSpace W] [IsTopologicalAddGroup W] [Module 𝕜 W]
    {π : ContRepresentation 𝕜 G V} {ρ : ContRepresentation 𝕜 G W} (e : π.Equiv ρ)
    {σ : G → ℝ} (hπ : π.IsModerateGrowth σ) : ρ.IsModerateGrowth σ := by
  intro q hq
  obtain ⟨r, hr, C, N, hC, hb⟩ := hπ (q.comp e.toContinuousLinearMap.toLinearMap)
    (hq.comp e.toContinuousLinearEquiv.continuous)
  refine ⟨r.comp e.toContinuousLinearEquiv.symm.toLinearMap,
    hr.comp e.toContinuousLinearEquiv.symm.continuous, C, N, hC, fun g w ↦ ?_⟩
  have hrew : q (ρ g w) =
      (q.comp e.toContinuousLinearMap.toLinearMap) (π g (e.toContinuousLinearEquiv.symm w)) := by
    simp only [Seminorm.comp_apply, ContinuousLinearMap.coe_coe]
    have hi := congrArg (fun T : V →L[𝕜] W ↦ T (e.toContinuousLinearEquiv.symm w))
      (e.isIntertwining g)
    simpa [ContinuousLinearEquiv.apply_symm_apply] using congrArg q hi.symm
  rw [hrew]
  exact hb g (e.toContinuousLinearEquiv.symm w)

/-- Moderate growth is invariant under continuous linear representation equivalences. -/
theorem Equiv.isModerateGrowth_iff {𝕜 G V W : Type*} [NormedField 𝕜] [Monoid G]
    [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [Module 𝕜 V]
    [AddCommGroup W] [TopologicalSpace W] [IsTopologicalAddGroup W] [Module 𝕜 W]
    {π : ContRepresentation 𝕜 G V} {ρ : ContRepresentation 𝕜 G W} (e : π.Equiv ρ)
    (σ : G → ℝ) : π.IsModerateGrowth σ ↔ ρ.IsModerateGrowth σ :=
  ⟨isModerateGrowth_of_equiv e, isModerateGrowth_of_equiv e.symm⟩

end ModerateGrowth

end ContRepresentation
