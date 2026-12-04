module

public import PaperLib.LowDimTopology.DehnSurgery.FramingChange
public import TauCeti.LowDimTopology.DehnSurgery.LensSpace
public import TauCeti.LowDimTopology.Heegaard.DehnFilling
public import TauCeti.LowDimTopology.SolidTorusNeighborhood.Orientation
public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.Basic
import PaperLib.LowDimTopology.ThreeManifold.SolidTorusNeighborhood.Automorphism
import PaperLib.LowDimTopology.Heegaard.Splitting
import TauCeti.LowDimTopology.DehnSurgery.Unknot
import TauCeti.LowDimTopology.DehnSurgery.Uniqueness
import TauCeti.LowDimTopology.DehnSurgery.Slope
import TauCeti.LowDimTopology.DehnSurgery.Framing
import TauCeti.LowDimTopology.DehnSurgery.Filling
import TauCeti.LowDimTopology.Heegaard.LensSpace.Splitting
import TauCeti.LowDimTopology.Heegaard.LensSpace.Embedding
import TauCeti.LowDimTopology.SolidTorusNeighborhood.Basic
import TauCeti.LowDimTopology.SolidTorusNeighborhood.MatrixAction
import TauCeti.Topology.Circle.MatrixAction
import TauCeti.Topology.Circle.Loop
import TauCeti.Analysis.Complex.Euclidean.Four
import TauCeti.Analysis.Complex.RootsOfUnity.Circle
import TauCeti.AlgebraicTopology.UniversalCover.LensSpace.Basic
import TauCeti.AlgebraicTopology.UniversalCover.LensSpace.FundamentalGroup
import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup
import TauCeti.AlgebraicTopology.FundamentalGroup.Product
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Basic
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.Geometry.Sphere.LinearIsometry
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Coprime
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Solid-Torus Gluing Equivalence and Lens-Space Classification Bridge

This module develops the algebraic and topological bridge between `GL₂(ℤ)` solid-torus-to-solid-
torus gluing matrices, framing changes on solid-torus neighborhoods, and the homeomorphism
symmetries of 3-dimensional lens spaces `L(p, q)` under standard Lean axioms.

## Main declarations

* `SolidTorusGluingEquiv`, `equivalence_solidTorusGluingEquiv`, `solidTorusGluingEquiv_one_iff`:
  double-coset-and-inversion equivalence relation on `GL₂(ℤ)` modulo the meridian parabolic subgroup
  `PaperLib.LowDimTopology.SolidTorus.meridianParabolic`.
* `glMatrixOfCoprime`, `solidTorusGluingEquiv_iff_zmod`,
  `solidTorusGluingEquiv_glMatrixOfCoprime_iff`: coprime gluing matrix representing
  `Prod.swap ∘ torusGluing p q s t h` and the complete modular classification
  `q₂ ≡ ±q₁` or `q₁ q₂ ≡ ±1 (mod |p|)`.
* `lensSpaceScaleHomeomorph`, `lensSpaceSwapHomeomorph`, `lensSpaceInvHomeomorph`,
  `lensSlope_inverseModP_gluingEquiv`: orientation-preserving homeomorphism
  `L(p, q) ≃ₜ L(p, q⁻¹)` together with the corresponding gluing-matrix equivalence.
* `conjSndComplexProd`, `lensSpaceConjSndHomeomorph`, `lensSlope_negation_orientationReverse`,
  `nonempty_homeomorph_lensSpace_of_zmod_pm_inv`: orientation-reversing homeomorphism
  `L(p, q) ≃ₜ L(p, -q)`, core orientation reversal and slope negation under `SolidTorus.conjDisc`,
  and the combined topological consequence of the modular classification.
* `lensSpaceOneZeroHomeomorphSphereThree`, `unknotMeridianSurgery_sphereThree_witness`,
  `unknotZeroSurgery_circleProdSphere_witness`, `lensSpaceTwoOneHomeomorphRealProjectiveThree`,
  `unknotTwoSurgery_realProjectiveThree_witness`, `lensSpace_seven_two_four_homeomorph`,
  `not_solidTorusGluingEquiv_five_one_two`, `isEmpty_homeomorph_lensSpace_two_three`:
  explicit low-order realizations (`S³`, `S¹ × S²`, `ℝP³`) and positive/negative witnesses.
-/

public section

namespace LowDimTopology.LensHeegaardSplittingInterop

open scoped Matrix Real
open CategoryTheory Metric Set TauCeti

/-! ### Section 1: Algebraic `GL₂(ℤ)` solid-torus gluing equivalence -/

/-- Two boundary gluing matrices `A₁, A₂ ∈ GL₂(ℤ)` between solid tori are equivalent if `A₂` lies in
the double coset of `A₁` or `A₁⁻¹` modulo the meridian-preserving parabolic subgroup
`PaperLib.LowDimTopology.SolidTorus.meridianParabolic` (upper-triangular matrices in `GL₂(ℤ)`). -/
def SolidTorusGluingEquiv (A₁ A₂ : GL (Fin 2) ℤ) : Prop :=
  ∃ B₁ ∈ PaperLib.LowDimTopology.SolidTorus.meridianParabolic,
    ∃ B₂ ∈ PaperLib.LowDimTopology.SolidTorus.meridianParabolic,
      A₂ = B₁ * A₁ * B₂ ∨ A₂ = B₁ * A₁⁻¹ * B₂

/-- Definitional unfolding of `SolidTorusGluingEquiv`. -/
theorem solidTorusGluingEquiv_def (A₁ A₂ : GL (Fin 2) ℤ) :
    SolidTorusGluingEquiv A₁ A₂ ↔
      ∃ B₁ ∈ PaperLib.LowDimTopology.SolidTorus.meridianParabolic,
        ∃ B₂ ∈ PaperLib.LowDimTopology.SolidTorus.meridianParabolic,
          A₂ = B₁ * A₁ * B₂ ∨ A₂ = B₁ * A₁⁻¹ * B₂ := by
  rfl

/-- `SolidTorusGluingEquiv` is reflexive. -/
theorem solidTorusGluingEquiv_refl (A : GL (Fin 2) ℤ) : SolidTorusGluingEquiv A A :=
  ⟨1, PaperLib.LowDimTopology.SolidTorus.meridianParabolic.one_mem,
    1, PaperLib.LowDimTopology.SolidTorus.meridianParabolic.one_mem, Or.inl (by simp)⟩

/-- `SolidTorusGluingEquiv` is symmetric. -/
theorem solidTorusGluingEquiv_symm {A₁ A₂ : GL (Fin 2) ℤ}
    (h : SolidTorusGluingEquiv A₁ A₂) : SolidTorusGluingEquiv A₂ A₁ := by
  rcases h with ⟨B₁, hB₁, B₂, hB₂, rfl | rfl⟩
  · refine ⟨B₁⁻¹, PaperLib.LowDimTopology.SolidTorus.meridianParabolic.inv_mem hB₁,
      B₂⁻¹, PaperLib.LowDimTopology.SolidTorus.meridianParabolic.inv_mem hB₂, Or.inl ?_⟩
    group
  · refine ⟨B₂, hB₂, B₁, hB₁, Or.inr ?_⟩
    simp only [mul_inv_rev, inv_inv]
    group

/-- `SolidTorusGluingEquiv` is transitive. -/
theorem solidTorusGluingEquiv_trans {A₁ A₂ A₃ : GL (Fin 2) ℤ}
    (h₁₂ : SolidTorusGluingEquiv A₁ A₂) (h₂₃ : SolidTorusGluingEquiv A₂ A₃) :
    SolidTorusGluingEquiv A₁ A₃ := by
  rcases h₁₂ with ⟨B₁, hB₁, B₂, hB₂, hA₂ | hA₂⟩ <;>
    rcases h₂₃ with ⟨C₁, hC₁, C₂, hC₂, hA₃ | hA₃⟩
  · refine ⟨C₁ * B₁, PaperLib.LowDimTopology.SolidTorus.meridianParabolic.mul_mem hC₁ hB₁,
      B₂ * C₂, PaperLib.LowDimTopology.SolidTorus.meridianParabolic.mul_mem hB₂ hC₂, Or.inl ?_⟩
    rw [hA₃, hA₂]; group
  · refine ⟨C₁ * B₂⁻¹, PaperLib.LowDimTopology.SolidTorus.meridianParabolic.mul_mem hC₁
        (PaperLib.LowDimTopology.SolidTorus.meridianParabolic.inv_mem hB₂),
      B₁⁻¹ * C₂, PaperLib.LowDimTopology.SolidTorus.meridianParabolic.mul_mem
        (PaperLib.LowDimTopology.SolidTorus.meridianParabolic.inv_mem hB₁) hC₂, Or.inr ?_⟩
    rw [hA₃, hA₂]; simp only [mul_inv_rev]; group
  · refine ⟨C₁ * B₁, PaperLib.LowDimTopology.SolidTorus.meridianParabolic.mul_mem hC₁ hB₁,
      B₂ * C₂, PaperLib.LowDimTopology.SolidTorus.meridianParabolic.mul_mem hB₂ hC₂, Or.inr ?_⟩
    rw [hA₃, hA₂]; group
  · refine ⟨C₁ * B₂⁻¹, PaperLib.LowDimTopology.SolidTorus.meridianParabolic.mul_mem hC₁
        (PaperLib.LowDimTopology.SolidTorus.meridianParabolic.inv_mem hB₂),
      B₁⁻¹ * C₂, PaperLib.LowDimTopology.SolidTorus.meridianParabolic.mul_mem
        (PaperLib.LowDimTopology.SolidTorus.meridianParabolic.inv_mem hB₁) hC₂, Or.inl ?_⟩
    rw [hA₃, hA₂]; simp only [mul_inv_rev, inv_inv]; group

/-- `SolidTorusGluingEquiv` is an equivalence relation on `GL₂(ℤ)`. -/
theorem equivalence_solidTorusGluingEquiv : Equivalence SolidTorusGluingEquiv :=
  ⟨solidTorusGluingEquiv_refl, @solidTorusGluingEquiv_symm, @solidTorusGluingEquiv_trans⟩

/-- Every gluing matrix is equivalent to its inverse (corresponding to swapping the two solid
tori). -/
theorem solidTorusGluingEquiv_inv (A : GL (Fin 2) ℤ) : SolidTorusGluingEquiv A A⁻¹ :=
  ⟨1, PaperLib.LowDimTopology.SolidTorus.meridianParabolic.one_mem,
    1, PaperLib.LowDimTopology.SolidTorus.meridianParabolic.one_mem, Or.inr (by simp)⟩

/-- Left multiplication by an element of the meridian parabolic subgroup preserves gluing
equivalence. -/
theorem solidTorusGluingEquiv_mul_left {B : GL (Fin 2) ℤ}
    (hB : B ∈ PaperLib.LowDimTopology.SolidTorus.meridianParabolic) (A : GL (Fin 2) ℤ) :
    SolidTorusGluingEquiv A (B * A) :=
  ⟨B, hB, 1, PaperLib.LowDimTopology.SolidTorus.meridianParabolic.one_mem, Or.inl (by simp)⟩

/-- Right multiplication by an element of the meridian parabolic subgroup preserves gluing
equivalence. -/
theorem solidTorusGluingEquiv_mul_right (A : GL (Fin 2) ℤ) {B : GL (Fin 2) ℤ}
    (hB : B ∈ PaperLib.LowDimTopology.SolidTorus.meridianParabolic) :
    SolidTorusGluingEquiv A (A * B) :=
  ⟨1, PaperLib.LowDimTopology.SolidTorus.meridianParabolic.one_mem, B, hB, Or.inl (by simp)⟩

/-- A matrix is gluing-equivalent to the identity if and only if it lies in the meridian parabolic
subgroup. -/
theorem solidTorusGluingEquiv_one_iff (A : GL (Fin 2) ℤ) :
    SolidTorusGluingEquiv 1 A ↔ A ∈ PaperLib.LowDimTopology.SolidTorus.meridianParabolic := by
  constructor
  · rintro ⟨B₁, hB₁, B₂, hB₂, rfl | rfl⟩ <;>
      simpa using PaperLib.LowDimTopology.SolidTorus.meridianParabolic.mul_mem hB₁ hB₂
  · intro hA
    exact ⟨A, hA, 1, PaperLib.LowDimTopology.SolidTorus.meridianParabolic.one_mem, Or.inl (by simp)⟩

/-- Coprime solid-torus-to-solid-torus gluing matrix `!![q, s; p, -t] ∈ GL₂(ℤ)` (determinant `-1`)
representing `Prod.swap ∘ torusGluing p q s t h`. -/
def glMatrixOfCoprime (p q s t : ℤ) (h : s * p + t * q = 1) : GL (Fin 2) ℤ where
  val := !![q, s; p, -t]
  inv := !![t, s; p, -q]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination h
    · ring
    · ring
    · linear_combination h
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination h
    · ring
    · ring
    · linear_combination h

/-- Matrix coercion of `glMatrixOfCoprime`. -/
theorem coe_glMatrixOfCoprime (p q s t : ℤ) (h : s * p + t * q = 1) :
    (glMatrixOfCoprime p q s t h : Matrix (Fin 2) (Fin 2) ℤ) = !![q, s; p, -t] := by
  rfl

/-- The `(0, 0)`-entry of `glMatrixOfCoprime p q s t h` is `q`. -/
@[simp] theorem glMatrixOfCoprime_apply_zero_zero (p q s t : ℤ) (h : s * p + t * q = 1) :
    glMatrixOfCoprime p q s t h 0 0 = q := by
  rfl

/-- The `(0, 1)`-entry of `glMatrixOfCoprime p q s t h` is `s`. -/
@[simp] theorem glMatrixOfCoprime_apply_zero_one (p q s t : ℤ) (h : s * p + t * q = 1) :
    glMatrixOfCoprime p q s t h 0 1 = s := by
  rfl

/-- The `(1, 0)`-entry of `glMatrixOfCoprime p q s t h` is `p`. -/
@[simp] theorem glMatrixOfCoprime_apply_one_zero (p q s t : ℤ) (h : s * p + t * q = 1) :
    glMatrixOfCoprime p q s t h 1 0 = p := by
  rfl

/-- The `(1, 1)`-entry of `glMatrixOfCoprime p q s t h` is `-t`. -/
@[simp] theorem glMatrixOfCoprime_apply_one_one (p q s t : ℤ) (h : s * p + t * q = 1) :
    glMatrixOfCoprime p q s t h 1 1 = -t := by
  rfl

/-- The `(0, 0)`-entry of `(glMatrixOfCoprime p q s t h)⁻¹` is `t`. -/
@[simp] theorem glMatrixOfCoprime_inv_apply_zero_zero (p q s t : ℤ) (h : s * p + t * q = 1) :
    (glMatrixOfCoprime p q s t h)⁻¹ 0 0 = t := by
  rfl

/-- The `(1, 0)`-entry of `(glMatrixOfCoprime p q s t h)⁻¹` is `p`. -/
@[simp] theorem glMatrixOfCoprime_inv_apply_one_zero (p q s t : ℤ) (h : s * p + t * q = 1) :
    (glMatrixOfCoprime p q s t h)⁻¹ 1 0 = p := by
  rfl

/-- `glMatrixOfCoprime p q s t h` has determinant `-1`. -/
theorem det_glMatrixOfCoprime (p q s t : ℤ) (h : s * p + t * q = 1) :
    (glMatrixOfCoprime p q s t h : Matrix (Fin 2) (Fin 2) ℤ).det = -1 := by
  rw [coe_glMatrixOfCoprime, Matrix.det_fin_two_of]
  linear_combination -h

/-- The torus homeomorphism of `glMatrixOfCoprime p q s t h` is `Prod.swap ∘ torusGluing`. -/
theorem torusHomeomorph_glMatrixOfCoprime (p q s t : ℤ) (h : s * p + t * q = 1) :
    (glMatrixOfCoprime p q s t h).torusHomeomorph =
      (torusGluing p q s t h).trans (Homeomorph.prodComm Circle Circle) := by
  ext x <;> simp [Matrix.GeneralLinearGroup.torusHomeomorph_apply, torusGluing_apply]

/-! #### Algebraic helpers for the complete modular classification -/

private theorem int_unit_cases (u : ℤˣ) : (u : ℤ) = 1 ∨ (u : ℤ) = -1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private theorem gl2_det_eq_pm_one (A : GL (Fin 2) ℤ) :
    (A : Matrix (Fin 2) (Fin 2) ℤ).det = 1 ∨ (A : Matrix (Fin 2) (Fin 2) ℤ).det = -1 := by
  have hunit : IsUnit (A : Matrix (Fin 2) (Fin 2) ℤ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp A.isUnit
  rcases hunit with ⟨u, hu⟩
  rw [← hu]
  exact int_unit_cases u

private theorem gl2_inv_entries (A : GL (Fin 2) ℤ) :
    let σ : ℤ := (A : Matrix (Fin 2) (Fin 2) ℤ).det
    A⁻¹ 0 0 = σ * A 1 1 ∧ A⁻¹ 1 0 = -σ * A 1 0 := by
  intro σ
  have hσ2 : σ * σ = 1 := by
    rcases gl2_det_eq_pm_one A with h | h <;> simp [σ, h]
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = σ := by
    simpa [σ] using (Matrix.det_fin_two (A : Matrix (Fin 2) (Fin 2) ℤ)).symm
  let M : Matrix (Fin 2) (Fin 2) ℤ := !![σ * A 1 1, -σ * A 0 1; -σ * A 1 0, σ * A 0 0]
  have hAM : (A : Matrix (Fin 2) (Fin 2) ℤ) * M = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination σ * hdet + hσ2
    · ring
    · ring
    · linear_combination σ * hdet + hσ2
  have hinv : (A⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) = M := by
    have h1 : (A⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) * ((A : Matrix (Fin 2) (Fin 2) ℤ) * M) =
        (A⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) * 1 := congrArg _ hAM
    rw [← Matrix.mul_assoc] at h1
    have hinvA : (A⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) * (A : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
      exact_mod_cast A.inv_mul
    rw [hinvA, Matrix.one_mul, Matrix.mul_one] at h1
    exact h1.symm
  constructor
  · have := congrFun (congrFun hinv 0) 0
    simpa [M] using this
  · have := congrFun (congrFun hinv 1) 0
    simpa [M] using this

private theorem gl2_inv_one_zero_natAbs (A : GL (Fin 2) ℤ) :
    (A⁻¹ 1 0).natAbs = (A 1 0).natAbs := by
  have h := (gl2_inv_entries A).2
  rcases gl2_det_eq_pm_one A with hσ | hσ <;> simp [h, hσ]

private theorem gl2_inv_zero_zero_mul_zmod (A : GL (Fin 2) ℤ) :
    (A⁻¹ 0 0 : ZMod (A 1 0).natAbs) * (A 0 0 : ZMod (A 1 0).natAbs) = 1 := by
  have h00 := (gl2_inv_entries A).1
  set σ : ℤ := (A : Matrix (Fin 2) (Fin 2) ℤ).det
  have hσ2 : σ * σ = 1 := by
    rcases gl2_det_eq_pm_one A with h | h <;> simp [σ, h]
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = σ := by
    simpa [σ] using (Matrix.det_fin_two (A : Matrix (Fin 2) (Fin 2) ℤ)).symm
  have hrel : (A⁻¹ 0 0) * (A 0 0) - 1 = (σ * A 0 1) * (A 1 0) := by
    rw [h00]
    linear_combination σ * hdet + hσ2
  have hdvd : ((A 1 0).natAbs : ℤ) ∣ (A⁻¹ 0 0) * (A 0 0) - 1 := by
    rw [hrel]
    exact dvd_mul_of_dvd_right (Int.natAbs_dvd.mpr dvd_rfl) _
  have hcast : (((A⁻¹ 0 0) * (A 0 0) : ℤ) : ZMod (A 1 0).natAbs) =
      ((1 : ℤ) : ZMod (A 1 0).natAbs) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub 1 ((A⁻¹ 0 0) * (A 0 0)) (A 1 0).natAbs).mpr hdvd |>.symm
  simpa using hcast

private theorem double_coset_entries {A B₁ B₂ : GL (Fin 2) ℤ}
    (hB₁ : B₁ ∈ PaperLib.LowDimTopology.SolidTorus.meridianParabolic)
    (hB₂ : B₂ ∈ PaperLib.LowDimTopology.SolidTorus.meridianParabolic) :
    ((B₁ * A * B₂) 1 0).natAbs = (A 1 0).natAbs ∧
      (((B₁ * A * B₂) 0 0 : ZMod (A 1 0).natAbs) = (A 0 0 : ZMod (A 1 0).natAbs) ∨
        ((B₁ * A * B₂) 0 0 : ZMod (A 1 0).natAbs) = -(A 0 0 : ZMod (A 1 0).natAbs)) := by
  rcases (PaperLib.LowDimTopology.SolidTorus.mem_meridianParabolic_iff_exists B₁).mp hB₁ with
    ⟨ε₁, δ₁, k₁, h1⟩
  rcases (PaperLib.LowDimTopology.SolidTorus.mem_meridianParabolic_iff_exists B₂).mp hB₂ with
    ⟨ε₂, δ₂, k₂, h2⟩
  have hm : ((B₁ * A * B₂ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
      (B₁ : Matrix (Fin 2) (Fin 2) ℤ) * (A : Matrix (Fin 2) (Fin 2) ℤ) *
        (B₂ : Matrix (Fin 2) (Fin 2) ℤ) := by
    simp [Units.val_mul]
  have h10 : (B₁ * A * B₂) 1 0 = (δ₁ : ℤ) * (ε₂ : ℤ) * A 1 0 := by
    rw [hm, h1, h2]
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    ring
  have h00 : (B₁ * A * B₂) 0 0 = (ε₁ : ℤ) * (ε₂ : ℤ) * A 0 0 + (k₁ * (ε₂ : ℤ)) * A 1 0 := by
    rw [hm, h1, h2]
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    ring
  constructor
  · rw [h10]
    rcases int_unit_cases δ₁ with hδ | hδ <;> rcases int_unit_cases ε₂ with hε | hε <;>
      simp [hδ, hε]
  · have hc0 : ((A 1 0 : ℤ) : ZMod (A 1 0).natAbs) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact Int.natAbs_dvd.mpr dvd_rfl
    have hmod : ((B₁ * A * B₂) 0 0 : ZMod (A 1 0).natAbs) =
        ((ε₁ : ℤ) * (ε₂ : ℤ) : ZMod (A 1 0).natAbs) * (A 0 0 : ZMod (A 1 0).natAbs) := by
      rw [h00]
      push_cast
      rw [hc0, mul_zero, add_zero]
    rcases int_unit_cases ε₁ with hε₁ | hε₁ <;> rcases int_unit_cases ε₂ with hε₂ | hε₂
    · left; simpa [hε₁, hε₂] using hmod
    · right; simpa [hε₁, hε₂] using hmod
    · right; simpa [hε₁, hε₂] using hmod
    · left; simpa [hε₁, hε₂] using hmod

private theorem exists_double_coset_of_pm_zmod {X Y : GL (Fin 2) ℤ}
    (h10 : (Y 1 0).natAbs = (X 1 0).natAbs)
    (h00 : (Y 0 0 : ZMod (X 1 0).natAbs) = (X 0 0 : ZMod (X 1 0).natAbs) ∨
      (Y 0 0 : ZMod (X 1 0).natAbs) = -(X 0 0 : ZMod (X 1 0).natAbs)) :
    ∃ B₁ ∈ PaperLib.LowDimTopology.SolidTorus.meridianParabolic,
      ∃ B₂ ∈ PaperLib.LowDimTopology.SolidTorus.meridianParabolic, Y = B₁ * X * B₂ := by
  have hδ : ∃ δ : ℤˣ, Y 1 0 = (δ : ℤ) * X 1 0 := by
    rcases Int.natAbs_eq_natAbs_iff.mp h10 with h | h
    · exact ⟨1, by simp [h]⟩
    · exact ⟨-1, by simp [h]⟩
  obtain ⟨δ, hδ⟩ := hδ
  have hε : ∃ ε : ℤˣ, (Y 0 0 : ZMod (X 1 0).natAbs) =
      ((ε : ℤ) * X 0 0 : ZMod (X 1 0).natAbs) := by
    rcases h00 with h | h
    · exact ⟨1, by simpa using h⟩
    · exact ⟨-1, by simpa using h⟩
  obtain ⟨ε, hε⟩ := hε
  have hdvd : ((X 1 0).natAbs : ℤ) ∣ Y 0 0 - (ε : ℤ) * X 0 0 := by
    have hε' : (((ε : ℤ) * X 0 0 : ℤ) : ZMod (X 1 0).natAbs) =
        (Y 0 0 : ZMod (X 1 0).natAbs) := by
      simpa using hε.symm
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub ((ε : ℤ) * X 0 0) (Y 0 0) (X 1 0).natAbs).mp hε'
  have hdvd' : X 1 0 ∣ Y 0 0 - (ε : ℤ) * X 0 0 :=
    dvd_trans (Int.dvd_natAbs.mpr dvd_rfl) hdvd
  obtain ⟨k, hk⟩ := hdvd'
  have hk' : Y 0 0 = (ε : ℤ) * X 0 0 + k * X 1 0 := by
    linear_combination hk
  let B₁ : GL (Fin 2) ℤ := PaperLib.LowDimTopology.SolidTorus.meridianParabolicElement ε δ k
  have hB₁ : B₁ ∈ PaperLib.LowDimTopology.SolidTorus.meridianParabolic :=
    PaperLib.LowDimTopology.SolidTorus.meridianParabolicElement_mem ε δ k
  let Z : GL (Fin 2) ℤ := B₁ * X
  have hZ00 : Z 0 0 = Y 0 0 := by
    have hB₁val : (B₁ : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.of ![![(ε : ℤ), k], ![0, (δ : ℤ)]] :=
      PaperLib.LowDimTopology.SolidTorus.coe_meridianParabolicElement ε δ k
    change ((B₁ : Matrix (Fin 2) (Fin 2) ℤ) * (X : Matrix (Fin 2) (Fin 2) ℤ)) 0 0 = Y 0 0
    rw [hB₁val]
    simp [Matrix.mul_apply, Fin.sum_univ_two, hk']
  have hZ10 : Z 1 0 = Y 1 0 := by
    have hB₁val : (B₁ : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.of ![![(ε : ℤ), k], ![0, (δ : ℤ)]] :=
      PaperLib.LowDimTopology.SolidTorus.coe_meridianParabolicElement ε δ k
    change ((B₁ : Matrix (Fin 2) (Fin 2) ℤ) * (X : Matrix (Fin 2) (Fin 2) ℤ)) 1 0 = Y 1 0
    rw [hB₁val]
    simp [Matrix.mul_apply, Fin.sum_univ_two, hδ]
  let B₂ : GL (Fin 2) ℤ := Z⁻¹ * Y
  have hB₂_mem : B₂ ∈ PaperLib.LowDimTopology.SolidTorus.meridianParabolic := by
    rw [PaperLib.LowDimTopology.SolidTorus.mem_meridianParabolic_iff]
    have hcol : ∀ i : Fin 2, Z i 0 = Y i 0 := fun i ↦ by
      fin_cases i
      · exact hZ00
      · exact hZ10
    have h1 : (Z⁻¹ * Y : GL (Fin 2) ℤ) 1 0 = (Z⁻¹ * Z : GL (Fin 2) ℤ) 1 0 := by
      simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hcol 0, hcol 1]
    have hZZ : (Z⁻¹ * Z : GL (Fin 2) ℤ) 1 0 = 0 := by simp
    exact h1.trans hZZ
  refine ⟨B₁, hB₁, B₂, hB₂_mem, ?_⟩
  simp only [B₂, Z]
  group

/-- **Complete modular classification of `SolidTorusGluingEquiv` on `GL₂(ℤ)`.**
Two gluing matrices `A₁, A₂ ∈ GL₂(ℤ)` are equivalent modulo the meridian parabolic subgroup and
inversion if and only if `|A₂ 1 0| = |A₁ 1 0|` and `A₂ 0 0 ≡ ±A₁ 0 0` or
`A₂ 0 0 · A₁ 0 0 ≡ ±1 (mod |A₁ 1 0|)`. -/
theorem solidTorusGluingEquiv_iff_zmod (A₁ A₂ : GL (Fin 2) ℤ) :
    SolidTorusGluingEquiv A₁ A₂ ↔
      (A₂ 1 0).natAbs = (A₁ 1 0).natAbs ∧
        ((A₂ 0 0 : ZMod (A₁ 1 0).natAbs) = (A₁ 0 0 : ZMod (A₁ 1 0).natAbs) ∨
          (A₂ 0 0 : ZMod (A₁ 1 0).natAbs) = -(A₁ 0 0 : ZMod (A₁ 1 0).natAbs) ∨
          (A₂ 0 0 : ZMod (A₁ 1 0).natAbs) * (A₁ 0 0 : ZMod (A₁ 1 0).natAbs) = 1 ∨
          (A₂ 0 0 : ZMod (A₁ 1 0).natAbs) * (A₁ 0 0 : ZMod (A₁ 1 0).natAbs) = -1) := by
  constructor
  · rintro ⟨B₁, hB₁, B₂, hB₂, rfl | rfl⟩
    · rcases double_coset_entries (A := A₁) hB₁ hB₂ with ⟨h10, h00 | h00⟩
      · exact ⟨h10, Or.inl h00⟩
      · exact ⟨h10, Or.inr (Or.inl h00)⟩
    · have hinv10 := gl2_inv_one_zero_natAbs A₁
      have hinvMul := gl2_inv_zero_zero_mul_zmod A₁
      rcases double_coset_entries (A := A₁⁻¹) hB₁ hB₂ with ⟨h10, h00⟩
      refine ⟨h10.trans hinv10, ?_⟩
      rw [hinv10] at h00
      rcases h00 with h00 | h00
      · right; right; left
        rw [h00, hinvMul]
      · right; right; right
        rw [h00, neg_mul, hinvMul]
  · rintro ⟨h10, h00 | h00 | h00 | h00⟩
    · rcases exists_double_coset_of_pm_zmod h10 (Or.inl h00) with ⟨B₁, hB₁, B₂, hB₂, hY⟩
      exact ⟨B₁, hB₁, B₂, hB₂, Or.inl hY⟩
    · rcases exists_double_coset_of_pm_zmod h10 (Or.inr h00) with ⟨B₁, hB₁, B₂, hB₂, hY⟩
      exact ⟨B₁, hB₁, B₂, hB₂, Or.inl hY⟩
    · have hinv10 := gl2_inv_one_zero_natAbs A₁
      have hinvMul := gl2_inv_zero_zero_mul_zmod A₁
      have h00' : (A₂ 0 0 : ZMod (A₁⁻¹ 1 0).natAbs) = (A₁⁻¹ 0 0 : ZMod (A₁⁻¹ 1 0).natAbs) := by
        rw [hinv10]
        calc
          (A₂ 0 0 : ZMod (A₁ 1 0).natAbs)
              = (A₂ 0 0 : ZMod (A₁ 1 0).natAbs) * 1 := (mul_one _).symm
          _ = (A₂ 0 0 : ZMod (A₁ 1 0).natAbs) *
                ((A₁ 0 0 : ZMod (A₁ 1 0).natAbs) * (A₁⁻¹ 0 0 : ZMod (A₁ 1 0).natAbs)) := by
                rw [mul_comm (A₁ 0 0 : ZMod (A₁ 1 0).natAbs), hinvMul]
          _ = ((A₂ 0 0 : ZMod (A₁ 1 0).natAbs) * (A₁ 0 0 : ZMod (A₁ 1 0).natAbs)) *
                (A₁⁻¹ 0 0 : ZMod (A₁ 1 0).natAbs) := (mul_assoc _ _ _).symm
          _ = (A₁⁻¹ 0 0 : ZMod (A₁ 1 0).natAbs) := by rw [h00, one_mul]
      rcases exists_double_coset_of_pm_zmod (X := A₁⁻¹) (Y := A₂) (h10.trans hinv10.symm)
          (Or.inl h00') with ⟨B₁, hB₁, B₂, hB₂, hY⟩
      exact ⟨B₁, hB₁, B₂, hB₂, Or.inr hY⟩
    · have hinv10 := gl2_inv_one_zero_natAbs A₁
      have hinvMul := gl2_inv_zero_zero_mul_zmod A₁
      have h00' : (A₂ 0 0 : ZMod (A₁⁻¹ 1 0).natAbs) = -(A₁⁻¹ 0 0 : ZMod (A₁⁻¹ 1 0).natAbs) := by
        rw [hinv10]
        calc
          (A₂ 0 0 : ZMod (A₁ 1 0).natAbs)
              = (A₂ 0 0 : ZMod (A₁ 1 0).natAbs) * 1 := (mul_one _).symm
          _ = (A₂ 0 0 : ZMod (A₁ 1 0).natAbs) *
                ((A₁ 0 0 : ZMod (A₁ 1 0).natAbs) * (A₁⁻¹ 0 0 : ZMod (A₁ 1 0).natAbs)) := by
                rw [mul_comm (A₁ 0 0 : ZMod (A₁ 1 0).natAbs), hinvMul]
          _ = ((A₂ 0 0 : ZMod (A₁ 1 0).natAbs) * (A₁ 0 0 : ZMod (A₁ 1 0).natAbs)) *
                (A₁⁻¹ 0 0 : ZMod (A₁ 1 0).natAbs) := (mul_assoc _ _ _).symm
          _ = -(A₁⁻¹ 0 0 : ZMod (A₁ 1 0).natAbs) := by rw [h00, neg_one_mul]
      rcases exists_double_coset_of_pm_zmod (X := A₁⁻¹) (Y := A₂) (h10.trans hinv10.symm)
          (Or.inr h00') with ⟨B₁, hB₁, B₂, hB₂, hY⟩
      exact ⟨B₁, hB₁, B₂, hB₂, Or.inr hY⟩

/-- Coprime-slope form of the gluing-matrix classification for a fixed modulus `p : ℕ`. -/
theorem solidTorusGluingEquiv_glMatrixOfCoprime_iff (p : ℕ) {q₁ s₁ t₁ q₂ s₂ t₂ : ℤ}
    (h₁ : s₁ * (p : ℤ) + t₁ * q₁ = 1) (h₂ : s₂ * (p : ℤ) + t₂ * q₂ = 1) :
    SolidTorusGluingEquiv (glMatrixOfCoprime p q₁ s₁ t₁ h₁)
      (glMatrixOfCoprime p q₂ s₂ t₂ h₂) ↔
      (q₂ : ZMod p) = (q₁ : ZMod p) ∨
        (q₂ : ZMod p) = -(q₁ : ZMod p) ∨
        (q₂ : ZMod p) * (q₁ : ZMod p) = 1 ∨
        (q₂ : ZMod p) * (q₁ : ZMod p) = -1 := by
  rw [solidTorusGluingEquiv_iff_zmod]
  simp only [glMatrixOfCoprime_apply_one_zero, glMatrixOfCoprime_apply_zero_zero,
    Int.natAbs_natCast, true_and]
  rfl

/-! ### Section 2: Complex-coordinate isometries and modular-inverse lens-space homeomorphisms -/

private noncomputable def complexFinTwoEquivProd :
    EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℝ] WithLp 2 (ℂ × ℂ) where
  toFun x := WithLp.toLp 2 (x 0, x 1)
  invFun y := WithLp.toLp 2 ![y.ofLp.1, y.ofLp.2]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by
    ext i
    fin_cases i <;> rfl
  right_inv y := by
    cases y
    rfl
  norm_map' x := by
    change ‖WithLp.toLp 2 (x 0, x 1)‖ = ‖x‖
    rw [WithLp.prod_norm_eq_of_L2, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two]

/-- Canonical `ℝ`-linear isometry equivalence `ℂ² ≃ₗᵢ[ℝ] ℝ⁴` obtained by factoring through
`TauCeti.complexProdToEuclideanFour`. -/
noncomputable def complexTwoToEuclideanFour :
    EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  complexFinTwoEquivProd.trans complexProdToEuclideanFour

/-- Coordinate evaluation of `complexTwoToEuclideanFour`. -/
@[simp] theorem complexTwoToEuclideanFour_apply (x : EuclideanSpace ℂ (Fin 2)) :
    complexTwoToEuclideanFour x =
      WithLp.toLp 2 ![(x 0).re, (x 0).im, (x 1).re, (x 1).im] := by
  change complexProdToEuclideanFour (WithLp.toLp 2 (x 0, x 1)) = _
  exact complexProdToEuclideanFour_apply (WithLp.toLp 2 (x 0, x 1))

/-- Inverse coordinate evaluation of `complexTwoToEuclideanFour`. -/
@[simp] theorem complexTwoToEuclideanFour_symm_apply (y : EuclideanSpace ℝ (Fin 4)) :
    complexTwoToEuclideanFour.symm y = WithLp.toLp 2 ![⟨y 0, y 1⟩, ⟨y 2, y 3⟩] := by
  change complexFinTwoEquivProd.symm (complexProdToEuclideanFour.symm y) = _
  rw [complexProdToEuclideanFour_symm_apply]
  rfl

/-- Coordinate swap `(z₀, z₁) ↦ (z₁, z₀)` on `ℂ²` as an `ℝ`-linear isometry equivalence. -/
noncomputable def swapComplexProd : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin 2) where
  toFun x := WithLp.toLp 2 ![x 1, x 0]
  invFun x := WithLp.toLp 2 ![x 1, x 0]
  map_add' x y := by
    ext i
    fin_cases i <;> rfl
  map_smul' r x := by
    ext i
    fin_cases i <;> rfl
  left_inv x := by
    ext i
    fin_cases i <;> rfl
  right_inv x := by
    ext i
    fin_cases i <;> rfl
  norm_map' x := by
    change ‖(WithLp.toLp 2 ![x 1, x 0] : EuclideanSpace ℂ (Fin 2))‖ = ‖x‖
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two]
    rw [add_comm]
    rfl

/-- Coordinate `0` of `swapComplexProd x` is `x 1`. -/
@[simp] theorem swapComplexProd_apply_zero (x : EuclideanSpace ℂ (Fin 2)) :
    swapComplexProd x 0 = x 1 := by
  rfl

/-- Coordinate `1` of `swapComplexProd x` is `x 0`. -/
@[simp] theorem swapComplexProd_apply_one (x : EuclideanSpace ℂ (Fin 2)) :
    swapComplexProd x 1 = x 0 := by
  rfl

/-- `swapComplexProd` is self-inverse. -/
@[simp] theorem swapComplexProd_symm : swapComplexProd.symm = swapComplexProd := by
  rfl

/-- `swapComplexProd` has `ℝ`-linear determinant `+1` (it is orientation-preserving on `ℝ⁴`). -/
theorem det_swapComplexProd : LinearMap.det swapComplexProd.toLinearMap = 1 := by
  let b : Module.Basis (Fin 4) ℝ (EuclideanSpace ℂ (Fin 2)) :=
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map complexTwoToEuclideanFour.symm.toLinearEquiv
  rw [← LinearMap.det_toMatrix b]
  have hM : LinearMap.toMatrix b b swapComplexProd.toLinearMap =
      !![(0 : ℝ), 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [b, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]
  rw [hM, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Matrix.det_fin_three, Fin.succAbove]

private noncomputable def lensSpaceHomeomorphOfEquivariant (p : ℕ) [NeZero p]
    {ℓ₁ ℓ₂ : Fin 2 → (ZMod p)ˣ}
    (e : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin 2))
    (φ : Multiplicative (ZMod p) ≃* Multiplicative (ZMod p))
    (he : ∀ (a : Multiplicative (ZMod p)) (x : EuclideanSpace ℂ (Fin 2)),
      e (lensRotation p ℓ₁ a x) = lensRotation p ℓ₂ (φ a) (e x)) :
    LensSpace p ℓ₁ ≃ₜ LensSpace p ℓ₂ := by
  have he_symm : ∀ (b : Multiplicative (ZMod p)) (y : EuclideanSpace ℂ (Fin 2)),
      e.symm (lensRotation p ℓ₂ b y) = lensRotation p ℓ₁ (φ.symm b) (e.symm y) := by
    intro b y
    apply e.injective
    rw [e.apply_symm_apply, he, φ.apply_symm_apply, e.apply_symm_apply]
  have hinv₁ : ∀ (a : Multiplicative (ZMod p)) (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1),
      LensSpace.mk p ℓ₂ (e.unitSphereIsometryEquiv (lensRotation p ℓ₁ a • x)) =
        LensSpace.mk p ℓ₂ (e.unitSphereIsometryEquiv x) := by
    intro a x
    have hpt : e.unitSphereIsometryEquiv (lensRotation p ℓ₁ a • x) =
        lensRotation p ℓ₂ (φ a) • e.unitSphereIsometryEquiv x :=
      Subtype.ext (by
        simpa [LinearIsometryEquiv.coe_unitSphereIsometryEquiv_apply,
          LinearIsometryEquiv.coe_smul_unitSphere] using he a (x : EuclideanSpace ℂ (Fin 2)))
    rw [hpt, LensSpace.mk_lensRotation_smul]
  have hinv₂ : ∀ (b : Multiplicative (ZMod p)) (y : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1),
      LensSpace.mk p ℓ₁ (e.symm.unitSphereIsometryEquiv (lensRotation p ℓ₂ b • y)) =
        LensSpace.mk p ℓ₁ (e.symm.unitSphereIsometryEquiv y) := by
    intro b y
    have hpt : e.symm.unitSphereIsometryEquiv (lensRotation p ℓ₂ b • y) =
        lensRotation p ℓ₁ (φ.symm b) • e.symm.unitSphereIsometryEquiv y :=
      Subtype.ext (by
        simpa [LinearIsometryEquiv.coe_unitSphereIsometryEquiv_apply,
          LinearIsometryEquiv.coe_smul_unitSphere] using he_symm b (y : EuclideanSpace ℂ (Fin 2)))
    rw [hpt, LensSpace.mk_lensRotation_smul]
  refine
    { toFun := LensSpace.lift p ℓ₁
        (fun x ↦ LensSpace.mk p ℓ₂ (e.unitSphereIsometryEquiv x)) hinv₁
      invFun := LensSpace.lift p ℓ₂
        (fun y ↦ LensSpace.mk p ℓ₁ (e.symm.unitSphereIsometryEquiv y)) hinv₂
      left_inv := fun z ↦ LensSpace.inductionOn p ℓ₁ z fun x ↦ by
        simp only [LensSpace.lift_mk]
        congr 1
        exact Subtype.ext (by simp)
      right_inv := fun z ↦ LensSpace.inductionOn p ℓ₂ z fun y ↦ by
        simp only [LensSpace.lift_mk]
        congr 1
        exact Subtype.ext (by simp)
      continuous_toFun := by
        rw [(LensSpace.isOpenQuotientMap_mk p ℓ₁).isQuotientMap.continuous_iff]
        have hcomp : LensSpace.lift p ℓ₁
            (fun x ↦ LensSpace.mk p ℓ₂ (e.unitSphereIsometryEquiv x)) hinv₁ ∘
              LensSpace.mk p ℓ₁ =
            fun x ↦ LensSpace.mk p ℓ₂ (e.unitSphereIsometryEquiv x) := by
          ext x
          exact LensSpace.lift_mk p ℓ₁ _ _ x
        rw [hcomp]
        exact (LensSpace.continuous_mk p ℓ₂).comp e.unitSphereIsometryEquiv.continuous
      continuous_invFun := by
        rw [(LensSpace.isOpenQuotientMap_mk p ℓ₂).isQuotientMap.continuous_iff]
        have hcomp : LensSpace.lift p ℓ₂
            (fun y ↦ LensSpace.mk p ℓ₁ (e.symm.unitSphereIsometryEquiv y)) hinv₂ ∘
              LensSpace.mk p ℓ₂ =
            fun y ↦ LensSpace.mk p ℓ₁ (e.symm.unitSphereIsometryEquiv y) := by
          ext y
          exact LensSpace.lift_mk p ℓ₂ _ _ y
        rw [hcomp]
        exact (LensSpace.continuous_mk p ℓ₁).comp e.symm.unitSphereIsometryEquiv.continuous }

private def mulEquivZModUnit (p : ℕ) (u : (ZMod p)ˣ) :
    Multiplicative (ZMod p) ≃* Multiplicative (ZMod p) where
  toFun a := Multiplicative.ofAdd ((u : ZMod p) * a.toAdd)
  invFun a := Multiplicative.ofAdd ((u⁻¹ : (ZMod p)ˣ) * a.toAdd)
  left_inv a := by
    simp [← mul_assoc]
  right_inv a := by
    simp [← mul_assoc]
  map_mul' a b := by
    simp [mul_add]

/-- Simultaneous unit rescaling of lens-space weights yields an orientation-preserving
homeomorphism `L(p; ℓ₀, ℓ₁) ≃ₜ L(p; u·ℓ₀, u·ℓ₁)` covered by the identity on `S³`. -/
noncomputable def lensSpaceScaleHomeomorph (p : ℕ) [NeZero p] (u : (ZMod p)ˣ)
    (ℓ : Fin 2 → (ZMod p)ˣ) :
    LensSpace p ℓ ≃ₜ LensSpace p (fun i ↦ u * ℓ i) :=
  lensSpaceHomeomorphOfEquivariant p (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℂ (Fin 2)))
    (mulEquivZModUnit p u⁻¹) fun a x ↦ by
      ext i
      simp only [LinearIsometryEquiv.coe_refl, id_eq, lensRotation_apply, mulEquivZModUnit,
        MulEquiv.coe_mk, Equiv.coe_fn_mk, toAdd_ofAdd, Units.val_mul]
      have hmul : (u : ZMod p) * (ℓ i : ZMod p) * ((u⁻¹ : (ZMod p)ˣ) * a.toAdd) =
          (ℓ i : ZMod p) * a.toAdd := by
        calc
          (u : ZMod p) * (ℓ i : ZMod p) * ((u⁻¹ : (ZMod p)ˣ) * a.toAdd)
              = ((u : ZMod p) * (u⁻¹ : (ZMod p)ˣ)) * ((ℓ i : ZMod p) * a.toAdd) := by ring
          _ = 1 * ((ℓ i : ZMod p) * a.toAdd) := by simp
          _ = (ℓ i : ZMod p) * a.toAdd := one_mul _
      rw [hmul]

/-- Evaluation of `lensSpaceScaleHomeomorph` on quotient classes. -/
@[simp] theorem lensSpaceScaleHomeomorph_mk (p : ℕ) [NeZero p] (u : (ZMod p)ˣ)
    (ℓ : Fin 2 → (ZMod p)ˣ) (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    lensSpaceScaleHomeomorph p u ℓ (LensSpace.mk p ℓ x) =
      LensSpace.mk p (fun i ↦ u * ℓ i) x := by
  change LensSpace.lift p ℓ _ _ (LensSpace.mk p ℓ x) = _
  rw [LensSpace.lift_mk]
  congr 1
  apply Subtype.ext
  rw [LinearIsometryEquiv.coe_unitSphereIsometryEquiv_apply]
  rfl

/-- Evaluation of `(lensSpaceScaleHomeomorph p u ℓ).symm` on quotient classes. -/
@[simp] theorem lensSpaceScaleHomeomorph_symm_mk (p : ℕ) [NeZero p] (u : (ZMod p)ˣ)
    (ℓ : Fin 2 → (ZMod p)ˣ) (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    (lensSpaceScaleHomeomorph p u ℓ).symm (LensSpace.mk p (fun i ↦ u * ℓ i) x) =
      LensSpace.mk p ℓ x := by
  change LensSpace.lift p (fun i ↦ u * ℓ i) _ _ (LensSpace.mk p (fun i ↦ u * ℓ i) x) = _
  rw [LensSpace.lift_mk]
  congr 1
  apply Subtype.ext
  rw [LinearIsometryEquiv.coe_unitSphereIsometryEquiv_apply]
  rfl

/-- Swapping the two complex coordinates of `S³ ⊂ ℂ²` descends to an orientation-preserving
homeomorphism `L(p; ℓ₀, ℓ₁) ≃ₜ L(p; ℓ₁, ℓ₀)`. -/
noncomputable def lensSpaceSwapHomeomorph (p : ℕ) [NeZero p] (ℓ : Fin 2 → (ZMod p)ˣ) :
    LensSpace p ℓ ≃ₜ LensSpace p ![ℓ 1, ℓ 0] :=
  lensSpaceHomeomorphOfEquivariant p swapComplexProd (MulEquiv.refl (Multiplicative (ZMod p)))
    fun a x ↦ by
      ext i
      fin_cases i <;> simp [lensRotation_apply]

/-- Evaluation of `lensSpaceSwapHomeomorph` on quotient classes. -/
@[simp] theorem lensSpaceSwapHomeomorph_mk (p : ℕ) [NeZero p] (ℓ : Fin 2 → (ZMod p)ˣ)
    (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    lensSpaceSwapHomeomorph p ℓ (LensSpace.mk p ℓ x) =
      LensSpace.mk p ![ℓ 1, ℓ 0] (swapComplexProd • x) := by
  simp [lensSpaceSwapHomeomorph, lensSpaceHomeomorphOfEquivariant]

/-- Evaluation of `(lensSpaceSwapHomeomorph p ℓ).symm` on quotient classes. -/
@[simp] theorem lensSpaceSwapHomeomorph_symm_mk (p : ℕ) [NeZero p] (ℓ : Fin 2 → (ZMod p)ˣ)
    (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    (lensSpaceSwapHomeomorph p ℓ).symm (LensSpace.mk p ![ℓ 1, ℓ 0] x) =
      LensSpace.mk p ℓ (swapComplexProd • x) := by
  simp [lensSpaceSwapHomeomorph, lensSpaceHomeomorphOfEquivariant]

/-- Explicit orientation-preserving homeomorphism `L(p, q) ≃ₜ L(p, q⁻¹)` induced by the complex
coordinate swap `swapComplexProd` and group automorphism `a ↦ q · a` on `ZMod p`. -/
noncomputable def lensSpaceInvHomeomorph (p : ℕ) [NeZero p] (q : (ZMod p)ˣ) :
    LensSpace p ![1, q] ≃ₜ LensSpace p ![1, q⁻¹] :=
  lensSpaceHomeomorphOfEquivariant p swapComplexProd (mulEquivZModUnit p q) fun a x ↦ by
    ext i
    fin_cases i
    · simp [lensRotation_apply, mulEquivZModUnit]
    · simp [lensRotation_apply, mulEquivZModUnit, ← mul_assoc]

/-- Evaluation of `lensSpaceInvHomeomorph` on quotient classes. -/
@[simp] theorem lensSpaceInvHomeomorph_mk (p : ℕ) [NeZero p] (q : (ZMod p)ˣ)
    (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    lensSpaceInvHomeomorph p q (LensSpace.mk p ![1, q] x) =
      LensSpace.mk p ![1, q⁻¹] (swapComplexProd • x) := by
  simp [lensSpaceInvHomeomorph, lensSpaceHomeomorphOfEquivariant]

/-- Evaluation of `(lensSpaceInvHomeomorph p q).symm` on quotient classes. -/
@[simp] theorem lensSpaceInvHomeomorph_symm_mk (p : ℕ) [NeZero p] (q : (ZMod p)ˣ)
    (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    (lensSpaceInvHomeomorph p q).symm (LensSpace.mk p ![1, q⁻¹] x) =
      LensSpace.mk p ![1, q] (swapComplexProd • x) := by
  simp [lensSpaceInvHomeomorph, lensSpaceHomeomorphOfEquivariant]

/-- **Modular-inverse lens-space equivalence (`q' ≡ q⁻¹ mod p`).**
Swapping the two solid tori yields both an explicit orientation-preserving homeomorphism
`L(p, q) ≃ₜ L(p, q⁻¹)` covered by `swapComplexProd` (`det = 1`) and the solid-torus gluing-matrix
equivalence between `glMatrixOfCoprime p qZ s t h` and `glMatrixOfCoprime p q' s' t' h'`. -/
theorem lensSlope_inverseModP_gluingEquiv (p : ℕ) [NeZero p] (q : (ZMod p)ˣ)
    {qZ s t q' s' t' : ℤ} (hq : (qZ : ZMod p) = (q : ZMod p))
    (hq' : (q' : ZMod p) = ((q⁻¹ : (ZMod p)ˣ) : ZMod p))
    (h : s * (p : ℤ) + t * qZ = 1) (h' : s' * (p : ℤ) + t' * q' = 1) :
    LinearMap.det swapComplexProd.toLinearMap = 1 ∧
      (∀ x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
        lensSpaceInvHomeomorph p q (LensSpace.mk p ![1, q] x) =
          LensSpace.mk p ![1, q⁻¹] (swapComplexProd • x)) ∧
      SolidTorusGluingEquiv (glMatrixOfCoprime p qZ s t h)
        (glMatrixOfCoprime p q' s' t' h') := by
  refine ⟨det_swapComplexProd, lensSpaceInvHomeomorph_mk p q, ?_⟩
  rw [solidTorusGluingEquiv_glMatrixOfCoprime_iff]
  right; right; left
  rw [hq', hq]
  exact Units.inv_mul q

/-! ### Section 3: Negation `q' ≡ -q (mod p)` and orientation reversal -/

/-- Complex conjugation in the second coordinate `(z₀, z₁) ↦ (z₀, conj z₁)` on `ℂ²` as an
`ℝ`-linear isometry equivalence. -/
noncomputable def conjSndComplexProd :
    EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin 2) where
  toFun x := WithLp.toLp 2 ![x 0, star (x 1)]
  invFun x := WithLp.toLp 2 ![x 0, star (x 1)]
  map_add' x y := by
    ext i
    fin_cases i <;> simp
  map_smul' r x := by
    ext i
    fin_cases i <;> simp
  left_inv x := by
    ext i
    fin_cases i <;> simp
  right_inv x := by
    ext i
    fin_cases i <;> simp
  norm_map' x := by
    change ‖(WithLp.toLp 2 ![x 0, star (x 1)] : EuclideanSpace ℂ (Fin 2))‖ = ‖x‖
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two]

/-- Coordinate `0` of `conjSndComplexProd x` is `x 0`. -/
@[simp] theorem conjSndComplexProd_apply_zero (x : EuclideanSpace ℂ (Fin 2)) :
    conjSndComplexProd x 0 = x 0 := by
  rfl

/-- Coordinate `1` of `conjSndComplexProd x` is `star (x 1)`. -/
@[simp] theorem conjSndComplexProd_apply_one (x : EuclideanSpace ℂ (Fin 2)) :
    conjSndComplexProd x 1 = star (x 1) := by
  rfl

/-- `conjSndComplexProd` is self-inverse. -/
@[simp] theorem conjSndComplexProd_symm : conjSndComplexProd.symm = conjSndComplexProd := by
  rfl

/-- `conjSndComplexProd` has `ℝ`-linear determinant `-1` (it reverses orientation on `ℝ⁴`). -/
theorem det_conjSndComplexProd : LinearMap.det conjSndComplexProd.toLinearMap = -1 := by
  let b : Module.Basis (Fin 4) ℝ (EuclideanSpace ℂ (Fin 2)) :=
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map complexTwoToEuclideanFour.symm.toLinearEquiv
  rw [← LinearMap.det_toMatrix b]
  have hM : LinearMap.toMatrix b b conjSndComplexProd.toLinearMap =
      !![(1 : ℝ), 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [b, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]
  rw [hM, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Matrix.det_fin_three]

/-- Conjugating the second complex coordinate descends to an orientation-reversing homeomorphism
`L(p; ℓ₀, ℓ₁) ≃ₜ L(p; ℓ₀, -ℓ₁)`. -/
noncomputable def lensSpaceConjSndHomeomorph (p : ℕ) [NeZero p] (ℓ : Fin 2 → (ZMod p)ˣ) :
    LensSpace p ℓ ≃ₜ LensSpace p ![ℓ 0, -ℓ 1] :=
  lensSpaceHomeomorphOfEquivariant p conjSndComplexProd (MulEquiv.refl (Multiplicative (ZMod p)))
    fun a x ↦ by
      ext i
      fin_cases i
      · simp [lensRotation_apply]
      · simp only [Fin.mk_one, conjSndComplexProd_apply_one, lensRotation_apply,
          MulEquiv.refl_apply, Matrix.cons_val_one, Matrix.cons_val_zero, Units.val_neg, neg_mul]
        have hconj : star (ZMod.toCircle ((ℓ 1 : ZMod p) * a.toAdd) : ℂ) =
            (ZMod.toCircle (-((ℓ 1 : ZMod p) * a.toAdd)) : ℂ) := by
          rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj, Complex.star_def]
        rw [star_mul', hconj, mul_comm]

/-- Evaluation of `lensSpaceConjSndHomeomorph` on quotient classes. -/
@[simp] theorem lensSpaceConjSndHomeomorph_mk (p : ℕ) [NeZero p] (ℓ : Fin 2 → (ZMod p)ˣ)
    (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    lensSpaceConjSndHomeomorph p ℓ (LensSpace.mk p ℓ x) =
      LensSpace.mk p ![ℓ 0, -ℓ 1] (conjSndComplexProd • x) := by
  simp [lensSpaceConjSndHomeomorph, lensSpaceHomeomorphOfEquivariant]

/-- Evaluation of `(lensSpaceConjSndHomeomorph p ℓ).symm` on quotient classes. -/
@[simp] theorem lensSpaceConjSndHomeomorph_symm_mk (p : ℕ) [NeZero p] (ℓ : Fin 2 → (ZMod p)ˣ)
    (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    (lensSpaceConjSndHomeomorph p ℓ).symm (LensSpace.mk p ![ℓ 0, -ℓ 1] x) =
      LensSpace.mk p ℓ (conjSndComplexProd • x) := by
  simp [lensSpaceConjSndHomeomorph, lensSpaceHomeomorphOfEquivariant]

/-- Diagonal reflection `diag(-1, 1) ∈ GL₂(ℤ)` representing `SolidTorus.conjDisc` on the boundary
torus. -/
def diagNegOneOne : GL (Fin 2) ℤ :=
  PaperLib.LowDimTopology.SolidTorus.meridianParabolicElement (-1) 1 0

/-- Diagonal reflection `diag(1, -1) ∈ GL₂(ℤ)` representing
`PaperLib.LowDimTopology.SolidTorus.invCircle` on the boundary torus. -/
def diagOneNegOne : GL (Fin 2) ℤ :=
  PaperLib.LowDimTopology.SolidTorus.meridianParabolicElement 1 (-1) 0

/-- `diagNegOneOne` lies in `PaperLib.LowDimTopology.SolidTorus.meridianParabolic`. -/
theorem diagNegOneOne_mem_meridianParabolic :
    diagNegOneOne ∈ PaperLib.LowDimTopology.SolidTorus.meridianParabolic :=
  PaperLib.LowDimTopology.SolidTorus.meridianParabolicElement_mem (-1) 1 0

/-- `diagOneNegOne` lies in `PaperLib.LowDimTopology.SolidTorus.meridianParabolic`. -/
theorem diagOneNegOne_mem_meridianParabolic :
    diagOneNegOne ∈ PaperLib.LowDimTopology.SolidTorus.meridianParabolic :=
  PaperLib.LowDimTopology.SolidTorus.meridianParabolicElement_mem 1 (-1) 0

/-- Matrix coercion of `diagNegOneOne`. -/
@[simp] theorem coe_diagNegOneOne :
    (diagNegOneOne : Matrix (Fin 2) (Fin 2) ℤ) = !![-1, 0; 0, 1] := by
  simp [diagNegOneOne]

/-- Matrix coercion of `diagOneNegOne`. -/
@[simp] theorem coe_diagOneNegOne :
    (diagOneNegOne : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; 0, -1] := by
  simp [diagOneNegOne]

/-- Conjugating a `torusGluing` matrix by `diag(-1, 1)` corresponds to multiplying the
solid-torus-to-solid-torus matrix on the left by `diag(1, -1)` and on the right by `diag(-1, 1)`,
which negates the `(0, 0)`-entry and fixes the `(1, 0)`-entry. -/
theorem diagOneNegOne_mul_mul_diagNegOneOne_entries (A : GL (Fin 2) ℤ) :
    (diagOneNegOne * A * diagNegOneOne) 0 0 = -(A 0 0) ∧
      (diagOneNegOne * A * diagNegOneOne) 1 0 = A 1 0 := by
  have hval : ((diagOneNegOne * A * diagNegOneOne : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
      (diagOneNegOne : Matrix (Fin 2) (Fin 2) ℤ) * (A : Matrix (Fin 2) (Fin 2) ℤ) *
        (diagNegOneOne : Matrix (Fin 2) (Fin 2) ℤ) := by
    simp [Units.val_mul]
  constructor
  · rw [hval, coe_diagOneNegOne, coe_diagNegOneOne]
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  · rw [hval, coe_diagOneNegOne, coe_diagNegOneOne]
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

/-- Conjugation by `diag(-1, 1)` sends `torusGluing p q s t h` to `torusGluing p (-q) s (-t)`. -/
theorem diagNegOneOne_conj_glMatrixOfCoprime (p q s t : ℤ) (h : s * p + t * q = 1) :
    let h' : s * p + (-t) * (-q) = 1 := by linear_combination h
    diagOneNegOne * glMatrixOfCoprime p q s t h * diagNegOneOne =
      glMatrixOfCoprime p (-q) s (-t) h' := by
  intro h'
  apply Units.ext
  ext i j
  simp only [Units.val_mul, coe_diagOneNegOne, coe_diagNegOneOne, coe_glMatrixOfCoprime]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- **Slope negation and orientation reversal (`q' ≡ -q mod p`).**
Combines:
(a) the orientation-reversing (`det = -1`) sphere lift `conjSndComplexProd` descending to
`L(p, q) ≃ₜ L(p, -q)`,
(b) reversal of core orientation `IsOrientationPreservingAtCore` and negation of all finite slope
values under `SolidTorus.conjDisc` on any solid-torus neighborhood in `S³`, and
(c) the corresponding boundary-matrix reflection negating the `(0, 0)`-entry while preserving
`SolidTorusGluingEquiv`. -/
theorem lensSlope_negation_orientationReverse (p : ℕ) [NeZero p] (q : (ZMod p)ˣ)
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (Module.finrank ℝ E = 4)]
    {f : Circle → sphere (0 : E) 1} {Φ : SolidTorus → sphere (0 : E) 1}
    (h : IsSolidTorusNeighborhood f Φ) (o : Orientation ℝ E (Fin 4))
    (s : Slope h.framedBoundaryTorus.H) (A : GL (Fin 2) ℤ) :
    LinearMap.det conjSndComplexProd.toLinearMap = -1 ∧
      (∀ x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
        lensSpaceConjSndHomeomorph p ![1, q] (LensSpace.mk p ![1, q] x) =
          LensSpace.mk p ![1, -q] (conjSndComplexProd • x)) ∧
      (IsOrientationPreservingAtCore (Φ ∘ SolidTorus.conjDisc) o ↔
        IsOrientationPreservingAtCore Φ (-o)) ∧
      h.comp_conjDisc.framedBoundaryTorus.value
          ((h.boundarySlopeCongr h.comp_conjDisc
            (PaperLib.LowDimTopology.knotExterior_comp_conjDisc Φ)).symm s) =
        (h.framedBoundaryTorus.value s).map (- ·) ∧
      (diagOneNegOne * A * diagNegOneOne) 0 0 = -(A 0 0) ∧
      (diagOneNegOne * A * diagNegOneOne) 1 0 = A 1 0 ∧
      SolidTorusGluingEquiv A (diagOneNegOne * A * diagNegOneOne) := by
  refine ⟨det_conjSndComplexProd, lensSpaceConjSndHomeomorph_mk p ![1, q],
    isOrientationPreservingAtCore_comp_conjDisc_iff, h.value_comp_conjDisc s,
    (diagOneNegOne_mul_mul_diagNegOneOne_entries A).1,
    (diagOneNegOne_mul_mul_diagNegOneOne_entries A).2,
    ⟨diagOneNegOne, diagOneNegOne_mem_meridianParabolic,
      diagNegOneOne, diagNegOneOne_mem_meridianParabolic, Or.inl rfl⟩⟩

/-- **Topological sufficiency of the lens-space modular relation.**
Whenever `q' ∈ {q, -q, q⁻¹, -q⁻¹}` in `(ZMod p)ˣ`, the lens spaces `L(p, q)` and `L(p, q')` are
homeomorphic. -/
theorem nonempty_homeomorph_lensSpace_of_zmod_pm_inv (p : ℕ) [NeZero p] (q q' : (ZMod p)ˣ)
    (h : q' = q ∨ q' = -q ∨ q' = q⁻¹ ∨ q' = -q⁻¹) :
    Nonempty (LensSpace p ![1, q] ≃ₜ LensSpace p ![1, q']) := by
  rcases h with rfl | rfl | rfl | rfl
  · exact ⟨Homeomorph.refl _⟩
  · exact ⟨lensSpaceConjSndHomeomorph p ![1, q]⟩
  · exact ⟨lensSpaceInvHomeomorph p q⟩
  · exact ⟨(lensSpaceInvHomeomorph p q).trans (lensSpaceConjSndHomeomorph p ![1, q⁻¹])⟩

/-! ### Section 4: Explicit low-order realizations (`S³`, `S¹ × S²`, `ℝP³`) and witnesses -/

/-- Explicit homeomorphism `L(1, 0) ≃ₜ S³` identifying the trivial lens space `LensSpace 1` with
the Euclidean unit 3-sphere `S³ ⊂ ℝ⁴`. -/
noncomputable def lensSpaceOneZeroHomeomorphSphereThree :
    LensSpace 1 (fun _ : Fin 2 ↦ (1 : (ZMod 1)ˣ)) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  (LensSpace.homeomorphSphereOne (fun _ : Fin 2 ↦ (1 : (ZMod 1)ˣ))).symm.trans
    complexTwoToEuclideanFour.unitSphereIsometryEquiv.toHomeomorph

/-- Evaluation of `lensSpaceOneZeroHomeomorphSphereThree` on quotient classes. -/
@[simp] theorem lensSpaceOneZeroHomeomorphSphereThree_mk
    (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    lensSpaceOneZeroHomeomorphSphereThree (LensSpace.mk 1 (fun _ : Fin 2 ↦ 1) x) =
      complexTwoToEuclideanFour.unitSphereIsometryEquiv x := by
  simp [lensSpaceOneZeroHomeomorphSphereThree]

/-- Explicit `(1, 0)`-surgery witness for `S³`: `unknotInvIntDehnFilling 0` fills `unknotSolidTorus`
along its meridian (`slopeValue (1, 0) = ∞`) with solid-torus-to-solid-torus gluing matrix
`glMatrixOfCoprime 1 0 1 0 _ = swap`, recovering `S³` (`heegaardGenus = 0`). -/
theorem unknotMeridianSurgery_sphereThree_witness :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4) := ⟨finrank_euclideanSpace_fin⟩
    let A : GL (Fin 2) ℤ := glMatrixOfCoprime 1 0 1 0 (by norm_num)
    (unknotInvIntDehnFilling 0).gluing.trans (Homeomorph.prodComm Circle Circle) =
        A.torusHomeomorph ∧
      A 1 0 = 1 ∧
      A 0 0 = 0 ∧
      heegaardGenus (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = 0 := by
  intro _ A
  refine ⟨?_, rfl, rfl, heegaardGenus_sphere⟩
  rw [unknotInvIntDehnFilling_gluing]
  ext x <;> simp [A, Matrix.GeneralLinearGroup.torusHomeomorph_apply,
    Matrix.GeneralLinearGroup.transvection]

/-- Explicit `ℤ`-linear equivalence `H₁(S¹ × S²; ℤ) ≃ₗ[ℤ] ℤ` via Hurewicz and the product
fundamental group `π₁(S¹ × S²) ≃* π₁(S¹) × π₁(S²) ≃* ℤ`. -/
noncomputable def circleProdSphereTwoFirstHomologyEquiv :
    ((singularChains ℤ).obj
      (TopCat.of (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))).homology 1 ≃ₗ[ℤ] ℤ := by
  have _ : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    simplyConnectedSpace_sphere_euclideanSpace (n := 2) le_rfl
  let p₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let x₀ : Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := (1, p₀)
  have _ : Unique (FundamentalGroup (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) p₀) :=
    uniqueOfSubsingleton 1
  let eprod : FundamentalGroup Circle (1 : Circle) ×
      FundamentalGroup (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) p₀ ≃*
      FundamentalGroup Circle (1 : Circle) :=
    { toFun := Prod.fst
      invFun := fun g ↦ (g, 1)
      left_inv := fun ⟨g, h⟩ ↦ Prod.ext rfl (Subsingleton.elim _ _)
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  let eπ : FundamentalGroup (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) x₀ ≃*
      Multiplicative ℤ :=
    (FundamentalGroup.prodMulEquiv (1 : Circle) p₀).trans
      (eprod.trans (Circle.fundamentalGroupMulEquiv 1))
  let eab : Group.Abelianization
      (FundamentalGroup (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) x₀) ≃*
      Multiplicative ℤ :=
    { toFun := Group.Abelianization.lift eπ.toMonoidHom
      invFun := fun z ↦ Group.Abelianization.of (eπ.symm z)
      left_inv := fun g ↦ by
        have hcomp :
            (Group.Abelianization.of.comp eπ.symm.toMonoidHom).comp
                (Group.Abelianization.lift eπ.toMonoidHom) =
              MonoidHom.id _ :=
          Group.Abelianization.hom_ext _ _ (by ext a; simp)
        exact DFunLike.congr_fun hcomp g
      right_inv := fun z ↦ by simp
      map_mul' := map_mul _ }
  let eH₁ : ((singularChains ℤ).obj
      (TopCat.of (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))).homology 1 ≃+ ℤ :=
    (HurewiczOne.hurewiczHomologyAddEquiv (X := TopCat.of _) x₀).symm.trans
      (MulEquiv.toAdditive eab)
  exact eH₁.toIntLinearEquiv

/-- Explicit `(0, 1)`-surgery witness for `S¹ × S² = L(0, 1)`: `unknotZeroDehnFilling` fills
`unknotSolidTorus` along its longitude (`slopeValue (0, 1) = 0`) with solid-torus-to-solid-torus
gluing matrix `1 = !![1, 0; 0, 1]` (`1 0` entry `0`, `0 0` entry `1`), Heegaard genus `1`, and
`H₁(S¹ × S²; ℤ) ≃ₗ[ℤ] ℤ`. -/
theorem unknotZeroSurgery_circleProdSphere_witness :
    isSolidTorusNeighborhood_unknotSolidTorus.framedBoundaryTorus.value
        isSolidTorusNeighborhood_unknotSolidTorus.framedBoundaryTorus.longitude =
        slopeValue (0, 1) ∧
      unknotZeroDehnFilling.gluing.trans (Homeomorph.prodComm Circle Circle) =
        (1 : GL (Fin 2) ℤ).torusHomeomorph ∧
      (1 : GL (Fin 2) ℤ) 1 0 = 0 ∧
      (1 : GL (Fin 2) ℤ) 0 0 = 1 ∧
      heegaardGenus (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) = 1 ∧
      Nonempty (((singularChains ℤ).obj
        (TopCat.of (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))).homology 1 ≃ₗ[ℤ] ℤ) := by
  refine ⟨?_, ?_, rfl, rfl, heegaardGenus_circle_prod_sphere,
    ⟨circleProdSphereTwoFirstHomologyEquiv⟩⟩
  · rw [FramedBoundaryTorus.value_longitude, slopeValue_of_snd_ne_zero one_ne_zero]
    simp
  · rw [unknotZeroDehnFilling_gluing, Matrix.GeneralLinearGroup.torusHomeomorph_one]
    ext x <;> rfl

private theorem zmodTwo_toCircle_one : (ZMod.toCircle (1 : ZMod 2) : ℂ) = -1 := by
  have h1 : (ZMod.toCircle (1 : ZMod 2) : ℂ) = Complex.exp (Real.pi * Complex.I) := by
    rw [ZMod.toCircle_apply]
    have hv : ZMod.val (1 : ZMod 2) = 1 := rfl
    rw [hv]
    congr 1
    push_cast
    ring
  rw [h1, Complex.exp_pi_mul_I]

private theorem lensRotation_two_one_apply (a : Multiplicative (ZMod 2))
    (x : EuclideanSpace ℂ (Fin 2)) :
    lensRotation 2 (fun _ : Fin 2 ↦ (1 : (ZMod 2)ˣ)) a x = x ∨
      lensRotation 2 (fun _ : Fin 2 ↦ (1 : (ZMod 2)ˣ)) a x = -x := by
  have ha : a.toAdd = 0 ∨ a.toAdd = 1 := by
    generalize hc : a.toAdd = c
    fin_cases c
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases ha with ha | ha
  · left
    ext i
    simp [lensRotation_apply, ha]
  · right
    ext i
    simp [lensRotation_apply, ha, zmodTwo_toCircle_one]

/-- Explicit homeomorphism `L(2, 1) ≃ₜ ℝP³` constructed by descending `complexTwoToEuclideanFour`
and matching `lensGroup 2 (fun _ ↦ 1)` orbits on `S³ ⊂ ℂ²` with antipodal `ℤˣ` orbits on
`S³ ⊂ ℝ⁴`. -/
noncomputable def lensSpaceTwoOneHomeomorphRealProjectiveThree :
    LensSpace 2 (fun _ : Fin 2 ↦ (1 : (ZMod 2)ˣ)) ≃ₜ RealProjectiveSpace 3 := by
  let eS : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ≃ᵢ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    complexTwoToEuclideanFour.unitSphereIsometryEquiv
  have hfwd : ∀ (a : Multiplicative (ZMod 2)) (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1),
      RealProjectiveSpace.mk 3 (eS (lensRotation 2 (fun _ : Fin 2 ↦ 1) a • x)) =
        RealProjectiveSpace.mk 3 (eS x) := by
    intro a x
    rcases lensRotation_two_one_apply a (x : EuclideanSpace ℂ (Fin 2)) with h | h
    · have hpt : lensRotation 2 (fun _ : Fin 2 ↦ 1) a • x = x :=
        Subtype.ext (by simpa [LinearIsometryEquiv.coe_smul_unitSphere] using h)
      rw [hpt]
    · have hpt : eS (lensRotation 2 (fun _ : Fin 2 ↦ 1) a • x) = -(eS x) := by
        apply Subtype.ext
        rw [LinearIsometryEquiv.coe_unitSphereIsometryEquiv_apply,
          LinearIsometryEquiv.coe_smul_unitSphere, h, map_neg]
        change -complexTwoToEuclideanFour (x : EuclideanSpace ℂ (Fin 2)) =
          -(eS x : EuclideanSpace ℝ (Fin 4))
        rw [LinearIsometryEquiv.coe_unitSphereIsometryEquiv_apply]
      rw [hpt, RealProjectiveSpace.mk_neg]
  have hbwd : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      LensSpace.mk 2 (fun _ : Fin 2 ↦ 1) (eS.symm (-y)) =
        LensSpace.mk 2 (fun _ : Fin 2 ↦ 1) (eS.symm y) := by
    intro y
    have hpt : eS.symm (-y) =
        lensRotation 2 (fun _ : Fin 2 ↦ 1) (Multiplicative.ofAdd (1 : ZMod 2)) • eS.symm y := by
      apply Subtype.ext
      have hlhs : ((eS.symm (-y) : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
          EuclideanSpace ℂ (Fin 2)) = -((eS.symm y : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
          EuclideanSpace ℂ (Fin 2)) := by
        rw [LinearIsometryEquiv.unitSphereIsometryEquiv_symm,
          LinearIsometryEquiv.coe_unitSphereIsometryEquiv_apply,
          LinearIsometryEquiv.coe_unitSphereIsometryEquiv_apply]
        change complexTwoToEuclideanFour.symm (-(y : EuclideanSpace ℝ (Fin 4))) =
          -complexTwoToEuclideanFour.symm (y : EuclideanSpace ℝ (Fin 4))
        exact map_neg complexTwoToEuclideanFour.symm (y : EuclideanSpace ℝ (Fin 4))
      rw [hlhs]
      ext i
      simp [LinearIsometryEquiv.coe_smul_unitSphere, lensRotation_apply, zmodTwo_toCircle_one]
    rw [hpt, LensSpace.mk_lensRotation_smul]
  refine
    { toFun := LensSpace.lift 2 (fun _ : Fin 2 ↦ 1)
        (fun x ↦ RealProjectiveSpace.mk 3 (eS x)) hfwd
      invFun := RealProjectiveSpace.lift 3
        (fun y ↦ LensSpace.mk 2 (fun _ : Fin 2 ↦ 1) (eS.symm y)) hbwd
      left_inv := fun z ↦ LensSpace.inductionOn 2 (fun _ : Fin 2 ↦ 1) z fun x ↦ by
        simp [LensSpace.lift_mk, RealProjectiveSpace.lift_mk]
      right_inv := fun z ↦ RealProjectiveSpace.inductionOn 3 z fun y ↦ by
        simp [LensSpace.lift_mk, RealProjectiveSpace.lift_mk]
      continuous_toFun := by
        rw [(LensSpace.isOpenQuotientMap_mk 2 (fun _ : Fin 2 ↦ 1)).isQuotientMap.continuous_iff]
        have hcomp : LensSpace.lift 2 (fun _ : Fin 2 ↦ 1)
            (fun x ↦ RealProjectiveSpace.mk 3 (eS x)) hfwd ∘
              LensSpace.mk 2 (fun _ : Fin 2 ↦ 1) =
            fun x ↦ RealProjectiveSpace.mk 3 (eS x) := by
          ext x
          exact LensSpace.lift_mk 2 (fun _ : Fin 2 ↦ 1) _ _ x
        rw [hcomp]
        exact (RealProjectiveSpace.continuous_mk 3).comp eS.continuous
      continuous_invFun := by
        rw [(RealProjectiveSpace.isQuotientMap_mk 3).continuous_iff]
        have hcomp : RealProjectiveSpace.lift 3
            (fun y ↦ LensSpace.mk 2 (fun _ : Fin 2 ↦ 1) (eS.symm y)) hbwd ∘
              RealProjectiveSpace.mk 3 =
            fun y ↦ LensSpace.mk 2 (fun _ : Fin 2 ↦ 1) (eS.symm y) := by
          ext y
          exact RealProjectiveSpace.lift_mk 3 _ _ y
        rw [hcomp]
        exact (LensSpace.continuous_mk 2 (fun _ : Fin 2 ↦ 1)).comp eS.symm.continuous }

/-- Evaluation of `lensSpaceTwoOneHomeomorphRealProjectiveThree` on quotient classes. -/
@[simp] theorem lensSpaceTwoOneHomeomorphRealProjectiveThree_mk
    (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    lensSpaceTwoOneHomeomorphRealProjectiveThree (LensSpace.mk 2 (fun _ : Fin 2 ↦ 1) x) =
      RealProjectiveSpace.mk 3 (complexTwoToEuclideanFour.unitSphereIsometryEquiv x) := by
  simp [lensSpaceTwoOneHomeomorphRealProjectiveThree]

/-- Evaluation of `lensSpaceTwoOneHomeomorphRealProjectiveThree.symm` on quotient classes. -/
@[simp] theorem lensSpaceTwoOneHomeomorphRealProjectiveThree_symm_mk
    (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    lensSpaceTwoOneHomeomorphRealProjectiveThree.symm (RealProjectiveSpace.mk 3 y) =
      LensSpace.mk 2 (fun _ : Fin 2 ↦ 1)
        (complexTwoToEuclideanFour.symm.unitSphereIsometryEquiv y) := by
  simp [lensSpaceTwoOneHomeomorphRealProjectiveThree]

/-- Explicit `2/1`-surgery realization of `ℝP³` via `unknotLensSpaceDehnFilling` and
`lensSpaceTwoOneHomeomorphRealProjectiveThree`, with gluing matrix `glMatrixOfCoprime 2 1 0 1`. -/
theorem unknotTwoSurgery_realProjectiveThree_witness :
    let h21 : (0 : ℤ) * (2 : ℤ) + (1 : ℤ) * (1 : ℤ) = 1 := by norm_num
    let hℓ : (((fun _ : Fin 2 ↦ (1 : (ZMod 2)ˣ)) 1 : (ZMod 2)ˣ) : ZMod 2) =
        -(1 : ℤ) * ((fun _ : Fin 2 ↦ (1 : (ZMod 2)ˣ)) 0 : (ZMod 2)ˣ) := by decide
    let F := (unknotLensSpaceDehnFilling (2 : ℕ)
      (fun _ : Fin 2 ↦ (1 : (ZMod 2)ˣ)) h21 hℓ).transHomeomorph
      lensSpaceTwoOneHomeomorphRealProjectiveThree
    F.gluing.trans (Homeomorph.prodComm Circle Circle) =
      (glMatrixOfCoprime 2 1 0 1 h21).torusHomeomorph := by
  intro h21 hℓ F
  dsimp only [F]
  rw [DehnFilling.transHomeomorph_gluing, unknotLensSpaceDehnFilling_gluing,
    torusHomeomorph_glMatrixOfCoprime]
  rfl

/-- Positive nontrivial modular-inverse witness: `L(7, 2)` and `L(7, 4)` are homeomorphic because
`2 · 4 ≡ 1 (mod 7)` (neither `4 ≡ 2` nor `4 ≡ -2 (mod 7)`). -/
theorem lensSpace_seven_two_four_homeomorph :
    Nonempty (LensSpace 7 ![1, ZMod.unitOfCoprime 2 (by decide)] ≃ₜ
      LensSpace 7 ![1, ZMod.unitOfCoprime 4 (by decide)]) := by
  refine nonempty_homeomorph_lensSpace_of_zmod_pm_inv 7
    (ZMod.unitOfCoprime 2 (by decide)) (ZMod.unitOfCoprime 4 (by decide)) ?_
  right; right; left
  apply eq_inv_of_mul_eq_one_left
  apply Units.ext
  change ((4 : ZMod 7) * (2 : ZMod 7)) = 1
  decide

/-- Positive nontrivial gluing-matrix equivalence witness for `(7, 2)` and `(7, 4)`. -/
theorem solidTorusGluingEquiv_seven_two_four :
    SolidTorusGluingEquiv (glMatrixOfCoprime 7 2 1 (-3) (by norm_num))
      (glMatrixOfCoprime 7 4 (-1) 2 (by norm_num)) := by
  refine (solidTorusGluingEquiv_glMatrixOfCoprime_iff 7
    (by norm_num : (1 : ℤ) * (7 : ℕ) + (-3) * 2 = 1)
    (by norm_num : (-1 : ℤ) * (7 : ℕ) + 2 * 4 = 1)).mpr ?_
  right; right; left
  decide

/-- Negative algebraic separation witness: the gluing matrices for `L(5, 1)` and `L(5, 2)` are not
equivalent under `SolidTorusGluingEquiv` because `2 ∉ {1, -1, 1⁻¹, -1⁻¹} (mod 5)`. -/
theorem not_solidTorusGluingEquiv_five_one_two :
    ¬ SolidTorusGluingEquiv (glMatrixOfCoprime 5 1 0 1 (by norm_num))
      (glMatrixOfCoprime 5 2 1 (-2) (by norm_num)) := by
  intro h
  have hmod := (solidTorusGluingEquiv_glMatrixOfCoprime_iff 5
    (by norm_num : (0 : ℤ) * (5 : ℕ) + 1 * 1 = 1)
    (by norm_num : (1 : ℤ) * (5 : ℕ) + (-2) * 2 = 1)).mp h
  revert hmod
  decide

/-- Negative topological separation witness: `ℝP³ ≃ₜ L(2, 1)` is not homeomorphic to `L(3, 1)`
because their fundamental-group orders `2 ≠ 3` differ. -/
theorem isEmpty_homeomorph_lensSpace_two_three :
    IsEmpty (RealProjectiveSpace 3 ≃ₜ LensSpace 3 ![1, 1]) := by
  refine ⟨fun e ↦ ?_⟩
  have h23 : (2 : ℕ) = 3 :=
    LensSpace.eq_of_homeomorph 2 (fun _ : Fin 2 ↦ (1 : (ZMod 2)ˣ))
      (![1, 1] : Fin 2 → (ZMod 3)ˣ) le_rfl le_rfl
      (lensSpaceTwoOneHomeomorphRealProjectiveThree.trans e)
  exact absurd h23 (by decide)

end LowDimTopology.LensHeegaardSplittingInterop
