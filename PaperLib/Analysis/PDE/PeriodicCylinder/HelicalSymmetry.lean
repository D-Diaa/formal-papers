/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.PeriodicCylinder.Basic
public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Defs
public import PaperLib.Analysis.FunctionSpace.UniformLocalLp.Basic

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Helical Symmetry, Slab Cylinders, and Helical Averaging

Helical symmetry group actions (`rot2`, `rotZ`, `helicalScrew`), scalar/vector helical symmetry
predicates and vanishing helical swirl, slab cylinder geometry (`slabCylinder`, `projXY`,
`lift23`, `vec3EquivProd`), and the helical averaging operators on `ℝ³` and `Cyl3 = ℝ² × 𝕋`.

## Main declarations

* `PeriodicCylinder.rot2`, `PeriodicCylinder.rotZ`: planar and vertical-axis linear isometry
  rotations.
* `PeriodicCylinder.helicalScrew`: generalized helical screw transformation
  `S_{σ,θ}(x) = R_{σθ} x + θ e₃`, its group laws, measure preservation, and horizontal-radius
  invariance.
* `PeriodicCylinder.IsHelicalScalar`, `PeriodicCylinder.IsHelicalVector`,
  `PeriodicCylinder.HasVanishingHelicalSwirl`: helical symmetry predicates, `2π`-periodicity in
  `x₃` when `|σ| = 1`, slice reconstruction, and `[Nontrivial]` positive/negative witnesses.
* `PeriodicCylinder.slabCylinder`, `PeriodicCylinder.projXY`, `PeriodicCylinder.lift23`,
  `PeriodicCylinder.vec3EquivProd`: slab cylinders `C(x, r) ⊆ ℝ³` and volume-preserving product
  decomposition `ℝ³ ≃ᵐ ℝ² × ℝ`.
* `PeriodicCylinder.helicalAvgScalar`, `PeriodicCylinder.helicalAvgVec`,
  `PeriodicCylinder.helicalAvgCyl3Vec`: helical averaging operators, symmetry idempotence,
  divergence commutation `spatialDiv_helicalAvgVec`, cylinder support preservation, and
  `L²` / `L²_uloc` non-expansion (`eLpNorm_helicalAvgVec_slabCylinder_le`,
  `eLpNorm_helicalAvgCyl3Vec_verticalCylinder_le`, `eUlocLpNorm_helicalAvgCyl3Vec_le`).
-/

@[expose] public section

noncomputable section

namespace PeriodicCylinder

open Filter Function MeasureTheory Metric Real Set WithLp
open PaperLib.MeasureTheory (eUlocLpNorm eUlocLpNorm_le_iff le_eUlocLpNorm)
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

/-- Positivity of the vertical period `2π` on `AddCircle (2 * Real.pi)`. -/
local instance instFactTwoPiPosHelicalSymmetry : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### 1. Planar and Vertical-Axis Rotations and the Helical Screw Group -/

section RotationsAndScrew

/-- Planar rotation `R₂(θ)` on `EuclideanSpace ℝ (Fin 2)` with matrix
`[[cos θ, sin θ], [-sin θ, cos θ]]`. -/
def rot2 (θ : ℝ) : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := toLp 2 ![cos θ * x 0 + sin θ * x 1, -sin θ * x 0 + cos θ * x 1]
  invFun x := toLp 2 ![cos (-θ) * x 0 + sin (-θ) * x 1, -sin (-θ) * x 0 + cos (-θ) * x 1]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp <;> ring
  left_inv x := by
    ext i; fin_cases i <;> simp <;>
      [linear_combination x 0 * cos_sq_add_sin_sq θ; linear_combination x 1 * cos_sq_add_sin_sq θ]
  right_inv x := by
    ext i; fin_cases i <;> simp <;>
      [linear_combination x 0 * cos_sq_add_sin_sq θ; linear_combination x 1 * cos_sq_add_sin_sq θ]
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    change (cos θ * x 0 + sin θ * x 1) ^ 2 + (-sin θ * x 0 + cos θ * x 1) ^ 2 = x 0 ^ 2 + x 1 ^ 2
    linear_combination (x 0 ^ 2 + x 1 ^ 2) * cos_sq_add_sin_sq θ

@[simp, grind =] theorem rot2_apply_zero (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rot2 θ x 0 = cos θ * x 0 + sin θ * x 1 := rfl

@[simp, grind =] theorem rot2_apply_one (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rot2 θ x 1 = -sin θ * x 0 + cos θ * x 1 := rfl

@[simp] theorem rot2_zero : rot2 0 = LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)) := by
  ext x i; fin_cases i <;> simp

theorem rot2_add (θ₁ θ₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rot2 (θ₁ + θ₂) x = rot2 θ₁ (rot2 θ₂ x) := by
  ext i; fin_cases i <;> simp [cos_add, sin_add] <;> ring

@[simp] theorem rot2_symm (θ : ℝ) : (rot2 θ).symm = rot2 (-θ) := by ext x i; fin_cases i <;> rfl

theorem rot2_two_pi : rot2 (2 * π) = LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)) := by
  ext x i; fin_cases i <;> simp

theorem rot2_measurePreserving (θ : ℝ) : MeasurePreserving (rot2 θ) volume volume :=
  (rot2 θ).measurePreserving

@[fun_prop] theorem continuous_rot2_apply :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ rot2 p.1 p.2) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  have hc : ∀ j : Fin 2, Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ p.2 j) :=
    fun j ↦ (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) j).comp continuous_snd
  fin_cases i
  · exact ((continuous_cos.comp continuous_fst).mul (hc 0)).add
      ((continuous_sin.comp continuous_fst).mul (hc 1))
  · exact (((continuous_sin.comp continuous_fst).neg).mul (hc 0)).add
      ((continuous_cos.comp continuous_fst).mul (hc 1))

/-- Rotation around the vertical `x₂`-axis by angle `θ` with matrix
`[[cos θ, sin θ, 0], [-sin θ, cos θ, 0], [0, 0, 1]]`. -/
def rotZ (θ : ℝ) : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun x := toLp 2 ![cos θ * x 0 + sin θ * x 1, -sin θ * x 0 + cos θ * x 1, x 2]
  invFun x := toLp 2 ![cos (-θ) * x 0 + sin (-θ) * x 1, -sin (-θ) * x 0 + cos (-θ) * x 1, x 2]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp <;> ring
  left_inv x := by
    ext i; fin_cases i <;> simp <;>
      [linear_combination x 0 * cos_sq_add_sin_sq θ; linear_combination x 1 * cos_sq_add_sin_sq θ]
  right_inv x := by
    ext i; fin_cases i <;> simp <;>
      [linear_combination x 0 * cos_sq_add_sin_sq θ; linear_combination x 1 * cos_sq_add_sin_sq θ]
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    change (cos θ * x 0 + sin θ * x 1) ^ 2 + (-sin θ * x 0 + cos θ * x 1) ^ 2 + x 2 ^ 2 =
      x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2
    linear_combination (x 0 ^ 2 + x 1 ^ 2) * cos_sq_add_sin_sq θ

@[simp, grind =] theorem rotZ_apply_zero (θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    rotZ θ x 0 = cos θ * x 0 + sin θ * x 1 := rfl

@[simp, grind =] theorem rotZ_apply_one (θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    rotZ θ x 1 = -sin θ * x 0 + cos θ * x 1 := rfl

@[simp, grind =] theorem rotZ_apply_two (θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    rotZ θ x 2 = x 2 := rfl

@[simp] theorem rotZ_zero : rotZ 0 = LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)) := by
  ext x i; fin_cases i <;> simp

theorem rotZ_add (θ₁ θ₂ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    rotZ (θ₁ + θ₂) x = rotZ θ₁ (rotZ θ₂ x) := by
  ext i; fin_cases i <;> simp [cos_add, sin_add] <;> ring

@[simp] theorem rotZ_symm (θ : ℝ) : (rotZ θ).symm = rotZ (-θ) := by ext x i; fin_cases i <;> rfl

theorem rotZ_two_pi : rotZ (2 * π) = LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)) := by
  ext x i; fin_cases i <;> simp

theorem rotZ_two_pi_mul_int (k : ℤ) :
    rotZ (2 * π * k) = LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)) := by
  have hcos : cos (2 * π * (k : ℝ)) = 1 := by simpa [mul_comm] using cos_int_mul_two_pi k
  have hsin : sin (2 * π * (k : ℝ)) = 0 := by
    simpa [show 2 * π * (k : ℝ) = ((2 * k : ℤ) : ℝ) * π by push_cast; ring] using
      sin_int_mul_pi (2 * k)
  ext x i; fin_cases i <;> simp [hcos, hsin]

theorem fderiv_rotZ (θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (rotZ θ) x = (rotZ θ).toContinuousLinearEquiv.toContinuousLinearMap :=
  (rotZ θ).toContinuousLinearEquiv.toContinuousLinearMap.fderiv

@[fun_prop] theorem contDiff_rotZ_apply :
    ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ rotZ p.1 p.2) := by
  refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.contDiff.comp
    (contDiff_pi.mpr fun i ↦ ?_)
  have hc : ∀ j : Fin 3, ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ p.2 j) :=
    fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp contDiff_snd
  fin_cases i
  · exact ((contDiff_cos.comp contDiff_fst).mul (hc 0)).add
      ((contDiff_sin.comp contDiff_fst).mul (hc 1))
  · exact (((contDiff_sin.comp contDiff_fst).neg).mul (hc 0)).add
      ((contDiff_cos.comp contDiff_fst).mul (hc 1))
  · exact hc 2

@[fun_prop] theorem continuous_rotZ_apply :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ rotZ p.1 p.2) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  have hc : ∀ j : Fin 3, Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ p.2 j) :=
    fun j ↦ (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) j).comp continuous_snd
  fin_cases i
  · exact ((continuous_cos.comp continuous_fst).mul (hc 0)).add
      ((continuous_sin.comp continuous_fst).mul (hc 1))
  · exact (((continuous_sin.comp continuous_fst).neg).mul (hc 0)).add
      ((continuous_cos.comp continuous_fst).mul (hc 1))
  · exact hc 2

theorem rotZ_measurePreserving (θ : ℝ) : MeasurePreserving (rotZ θ) volume volume :=
  (rotZ θ).measurePreserving

/-- Generalized helical screw transformation `S_{σ,θ}(x) = R_{σθ} x + θ e₃`
(where `σ = 1` gives `S_θ` and `σ = -1` matches the right-handed helix `(cos z, sin z, z)`). -/
def helicalScrew (σ θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  rotZ (σ * θ) x + θ • EuclideanSpace.single 2 1

theorem helicalScrew_def (σ θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    helicalScrew σ θ x = rotZ (σ * θ) x + θ • EuclideanSpace.single 2 1 := rfl

@[simp, grind =] theorem helicalScrew_apply_zero (σ θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    helicalScrew σ θ x 0 = cos (σ * θ) * x 0 + sin (σ * θ) * x 1 := by simp [helicalScrew_def]

@[simp, grind =] theorem helicalScrew_apply_one (σ θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    helicalScrew σ θ x 1 = -sin (σ * θ) * x 0 + cos (σ * θ) * x 1 := by simp [helicalScrew_def]

@[simp, grind =] theorem helicalScrew_apply_two (σ θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    helicalScrew σ θ x 2 = x 2 + θ := by simp [helicalScrew_def]

@[simp] theorem helicalScrew_zero (σ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    helicalScrew σ 0 x = x := by simp [helicalScrew_def]

theorem helicalScrew_add (σ θ₁ θ₂ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    helicalScrew σ (θ₁ + θ₂) x = helicalScrew σ θ₁ (helicalScrew σ θ₂ x) := by
  ext i; fin_cases i <;>
    [simp [mul_add, cos_add, sin_add]; simp [mul_add, cos_add, sin_add]; simp] <;> ring

@[simp] theorem helicalScrew_neg_comp (σ θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    helicalScrew σ (-θ) (helicalScrew σ θ x) = x := by
  rw [← helicalScrew_add, neg_add_cancel, helicalScrew_zero]

@[simp] theorem helicalScrew_comp_neg (σ θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    helicalScrew σ θ (helicalScrew σ (-θ) x) = x := by
  rw [← helicalScrew_add, add_neg_cancel, helicalScrew_zero]

/-- Lebesgue measure on `ℝ³` is preserved by `helicalScrew σ θ` for every `σ, θ : ℝ`. -/
theorem helicalScrew_measurePreserving (σ θ : ℝ) :
    MeasurePreserving (helicalScrew σ θ) volume volume :=
  (measurePreserving_add_right volume (θ • EuclideanSpace.single 2 (1 : ℝ))).comp
    (rotZ_measurePreserving (σ * θ))

/-- `helicalScrew` preserves the squared horizontal radius `x₀² + x₁²`. -/
theorem helicalScrew_norm_horiz_sq (σ θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    helicalScrew σ θ x 0 ^ 2 + helicalScrew σ θ x 1 ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  simp only [helicalScrew_apply_zero, helicalScrew_apply_one]
  linear_combination (x 0 ^ 2 + x 1 ^ 2) * cos_sq_add_sin_sq (σ * θ)

/-- `helicalScrew` preserves the horizontal radius `√(x₀² + x₁²)`. -/
theorem helicalScrew_norm_horiz (σ θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    sqrt (helicalScrew σ θ x 0 ^ 2 + helicalScrew σ θ x 1 ^ 2) = sqrt (x 0 ^ 2 + x 1 ^ 2) := by
  rw [helicalScrew_norm_horiz_sq]

@[fun_prop] theorem contDiff_helicalScrew (σ θ : ℝ) : ContDiff ℝ ∞ (helicalScrew σ θ) :=
  ((rotZ (σ * θ)).toContinuousLinearEquiv.toContinuousLinearMap.contDiff).add contDiff_const

@[fun_prop] theorem contDiff_helicalScrew_joint (σ : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ helicalScrew σ p.1 p.2) :=
  (contDiff_rotZ_apply.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)).add
    (contDiff_fst.smul contDiff_const)

@[fun_prop] theorem continuous_helicalScrew_joint (σ : ℝ) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ helicalScrew σ p.1 p.2) :=
  (continuous_rotZ_apply.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd)).add
    (continuous_fst.smul continuous_const)

@[fun_prop] theorem continuous_helicalScrew_left (σ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    Continuous (fun s : ℝ ↦ helicalScrew σ s x) :=
  (continuous_rotZ_apply.comp ((continuous_const.mul continuous_id).prodMk continuous_const)).add
    (continuous_id.smul continuous_const)

theorem fderiv_helicalScrew (σ θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (helicalScrew σ θ) x =
      (rotZ (σ * θ)).toContinuousLinearEquiv.toContinuousLinearMap := by
  change fderiv ℝ (fun y ↦ rotZ (σ * θ) y + θ • EuclideanSpace.single 2 (1 : ℝ)) x = _
  rw [fderiv_add_const, fderiv_rotZ]

end RotationsAndScrew

/-! ### 2. Helical Symmetry Predicates, Periodicity, Slice Reconstruction, and Witnesses -/

section HelicalPredicates

/-- A scalar field `f : ℝ³ → ℝ` is `σ`-helical if `f (S_{σ,θ} x) = f x` for all `θ` and `x`. -/
def IsHelicalScalar (σ : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  ∀ θ x, f (helicalScrew σ θ x) = f x

/-- A vector field `v : ℝ³ → ℝ³` is `σ`-helical if `v (S_{σ,θ} x) = R_{σθ}(v x)` for all `θ`
and `x`. -/
def IsHelicalVector (σ : ℝ) (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ θ x, v (helicalScrew σ θ x) = rotZ (σ * θ) (v x)

/-- A vector field `v : ℝ³ → ℝ³` has vanishing `σ`-helical swirl if `v(x) · (σ x₁, -σ x₀, 1) = 0`
for all `x ∈ ℝ³`. -/
def HasVanishingHelicalSwirl (σ : ℝ)
    (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ x, inner ℝ (v x) (toLp 2 ![σ * x 1, -σ * x 0, 1]) = 0

theorem isHelicalScalar_def (σ : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    IsHelicalScalar σ f = (∀ θ x, f (helicalScrew σ θ x) = f x) := rfl

theorem isHelicalVector_def (σ : ℝ) (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    IsHelicalVector σ v = (∀ θ x, v (helicalScrew σ θ x) = rotZ (σ * θ) (v x)) := rfl

theorem hasVanishingHelicalSwirl_def (σ : ℝ)
    (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    HasVanishingHelicalSwirl σ v =
      (∀ x, inner ℝ (v x) (toLp 2 ![σ * x 1, -σ * x 0, 1]) = 0) := rfl

@[simp, grind =] theorem isHelicalScalar_iff {σ : ℝ} {f : EuclideanSpace ℝ (Fin 3) → ℝ} :
    IsHelicalScalar σ f ↔ ∀ θ x, f (helicalScrew σ θ x) = f x := Iff.rfl

@[simp, grind =] theorem isHelicalVector_iff {σ : ℝ}
    {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} :
    IsHelicalVector σ v ↔ ∀ θ x, v (helicalScrew σ θ x) = rotZ (σ * θ) (v x) := Iff.rfl

@[simp, grind =] theorem hasVanishingHelicalSwirl_iff {σ : ℝ}
    {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} :
    HasVanishingHelicalSwirl σ v ↔
      ∀ x, inner ℝ (v x) (toLp 2 ![σ * x 1, -σ * x 0, 1]) = 0 := Iff.rfl

theorem isHelicalScalar_const (σ c : ℝ) : IsHelicalScalar σ (fun _ ↦ c) := fun _ _ ↦ rfl

theorem isHelicalScalar_zero (σ : ℝ) : IsHelicalScalar σ 0 := isHelicalScalar_const σ 0

theorem IsHelicalScalar.neg {σ : ℝ} {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : IsHelicalScalar σ f) :
    IsHelicalScalar σ (-f) := fun θ x ↦ by simp [hf θ x]

theorem IsHelicalScalar.add {σ : ℝ} {f g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : IsHelicalScalar σ f) (hg : IsHelicalScalar σ g) : IsHelicalScalar σ (f + g) :=
  fun θ x ↦ by simp [hf θ x, hg θ x]

theorem IsHelicalScalar.sub {σ : ℝ} {f g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : IsHelicalScalar σ f) (hg : IsHelicalScalar σ g) : IsHelicalScalar σ (f - g) :=
  fun θ x ↦ by simp [hf θ x, hg θ x]

theorem IsHelicalScalar.smul {σ : ℝ} {f : EuclideanSpace ℝ (Fin 3) → ℝ} (c : ℝ)
    (hf : IsHelicalScalar σ f) : IsHelicalScalar σ (c • f) := fun θ x ↦ by simp [hf θ x]

theorem IsHelicalScalar.mul {σ : ℝ} {f g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : IsHelicalScalar σ f) (hg : IsHelicalScalar σ g) : IsHelicalScalar σ (f * g) :=
  fun θ x ↦ by simp [hf θ x, hg θ x]

theorem isHelicalVector_zero (σ : ℝ) : IsHelicalVector σ 0 := fun _ _ ↦ by simp

theorem IsHelicalVector.neg {σ : ℝ} {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hv : IsHelicalVector σ v) : IsHelicalVector σ (-v) := fun θ x ↦ by simp [hv θ x]

theorem IsHelicalVector.add {σ : ℝ} {v w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hv : IsHelicalVector σ v) (hw : IsHelicalVector σ w) : IsHelicalVector σ (v + w) :=
  fun θ x ↦ by simp [hv θ x, hw θ x]

theorem IsHelicalVector.sub {σ : ℝ} {v w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hv : IsHelicalVector σ v) (hw : IsHelicalVector σ w) : IsHelicalVector σ (v - w) :=
  fun θ x ↦ by simp [hv θ x, hw θ x]

theorem IsHelicalVector.smul {σ : ℝ} {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (c : ℝ) (hv : IsHelicalVector σ v) : IsHelicalVector σ (c • v) := fun θ x ↦ by simp [hv θ x]

theorem hasVanishingHelicalSwirl_zero (σ : ℝ) : HasVanishingHelicalSwirl σ 0 := fun _ ↦ by simp

theorem HasVanishingHelicalSwirl.neg {σ : ℝ}
    {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hv : HasVanishingHelicalSwirl σ v) :
    HasVanishingHelicalSwirl σ (-v) := fun x ↦ by rw [Pi.neg_apply, inner_neg_left, hv x, neg_zero]

theorem HasVanishingHelicalSwirl.add {σ : ℝ}
    {v w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hv : HasVanishingHelicalSwirl σ v) (hw : HasVanishingHelicalSwirl σ w) :
    HasVanishingHelicalSwirl σ (v + w) := fun x ↦ by
  rw [Pi.add_apply, inner_add_left, hv x, hw x, add_zero]

theorem HasVanishingHelicalSwirl.sub {σ : ℝ}
    {v w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hv : HasVanishingHelicalSwirl σ v) (hw : HasVanishingHelicalSwirl σ w) :
    HasVanishingHelicalSwirl σ (v - w) := fun x ↦ by
  rw [Pi.sub_apply, inner_sub_left, hv x, hw x, sub_zero]

theorem HasVanishingHelicalSwirl.smul {σ : ℝ}
    {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (c : ℝ)
    (hv : HasVanishingHelicalSwirl σ v) : HasVanishingHelicalSwirl σ (c • v) := fun x ↦ by
  rw [Pi.smul_apply, inner_smul_left, RCLike.conj_to_real, hv x, mul_zero]

/-- The pointwise Euclidean norm of a `σ`-helical vector field is a `σ`-helical scalar field. -/
theorem IsHelicalVector.norm_isHelicalScalar {σ : ℝ}
    {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hv : IsHelicalVector σ v) :
    IsHelicalScalar σ (fun x ↦ ‖v x‖) := fun θ x ↦ by
  dsimp only; rw [hv θ x, (rotZ (σ * θ)).norm_map]

private lemma rotZ_abs_one_two_pi {σ : ℝ} (hσ : |σ| = 1) :
    rotZ (σ * (2 * π)) = LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)) := by
  rcases abs_eq zero_le_one |>.mp hσ with rfl | rfl <;>
    [simpa using rotZ_two_pi; (ext y i; fin_cases i <;> simp)]

private lemma helicalScrew_two_pi_eq_add {σ : ℝ} (hσ : |σ| = 1) (x : EuclideanSpace ℝ (Fin 3)) :
    helicalScrew σ (2 * π) x = x + toLp 2 ![0, 0, 2 * π] := by
  rw [helicalScrew_def, rotZ_abs_one_two_pi hσ]; ext i; fin_cases i <;> simp

/-- Every `σ`-helical scalar field with `|σ| = 1` is `2π`-periodic in `x₂`. -/
theorem IsHelicalScalar.periodic_third {σ : ℝ} (hσ : |σ| = 1)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : IsHelicalScalar σ f)
    (x : EuclideanSpace ℝ (Fin 3)) : f (x + toLp 2 ![0, 0, 2 * π]) = f x := by
  rw [← helicalScrew_two_pi_eq_add hσ x, hf]

/-- Every `σ`-helical vector field with `|σ| = 1` is `2π`-periodic in `x₂`. -/
theorem IsHelicalVector.periodic_third {σ : ℝ} (hσ : |σ| = 1)
    {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hv : IsHelicalVector σ v)
    (x : EuclideanSpace ℝ (Fin 3)) : v (x + toLp 2 ![0, 0, 2 * π]) = v x := by
  rw [← helicalScrew_two_pi_eq_add hσ x, hv, rotZ_abs_one_two_pi hσ]; rfl

private lemma helicalScrew_reconstruct_eq (σ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    helicalScrew σ (x 2) (rotZ (-σ * x 2) (toLp 2 ![x 0, x 1, 0])) = x := by
  rw [helicalScrew_def, ← rotZ_add, show σ * x 2 + -σ * x 2 = 0 by ring, rotZ_zero]
  ext i; fin_cases i <;> simp

/-- Vertical slice reconstruction for `σ`-helical scalar fields:
`f x = f (R_{-σ x₂}(x₀, x₁, 0))`. -/
theorem IsHelicalScalar.eq_slice {σ : ℝ} {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : IsHelicalScalar σ f) (x : EuclideanSpace ℝ (Fin 3)) :
    f x = f (rotZ (-σ * x 2) (toLp 2 ![x 0, x 1, 0])) := by
  conv_lhs => rw [← helicalScrew_reconstruct_eq σ x, hf]

/-- Vertical slice reconstruction for `σ`-helical vector fields:
`v x = R_{σ x₂}(v (R_{-σ x₂}(x₀, x₁, 0)))`. -/
theorem IsHelicalVector.eq_rotZ_slice {σ : ℝ}
    {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hv : IsHelicalVector σ v)
    (x : EuclideanSpace ℝ (Fin 3)) :
    v x = rotZ (σ * x 2) (v (rotZ (-σ * x 2) (toLp 2 ![x 0, x 1, 0]))) := by
  conv_lhs => rw [← helicalScrew_reconstruct_eq σ x, hv]

/-- Positive witness for `IsHelicalScalar`: `x ↦ x₀² + x₁²`. -/
theorem isHelicalScalar_horiz_norm_sq (σ : ℝ) :
    IsHelicalScalar σ (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0 ^ 2 + x 1 ^ 2) :=
  fun θ x ↦ helicalScrew_norm_horiz_sq σ θ x

/-- Negative witness for `IsHelicalScalar`: `x ↦ x₂`. -/
theorem not_isHelicalScalar_coord_two (σ : ℝ) :
    ¬ IsHelicalScalar σ (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) := fun h ↦ by
  have h1 := h 1 0; simp at h1

/-- Positive witness for `IsHelicalVector`: `(x₀, x₁, 0)`. -/
theorem isHelicalVector_horiz_radial (σ : ℝ) :
    IsHelicalVector σ (fun x : EuclideanSpace ℝ (Fin 3) ↦ toLp 2 ![x 0, x 1, 0]) := fun θ x ↦ by
  ext i; fin_cases i <;> simp

/-- Positive witness for `IsHelicalVector`: `(σ x₁, -σ x₀, 1)`. -/
theorem isHelicalVector_helicalKilling (σ : ℝ) :
    IsHelicalVector σ (fun x : EuclideanSpace ℝ (Fin 3) ↦ toLp 2 ![σ * x 1, -σ * x 0, 1]) :=
  fun θ x ↦ by ext i; fin_cases i <;> simp <;> ring

/-- Negative witness for `IsHelicalVector`: `(0, 0, x₂)`. -/
theorem not_isHelicalVector_coord_two (σ : ℝ) :
    ¬ IsHelicalVector σ
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2 • EuclideanSpace.single 2 (1 : ℝ)) := fun h ↦ by
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) (h 1 0); simp at h1

/-- Positive witness for `HasVanishingHelicalSwirl`: `(x₀, x₁, 0)`. -/
theorem hasVanishingHelicalSwirl_horiz_radial (σ : ℝ) :
    HasVanishingHelicalSwirl σ (fun x : EuclideanSpace ℝ (Fin 3) ↦ toLp 2 ![x 0, x 1, 0]) :=
  fun x ↦ by rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [Fin.isValue]; ring

/-- Negative witness for `HasVanishingHelicalSwirl`: `(σ x₁, -σ x₀, 1)`. -/
theorem not_hasVanishingHelicalSwirl_helicalKilling (σ : ℝ) :
    ¬ HasVanishingHelicalSwirl σ
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ toLp 2 ![σ * x 1, -σ * x 0, 1]) := fun h ↦ by
  have h0 := h 0; rw [PiLp.inner_apply, Fin.sum_univ_three] at h0; simp at h0

end HelicalPredicates

/-! ### 3. Slab Cylinders and Volume-Preserving Product Decomposition `ℝ³ ≃ᵐ ℝ² × ℝ` -/

section SlabCylinderGeometry

/-- Open cylinder slab `C(x, r) = {y ∈ ℝ³ | (y₀ - x₀)² + (y₁ - x₁)² < r² ∧ y₂ ∈ [-π, π)}`
representing `C(x, r) ⊆ ℝ² × 𝕋` inside `ℝ³`. -/
def slabCylinder (x : EuclideanSpace ℝ (Fin 3)) (r : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {y | (y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2 < r ^ 2 ∧ y 2 ∈ Ico (-π) π}

theorem slabCylinder_def (x : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    slabCylinder x r = {y | (y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2 < r ^ 2 ∧ y 2 ∈ Ico (-π) π} := rfl

@[simp, grind =] theorem mem_slabCylinder {x y : EuclideanSpace ℝ (Fin 3)} {r : ℝ} :
    y ∈ slabCylinder x r ↔ (y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2 < r ^ 2 ∧ y 2 ∈ Ico (-π) π := Iff.rfl

@[measurability] theorem measurableSet_slabCylinder (x : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    MeasurableSet (slabCylinder x r) :=
  ((((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).sub continuous_const).pow 2 |>.add
    (((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1).sub
      continuous_const).pow 2)).measurable measurableSet_Iio).inter
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).measurable measurableSet_Ico)

/-- Horizontal projection `(x₀, x₁, x₂) ↦ (x₀, x₁)` from `ℝ³` to `ℝ²`. -/
def projXY (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) := toLp 2 ![x 0, x 1]

/-- Lifting `(w, z) ↦ (w₀, w₁, z)` from `ℝ² × ℝ` to `ℝ³`. -/
def lift23 (w : EuclideanSpace ℝ (Fin 2)) (z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  toLp 2 ![w 0, w 1, z]

theorem projXY_def (x : EuclideanSpace ℝ (Fin 3)) : projXY x = toLp 2 ![x 0, x 1] := rfl

theorem lift23_def (w : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    lift23 w z = toLp 2 ![w 0, w 1, z] := rfl

@[simp, grind =] theorem projXY_apply_zero (x : EuclideanSpace ℝ (Fin 3)) :
    projXY x 0 = x 0 := rfl

@[simp, grind =] theorem projXY_apply_one (x : EuclideanSpace ℝ (Fin 3)) :
    projXY x 1 = x 1 := rfl

@[simp, grind =] theorem lift23_apply_zero (w : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    lift23 w z 0 = w 0 := rfl

@[simp, grind =] theorem lift23_apply_one (w : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    lift23 w z 1 = w 1 := rfl

@[simp, grind =] theorem lift23_apply_two (w : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    lift23 w z 2 = z := rfl

@[simp] theorem projXY_lift23 (w : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    projXY (lift23 w z) = w := by ext i; fin_cases i <;> rfl

@[simp] theorem lift23_projXY (x : EuclideanSpace ℝ (Fin 3)) :
    lift23 (projXY x) (x 2) = x := by ext i; fin_cases i <;> rfl

theorem norm_projXY_sub_sq (x y : EuclideanSpace ℝ (Fin 3)) :
    ‖projXY y - projXY x‖ ^ 2 = (y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

theorem mem_slabCylinder_iff_ball {x y : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hr : 0 < r) :
    y ∈ slabCylinder x r ↔ projXY y ∈ ball (projXY x) r ∧ y 2 ∈ Ico (-π) π := by
  rw [mem_slabCylinder, mem_ball, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hr.le,
    norm_projXY_sub_sq]

/-- Volume-preserving measurable equivalence `ℝ³ ≃ᵐ ℝ² × ℝ`. -/
def vec3EquivProd : EuclideanSpace ℝ (Fin 3) ≃ᵐ EuclideanSpace ℝ (Fin 2) × ℝ where
  toFun y := (projXY y, y 2)
  invFun p := lift23 p.1 p.2
  left_inv y := lift23_projXY y
  right_inv p := Prod.ext (projXY_lift23 p.1 p.2) (lift23_apply_two p.1 p.2)
  measurable_toFun :=
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
      fin_cases i <;> exact PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) _)).measurable.prodMk
      (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).measurable
  measurable_invFun := ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
    fin_cases i
    · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp continuous_fst
    · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp continuous_fst
    · exact continuous_snd)).measurable

@[simp, grind =] theorem vec3EquivProd_apply (y : EuclideanSpace ℝ (Fin 3)) :
    vec3EquivProd y = (projXY y, y 2) := rfl

@[simp, grind =] theorem vec3EquivProd_symm_apply (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    vec3EquivProd.symm p = lift23 p.1 p.2 := rfl

/-- `vec3EquivProd` preserves Lebesgue measure between `ℝ³` and `ℝ² × ℝ`. -/
theorem measurePreserving_vec3EquivProd : MeasurePreserving vec3EquivProd volume volume := by
  have h1 := PiLp.volume_preserving_ofLp (Fin 3)
  have h2 := volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2
  have h3 : MeasurePreserving (Prod.swap : ℝ × (Fin 2 → ℝ) → (Fin 2 → ℝ) × ℝ) volume volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]; exact Measure.measurePreserving_swap
  have h4 : MeasurePreserving (Prod.map (toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2))
      (id : ℝ → ℝ)) volume volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact (PiLp.volume_preserving_toLp (Fin 2)).prod (MeasurePreserving.id volume)
  convert h4.comp (h3.comp (h2.comp h1)) using 1; funext y
  exact Prod.ext (by ext i; fin_cases i <;> rfl) rfl

end SlabCylinderGeometry

/-! ### 4. Helical Averaging Operators on `ℝ³` and `Cyl3 = ℝ² × 𝕋` -/

section HelicalAveraging

/-- Helical averaging operator on scalar fields `f : ℝ³ → ℝ`:
`f̄(x) = (2π)⁻¹ ∫₀^{2π} f(S_{σ,s}(x)) ds`. -/
def helicalAvgScalar (σ : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (2 * π)⁻¹ * ∫ s in (0 : ℝ)..(2 * π), f (helicalScrew σ s x)

theorem helicalAvgScalar_def (σ : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    helicalAvgScalar σ f x = (2 * π)⁻¹ * ∫ s in (0 : ℝ)..(2 * π), f (helicalScrew σ s x) := rfl

/-- Helical averaging operator on vector fields `v : ℝ³ → ℝ³`:
`v̄(x) = (2π)⁻¹ ∫₀^{2π} R_{-σs}(v(S_{σ,s}(x))) ds`. -/
def helicalAvgVec (σ : ℝ) (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (2 * π)⁻¹ • ∫ s in (0 : ℝ)..(2 * π), rotZ (-σ * s) (v (helicalScrew σ s x))

theorem helicalAvgVec_def (σ : ℝ) (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    helicalAvgVec σ v x =
      (2 * π)⁻¹ • ∫ s in (0 : ℝ)..(2 * π), rotZ (-σ * s) (v (helicalScrew σ s x)) := rfl

/-- Helical averaging of a `2π`-periodic scalar field produces a `σ`-helical scalar field when
`|σ| = 1`. -/
theorem isHelicalScalar_helicalAvgScalar {σ : ℝ} (hσ : |σ| = 1)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf_per : ∀ x, f (x + toLp 2 ![0, 0, 2 * π]) = f x) :
    IsHelicalScalar σ (helicalAvgScalar σ f) := by
  intro θ x; simp only [helicalAvgScalar_def]; congr 1
  have hper : Function.Periodic (fun s : ℝ ↦ f (helicalScrew σ s x)) (2 * π) := fun s ↦ by
    dsimp only; rw [add_comm s (2 * π), helicalScrew_add, helicalScrew_two_pi_eq_add hσ, hf_per]
  simp_rw [fun s ↦ show f (helicalScrew σ s (helicalScrew σ θ x)) =
      f (helicalScrew σ (s + θ) x) by rw [helicalScrew_add]]
  rw [intervalIntegral.integral_comp_add_right (fun s : ℝ ↦ f (helicalScrew σ s x)) θ,
    zero_add, add_comm (2 * π) θ, hper.intervalIntegral_add_eq θ 0, zero_add]

/-- Helical averaging of a `2π`-periodic continuous vector field produces a `σ`-helical vector
field when `|σ| = 1`. -/
theorem isHelicalVector_helicalAvgVec {σ : ℝ} (hσ : |σ| = 1)
    {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hv_cont : Continuous v) (hv_per : ∀ x, v (x + toLp 2 ![0, 0, 2 * π]) = v x) :
    IsHelicalVector σ (helicalAvgVec σ v) := by
  intro θ x; simp only [helicalAvgVec_def, map_smul]; congr 1
  let g : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ rotZ (-σ * s) (v (helicalScrew σ s x))
  have hg_cont : Continuous g := continuous_rotZ_apply.comp
    ((continuous_const.mul continuous_id).prodMk (hv_cont.comp (continuous_helicalScrew_left σ x)))
  have hg_per : Function.Periodic g (2 * π) := fun s ↦ by
    dsimp only [g]
    rw [add_comm s (2 * π), helicalScrew_add, helicalScrew_two_pi_eq_add hσ, hv_per,
      show -σ * (2 * π + s) = -σ * (2 * π) + -σ * s by ring, rotZ_add]
    rcases abs_eq zero_le_one |>.mp hσ with rfl | rfl
    · have h : rotZ (-1 * (2 * π)) =
          LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)) := by ext y i; fin_cases i <;> simp
      rw [h]; rfl
    · rw [show -(-1 : ℝ) * (2 * π) = 2 * π by ring, rotZ_two_pi]; rfl
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (rotZ (σ * θ)).toContinuousLinearEquiv.toContinuousLinearMap
  have hrew : ∀ s : ℝ, rotZ (-σ * s) (v (helicalScrew σ s (helicalScrew σ θ x))) =
      L (g (s + θ)) := fun s ↦ by
    dsimp only [g, L]; rw [helicalScrew_add]
    change rotZ (-σ * s) _ = rotZ (σ * θ) (rotZ (-σ * (s + θ)) _)
    rw [← rotZ_add]; congr 2; ring
  have hg_shift : IntervalIntegrable (fun s : ℝ ↦ g (s + θ)) volume 0 (2 * π) :=
    (hg_cont.comp (continuous_id.add continuous_const)).intervalIntegrable 0 (2 * π)
  simp_rw [hrew]
  change ∫ s in (0 : ℝ)..(2 * π), L (g (s + θ)) = L (∫ s in (0 : ℝ)..(2 * π), g s)
  rw [L.intervalIntegral_comp_comm hg_shift,
    intervalIntegral.integral_comp_add_right g θ, zero_add, add_comm (2 * π) θ,
    hg_per.intervalIntegral_add_eq θ 0, zero_add]

/-- Idempotence of `helicalAvgScalar` on `σ`-helical scalar fields. -/
theorem helicalAvgScalar_of_isHelicalScalar {σ : ℝ} {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : IsHelicalScalar σ f) (x : EuclideanSpace ℝ (Fin 3)) :
    helicalAvgScalar σ f x = f x := by
  simp only [helicalAvgScalar_def, hf _ x, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp [two_pi_pos.ne']

/-- Idempotence of `helicalAvgVec` on `σ`-helical vector fields. -/
theorem helicalAvgVec_of_isHelicalVector {σ : ℝ}
    {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hv : IsHelicalVector σ v) (x : EuclideanSpace ℝ (Fin 3)) :
    helicalAvgVec σ v x = v x := by
  have hrew : ∀ s : ℝ, rotZ (-σ * s) (v (helicalScrew σ s x)) = v x := fun s ↦ by
    rw [hv s x, ← rotZ_add, show -σ * s + σ * s = 0 by ring, rotZ_zero]; rfl
  simp only [helicalAvgVec_def, hrew, intervalIntegral.integral_const, sub_zero, smul_smul,
    inv_mul_cancel₀ two_pi_pos.ne', one_smul]

/-- Helical averaging preserves support inside any vertical cylinder `{x | √(x₀² + x₁²) ≤ R}`. -/
theorem helicalAvgVec_support_cylinder {σ R : ℝ}
    {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hv : ∀ y, R < sqrt (y 0 ^ 2 + y 1 ^ 2) → v y = 0)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : R < sqrt (x 0 ^ 2 + x 1 ^ 2)) :
    helicalAvgVec σ v x = 0 := by
  have hzero : ∀ s : ℝ, rotZ (-(σ * s)) (v (helicalScrew σ s x)) = 0 := fun s ↦ by
    rw [hv _ (by rwa [helicalScrew_norm_horiz]), map_zero]
  simp [helicalAvgVec_def, hzero]

private lemma trace_conj_rotZ (θ : ℝ)
    (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
    ∑ i : Fin 3, (rotZ (-θ) (A (rotZ θ (EuclideanSpace.single i 1)))) i =
      ∑ i : Fin 3, (A (EuclideanSpace.single i 1)) i := by
  have he0 : rotZ θ (EuclideanSpace.single 0 1) =
      cos θ • EuclideanSpace.single 0 1 + (-sin θ) • EuclideanSpace.single 1 1 := by
    ext i; fin_cases i <;> simp
  have he1 : rotZ θ (EuclideanSpace.single 1 1) =
      sin θ • EuclideanSpace.single 0 1 + cos θ • EuclideanSpace.single 1 1 := by
    ext i; fin_cases i <;> simp
  have he2 : rotZ θ (EuclideanSpace.single 2 1) = EuclideanSpace.single 2 1 := by
    ext i; fin_cases i <;> simp
  rw [Fin.sum_univ_three, Fin.sum_univ_three, he0, he1, he2]
  simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    rotZ_apply_zero, rotZ_apply_one, rotZ_apply_two, cos_neg, sin_neg]
  linear_combination ((A (EuclideanSpace.single 0 1)) 0 + (A (EuclideanSpace.single 1 1)) 1) *
    cos_sq_add_sin_sq θ

private lemma contDiff_helicalScrew_swap (σ : ℝ) :
    ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ helicalScrew σ p.2 p.1) :=
  (contDiff_rotZ_apply.comp ((contDiff_const.mul contDiff_snd).prodMk contDiff_fst)).add
    (contDiff_snd.smul contDiff_const)

private lemma contDiff_rotZ_helicalScrew_comp (σ : ℝ)
    {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hv : ContDiff ℝ 1 v) :
    ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
      rotZ (-σ * p.2) (v (helicalScrew σ p.2 p.1))) :=
  (contDiff_rotZ_apply.of_le (mod_cast le_top)).comp
    ((contDiff_const.mul (contDiff_snd.of_le (mod_cast le_top))).prodMk
      (hv.comp ((contDiff_helicalScrew_swap σ).of_le (mod_cast le_top))))

private lemma fderiv_rotZ_helicalScrew_coord (σ : ℝ)
    {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hv : ContDiff ℝ 1 v)
    (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) (s : ℝ) :
    fderiv ℝ (fun z ↦ rotZ (-σ * s) (v (helicalScrew σ s z)) i) x (EuclideanSpace.single i 1) =
      (rotZ (-σ * s) (fderiv ℝ v (helicalScrew σ s x)
        (rotZ (σ * s) (EuclideanSpace.single i 1)))) i := by
  let R₁ := (rotZ (σ * s)).toContinuousLinearEquiv.toContinuousLinearMap
  let R₂ := (rotZ (-σ * s)).toContinuousLinearEquiv.toContinuousLinearMap
  have hS : HasFDerivAt (helicalScrew σ s) R₁ x := by
    dsimp only [R₁]; rw [← fderiv_helicalScrew σ s x]
    exact ((contDiff_helicalScrew σ s).differentiable (by simp) x).hasFDerivAt
  have hfd_s := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x
    (R₂.hasFDerivAt.comp x ((hv.differentiable one_ne_zero _).hasFDerivAt.comp x hS))).fderiv
  have heq : (fun z ↦ rotZ (-σ * s) (v (helicalScrew σ s z)) i) =
      (EuclideanSpace.proj (𝕜 := ℝ) i) ∘ R₂ ∘ v ∘ helicalScrew σ s := rfl
  rw [heq, hfd_s]; rfl

private lemma fderiv_helicalAvgVec_coord (σ : ℝ)
    {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hv : ContDiff ℝ 1 v)
    (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    fderiv ℝ (fun y ↦ helicalAvgVec σ v y i) x (EuclideanSpace.single i 1) =
      (2 * π)⁻¹ * ∫ s in (0 : ℝ)..(2 * π), (rotZ (-σ * s) (fderiv ℝ v (helicalScrew σ s x)
        (rotZ (σ * s) (EuclideanSpace.single i 1)))) i := by
  let G : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun y s ↦ rotZ (-σ * s) (v (helicalScrew σ s y))
  have hG_cd : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ G p.1 p.2) :=
    contDiff_rotZ_helicalScrew_comp σ hv
  have hG_int : ∀ y, IntervalIntegrable (G y) volume 0 (2 * π) := fun y ↦
    (hG_cd.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 (2 * π)
  let f_i : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun y s ↦ G y s i
  have hf_cd : ContDiff ℝ 1 f_i.uncurry :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.of_le (mod_cast le_top)).comp hG_cd
  have hfd_i := (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (x₀ := x) (a := (0 : ℝ)) (b := 2 * π) Filter.univ_mem hf_cd.contDiffOn).const_smul (2 * π)⁻¹
  have heq_i : (fun y ↦ helicalAvgVec σ v y i) =
      (2 * π)⁻¹ • fun y ↦ ∫ s in (0 : ℝ)..(2 * π), f_i y s := funext fun y ↦ by
    change ((2 * π)⁻¹ • ∫ s in (0 : ℝ)..(2 * π), G y s) i =
      (2 * π)⁻¹ * ∫ s in (0 : ℝ)..(2 * π), f_i y s
    rw [PiLp.smul_apply, smul_eq_mul]
    congr 1
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i).intervalIntegral_comp_comm (hG_int y)).symm
  rw [heq_i, hfd_i.fderiv, smul_apply, smul_eq_mul]
  let ι : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) × ℝ :=
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))).prod 0
  have hL_eq : (fun s : ℝ ↦ fderiv ℝ (fun z ↦ f_i z s) x) = fun s ↦
      (fderiv ℝ f_i.uncurry (x, s)).comp ι := funext fun s ↦ by
    have hcomp := (hf_cd.differentiable one_ne_zero (x, s)).hasFDerivAt.comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (𝕜 := ℝ) s x))
    simpa [Function.comp_def, ι] using hcomp.fderiv
  have hL_cont : Continuous (fun s : ℝ ↦ fderiv ℝ (fun z ↦ f_i z s) x) := by
    rw [hL_eq]
    exact ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3) × ℝ) ℝ).flip ι).continuous.comp
      ((hf_cd.continuous_fderiv one_ne_zero).comp (continuous_const.prodMk continuous_id))
  let Φ := ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single (i : Fin 3) (1 : ℝ))
  change (2 * π)⁻¹ * Φ (∫ s in (0 : ℝ)..(2 * π), fderiv ℝ (fun z ↦ f_i z s) x) = _
  rw [← Φ.intervalIntegral_comp_comm (hL_cont.intervalIntegrable 0 (2 * π))]
  congr 1
  exact intervalIntegral.integral_congr fun s _ ↦ fderiv_rotZ_helicalScrew_coord σ hv x i s

/-- Helical averaging commutes with spatial divergence for `C¹` vector fields:
`div (helicalAvgVec σ v) x = helicalAvgScalar σ (div v) x`. -/
theorem spatialDiv_helicalAvgVec (σ : ℝ)
    {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hv : ContDiff ℝ 1 v)
    (x : EuclideanSpace ℝ (Fin 3)) :
    IncompressibleNavierStokes.spatialDiv (helicalAvgVec σ v) x =
      helicalAvgScalar σ (IncompressibleNavierStokes.spatialDiv v) x := by
  have hint_i : ∀ i : Fin 3, IntervalIntegrable (fun s : ℝ ↦ (rotZ (-σ * s) (fderiv ℝ v
      (helicalScrew σ s x) (rotZ (σ * s) (EuclideanSpace.single i 1)))) i) volume 0 (2 * π) :=
    fun i ↦ ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      (continuous_rotZ_apply.comp ((continuous_const.mul continuous_id).prodMk
        (((hv.continuous_fderiv one_ne_zero).comp (continuous_helicalScrew_left σ x)).clm_apply
          (continuous_rotZ_apply.comp ((continuous_const.mul continuous_id).prodMk
            continuous_const)))))).intervalIntegrable 0 (2 * π)
  rw [IncompressibleNavierStokes.spatialDiv_apply, helicalAvgScalar_def]
  simp_rw [fderiv_helicalAvgVec_coord σ hv x, Fin.sum_univ_three]
  rw [← mul_add, ← mul_add, ← intervalIntegral.integral_add (hint_i 0) (hint_i 1),
    ← intervalIntegral.integral_add ((hint_i 0).add (hint_i 1)) (hint_i 2)]
  congr 1; refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [← Fin.sum_univ_three (f := fun i : Fin 3 ↦ (rotZ (-σ * s) (fderiv ℝ v
    (helicalScrew σ s x) (rotZ (σ * s) (EuclideanSpace.single i 1)))) i)]
  simp_rw [show -σ * s = -(σ * s) by ring, trace_conj_rotZ (σ * s),
    IncompressibleNavierStokes.spatialDiv_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hvi := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp (helicalScrew σ s x)
    (hv.differentiable one_ne_zero _).hasFDerivAt).fderiv
  change _ = fderiv ℝ ((EuclideanSpace.proj (𝕜 := ℝ) i) ∘ v) (helicalScrew σ s x)
    (EuclideanSpace.single i 1)
  rw [hvi]; rfl

/-- If `div v` is `σ`-helical scalar and `v` is `C¹`, then `div (helicalAvgVec σ v) = div v`. -/
theorem spatialDiv_helicalAvgVec_eq_self (σ : ℝ)
    {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hv : ContDiff ℝ 1 v)
    (hdiv : IsHelicalScalar σ (IncompressibleNavierStokes.spatialDiv v)) :
    IncompressibleNavierStokes.spatialDiv (helicalAvgVec σ v) =
      IncompressibleNavierStokes.spatialDiv v := by
  ext1 x; rw [spatialDiv_helicalAvgVec σ hv x, helicalAvgScalar_of_isHelicalScalar hdiv x]

/-- Helical screw transformation on the periodic cylinder `Cyl3 = ℝ² × 𝕋`. -/
def helicalScrewCyl3 (σ θ : ℝ) (p : Cyl3) : Cyl3 :=
  (rot2 (σ * θ) p.1, p.2 + (θ : AddCircle (2 * π)))

theorem helicalScrewCyl3_def (σ θ : ℝ) (p : Cyl3) :
    helicalScrewCyl3 σ θ p = (rot2 (σ * θ) p.1, p.2 + (θ : AddCircle (2 * π))) := rfl

@[simp] theorem helicalScrewCyl3_zero (σ : ℝ) (p : Cyl3) : helicalScrewCyl3 σ 0 p = p := by
  simp [helicalScrewCyl3_def]

theorem helicalScrewCyl3_add (σ θ₁ θ₂ : ℝ) (p : Cyl3) :
    helicalScrewCyl3 σ (θ₁ + θ₂) p = helicalScrewCyl3 σ θ₁ (helicalScrewCyl3 σ θ₂ p) := by
  ext <;> [simp [helicalScrewCyl3_def, mul_add, rot2_add];
    (simp only [helicalScrewCyl3_def, AddCircle.coe_add]; abel)]

@[simp] theorem helicalScrewCyl3_vec3ToCyl3 (σ θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    helicalScrewCyl3 σ θ (vec3ToCyl3 x) = vec3ToCyl3 (helicalScrew σ θ x) := by
  ext i <;> [fin_cases i <;> simp [helicalScrewCyl3_def]; simp [helicalScrewCyl3_def]]

theorem helicalScrewCyl3_measurePreserving (σ θ : ℝ) :
    MeasurePreserving (helicalScrewCyl3 σ θ) cyl3Measure cyl3Measure := by
  rw [cyl3Measure_def]
  exact (rot2_measurePreserving (σ * θ)).prod (measurePreserving_add_right volume _)

@[simp] theorem dist_helicalScrewCyl3 (σ θ : ℝ) (p q : Cyl3) :
    dist (helicalScrewCyl3 σ θ p) (helicalScrewCyl3 σ θ q) = dist p q := by
  rw [Prod.dist_eq, Prod.dist_eq]
  simp only [helicalScrewCyl3_def, dist_eq_norm, ← map_sub, (rot2 (σ * θ)).norm_map,
    add_sub_add_right_eq_sub]

@[simp] theorem cyl3Dist_helicalScrewCyl3 (σ θ : ℝ) (p q : Cyl3) :
    cyl3Dist (helicalScrewCyl3 σ θ p) (helicalScrewCyl3 σ θ q) = cyl3Dist p q := by
  simp [cyl3Dist_def, helicalScrewCyl3_def, ← map_sub]

theorem preimage_helicalScrewCyl3_verticalCylinder (σ θ R : ℝ) :
    helicalScrewCyl3 σ θ ⁻¹' verticalCylinder 0 R = verticalCylinder 0 R := by
  ext p; simp [verticalCylinder_def, helicalScrewCyl3_def]

theorem preimage_helicalScrewCyl3_closedBall (σ θ : ℝ) (x₀ : Cyl3) (R : ℝ) :
    helicalScrewCyl3 σ θ ⁻¹' closedBall x₀ R = closedBall (helicalScrewCyl3 σ (-θ) x₀) R := by
  ext p; simp only [Set.mem_preimage, mem_closedBall]
  have h : x₀ = helicalScrewCyl3 σ θ (helicalScrewCyl3 σ (-θ) x₀) := by
    rw [← helicalScrewCyl3_add, add_neg_cancel, helicalScrewCyl3_zero]
  conv_lhs => rw [h, dist_helicalScrewCyl3]

@[fun_prop] theorem continuous_helicalScrewCyl3_joint (σ : ℝ) :
    Continuous (fun p : ℝ × Cyl3 ↦ helicalScrewCyl3 σ p.1 p.2) :=
  (continuous_rot2_apply.comp
    ((continuous_const.mul continuous_fst).prodMk continuous_snd.fst)).prodMk
    (continuous_snd.snd.add ((AddCircle.continuous_mk' (2 * π)).comp continuous_fst))

/-- Helical averaging operator on `Cyl3` for vector fields `v : Cyl3 → ℝ³`. -/
def helicalAvgCyl3Vec (σ : ℝ) (v : Cyl3 → EuclideanSpace ℝ (Fin 3)) (p : Cyl3) :
    EuclideanSpace ℝ (Fin 3) :=
  (2 * π)⁻¹ • ∫ s in (0 : ℝ)..(2 * π), rotZ (-σ * s) (v (helicalScrewCyl3 σ s p))

theorem helicalAvgCyl3Vec_def (σ : ℝ) (v : Cyl3 → EuclideanSpace ℝ (Fin 3)) (p : Cyl3) :
    helicalAvgCyl3Vec σ v p =
      (2 * π)⁻¹ • ∫ s in (0 : ℝ)..(2 * π), rotZ (-σ * s) (v (helicalScrewCyl3 σ s p)) := rfl

theorem helicalAvgVec_comp_vec3ToCyl3 (σ : ℝ) (v : Cyl3 → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    helicalAvgVec σ (v ∘ vec3ToCyl3) x = helicalAvgCyl3Vec σ v (vec3ToCyl3 x) := by
  simp only [helicalAvgVec_def, helicalAvgCyl3Vec_def, comp_apply, helicalScrewCyl3_vec3ToCyl3]

@[fun_prop] theorem measurable_helicalScrewCyl3 (σ θ : ℝ) : Measurable (helicalScrewCyl3 σ θ) :=
  ((rot2 (σ * θ)).continuous.measurable.comp measurable_fst).prodMk
    (measurable_snd.add measurable_const)

/-- Measurable equivalence for `helicalScrewCyl3 σ θ`. -/
def helicalScrewCyl3Equiv (σ θ : ℝ) : Cyl3 ≃ᵐ Cyl3 where
  toFun := helicalScrewCyl3 σ θ
  invFun := helicalScrewCyl3 σ (-θ)
  left_inv p := by rw [← helicalScrewCyl3_add, neg_add_cancel, helicalScrewCyl3_zero]
  right_inv p := by rw [← helicalScrewCyl3_add, add_neg_cancel, helicalScrewCyl3_zero]
  measurable_toFun := measurable_helicalScrewCyl3 σ θ
  measurable_invFun := measurable_helicalScrewCyl3 σ (-θ)

private lemma stronglyMeasurable_rotZ_comp {α : Type*} [MeasurableSpace α]
    {θ : α → ℝ} (hθ : Measurable θ) {F : α → EuclideanSpace ℝ (Fin 3)}
    (hF : StronglyMeasurable F) : StronglyMeasurable (fun a ↦ rotZ (θ a) (F a)) := by
  have hc := fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_stronglyMeasurable hF
  have hcos := (continuous_cos.measurable.comp hθ).stronglyMeasurable
  have hsin := (continuous_sin.measurable.comp hθ).stronglyMeasurable
  have heq : (fun a ↦ rotZ (θ a) (F a)) = fun a ↦
      (cos (θ a) * F a 0 + sin (θ a) * F a 1) • EuclideanSpace.single (0 : Fin 3) 1 +
      (-sin (θ a) * F a 0 + cos (θ a) * F a 1) • EuclideanSpace.single (1 : Fin 3) 1 +
      (F a 2) • EuclideanSpace.single (2 : Fin 3) 1 := by ext a i; fin_cases i <;> simp
  rw [heq]
  exact ((((hcos.mul (hc 0)).add (hsin.mul (hc 1))).smul_const _).add
    ((((hsin.neg).mul (hc 0)).add (hcos.mul (hc 1))).smul_const _)).add ((hc 2).smul_const _)

/-- Strong measurability of `helicalAvgCyl3Vec σ v` for strongly measurable `v`. -/
theorem stronglyMeasurable_helicalAvgCyl3Vec (σ : ℝ)
    {v : Cyl3 → EuclideanSpace ℝ (Fin 3)} (hv : StronglyMeasurable v) :
    StronglyMeasurable (helicalAvgCyl3Vec σ v) := by
  have hm : Measurable (fun q : Cyl3 × ℝ ↦ helicalScrewCyl3 σ q.2 q.1) :=
    ((continuous_helicalScrewCyl3_joint σ).comp continuous_swap).measurable
  have hsm := stronglyMeasurable_rotZ_comp (θ := fun q : Cyl3 × ℝ ↦ -σ * q.2)
    (measurable_const.mul measurable_snd) (hv.comp_measurable hm)
  have heq : helicalAvgCyl3Vec σ v = fun p : Cyl3 ↦ (2 * π)⁻¹ •
      ∫ s in Ioc 0 (2 * π), rotZ (-σ * s) (v (helicalScrewCyl3 σ s p)) := by
    ext1 p; simp only [helicalAvgCyl3Vec_def, intervalIntegral.integral_of_le two_pi_pos.le]
  rw [heq]
  exact (hsm.integral_prod_right' (ν := volume.restrict (Ioc 0 (2 * π)))).const_smul (2 * π)⁻¹

private lemma continuous_helicalScrew_swap (σ : ℝ) :
    Continuous (fun q : EuclideanSpace ℝ (Fin 3) × ℝ ↦ helicalScrew σ q.2 q.1) :=
  (continuous_rotZ_apply.comp ((continuous_const.mul continuous_snd).prodMk continuous_fst)).add
    (continuous_snd.smul continuous_const)

/-- Strong measurability of `helicalAvgVec σ v` for strongly measurable `v`. -/
theorem stronglyMeasurable_helicalAvgVec (σ : ℝ)
    {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hv : StronglyMeasurable v) :
    StronglyMeasurable (helicalAvgVec σ v) := by
  have hsm := stronglyMeasurable_rotZ_comp
    (θ := fun q : EuclideanSpace ℝ (Fin 3) × ℝ ↦ -σ * q.2)
    (measurable_const.mul measurable_snd)
    (hv.comp_measurable (continuous_helicalScrew_swap σ).measurable)
  have heq : helicalAvgVec σ v = fun y ↦ (2 * π)⁻¹ •
      ∫ s in Ioc 0 (2 * π), rotZ (-σ * s) (v (helicalScrew σ s y)) := by
    ext1 y; simp only [helicalAvgVec_def, intervalIntegral.integral_of_le two_pi_pos.le]
  rw [heq]
  exact (hsm.integral_prod_right' (ν := volume.restrict (Ioc 0 (2 * π)))).const_smul (2 * π)⁻¹

private lemma eLpNorm_two_le_of_lintegral_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → EuclideanSpace ℝ (Fin 3)} (hf : StronglyMeasurable f) {B : ℝ≥0∞}
    (h : ∫⁻ a, ‖f a‖ₑ ^ 2 ∂μ ≤ B ^ 2) : eLpNorm f 2 μ ≤ B := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by simp) hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, one_div]
  refine (ENNReal.rpow_le_rpow (by simpa only [ENNReal.rpow_two] using h)
    (by norm_num)).trans_eq ?_
  rw [← ENNReal.rpow_two B, ← ENNReal.rpow_mul, show (2 : ℝ) * 2⁻¹ = 1 by norm_num,
    ENNReal.rpow_one]

private lemma enorm_helicalAvg_pointwise_sq_le {α : Type*} (T : ℝ → α)
    (v : α → EuclideanSpace ℝ (Fin 3)) (σ : ℝ)
    (hT : AEMeasurable (fun s ↦ ‖v (T s)‖ₑ) (volume.restrict (Ioc 0 (2 * π)))) :
    ‖(2 * π)⁻¹ • ∫ s in (0 : ℝ)..(2 * π), rotZ (-σ * s) (v (T s))‖ₑ ^ 2 ≤
      (ENNReal.ofReal (2 * π))⁻¹ * ∫⁻ s in Ioc 0 (2 * π), ‖v (T s)‖ₑ ^ 2 := by
  rw [intervalIntegral.integral_of_le two_pi_pos.le, eNorm_smul, Real.eNorm_eq_ofReal_abs,
    abs_of_pos (inv_pos.mpr two_pi_pos), ENNReal.ofReal_inv_of_pos two_pi_pos, mul_pow]
  have h1 : ‖∫ s in Ioc 0 (2 * π), rotZ (-σ * s) (v (T s))‖ₑ ^ 2 ≤
      (∫⁻ s in Ioc 0 (2 * π), ‖v (T s)‖ₑ) ^ 2 := by
    gcongr; exact (eNorm_integral_le_lintegral_eNorm _).trans_eq
      (lintegral_congr fun s ↦ (rotZ (-σ * s)).eNorm_map _)
  have h2 : (∫⁻ s in Ioc 0 (2 * π), ‖v (T s)‖ₑ) ^ 2 ≤
      ENNReal.ofReal (2 * π) * ∫⁻ s in Ioc 0 (2 * π), ‖v (T s)‖ₑ ^ 2 := by
    have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioc 0 (2 * π)))
      HolderConjugate.two_two (f := fun _ ↦ (1 : ℝ≥0∞)) (g := fun s ↦ ‖v (T s)‖ₑ)
      aemeasurable_const hT
    simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_const,
      Measure.restrict_apply_univ, volume_Ioc, sub_zero, show (1 / 2 : ℝ) = 2⁻¹ by norm_num] at hh
    have hsq := ENNReal.rpow_le_rpow hh (by norm_num : (0 : ℝ) ≤ 2)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), ← ENNReal.rpow_mul,
      ← ENNReal.rpow_mul, show (2⁻¹ : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
      ENNReal.rpow_one] at hsq
    simpa only [ENNReal.rpow_two] using hsq
  calc (ENNReal.ofReal (2 * π))⁻¹ ^ 2 * ‖∫ s in Ioc 0 (2 * π), rotZ (-σ * s) (v (T s))‖ₑ ^ 2
    _ ≤ (ENNReal.ofReal (2 * π))⁻¹ ^ 2 *
          (ENNReal.ofReal (2 * π) * ∫⁻ s in Ioc 0 (2 * π), ‖v (T s)‖ₑ ^ 2) :=
        mul_le_mul_right (h1.trans h2) _
    _ = (ENNReal.ofReal (2 * π))⁻¹ * ∫⁻ s in Ioc 0 (2 * π), ‖v (T s)‖ₑ ^ 2 := by
        rw [sq, mul_assoc, ← mul_assoc _ (ENNReal.ofReal (2 * π)),
          ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr two_pi_pos).ne' ENNReal.ofReal_ne_top,
          one_mul]

private lemma lintegral_enorm_helicalAvgCyl3Vec_sq_le (σ : ℝ)
    {v : Cyl3 → EuclideanSpace ℝ (Fin 3)} (hv : StronglyMeasurable v) (S : Set Cyl3) :
    ∫⁻ p in S, ‖helicalAvgCyl3Vec σ v p‖ₑ ^ 2 ∂cyl3Measure ≤
      (ENNReal.ofReal (2 * π))⁻¹ *
        ∫⁻ s in Ioc 0 (2 * π), ∫⁻ p in S, ‖v (helicalScrewCyl3 σ s p)‖ₑ ^ 2 ∂cyl3Measure := by
  have hm : Measurable (fun q : Cyl3 × ℝ ↦ helicalScrewCyl3 σ q.2 q.1) :=
    ((continuous_helicalScrewCyl3_joint σ).comp continuous_swap).measurable
  have hmeas : Measurable (fun p : Cyl3 × ℝ ↦ ‖v (helicalScrewCyl3 σ p.2 p.1)‖ₑ ^ 2) :=
    (hv.eNorm.pow_const 2).comp hm
  have hpt : ∫⁻ p in S, ‖helicalAvgCyl3Vec σ v p‖ₑ ^ 2 ∂cyl3Measure ≤
      ∫⁻ p in S, ((ENNReal.ofReal (2 * π))⁻¹ *
        ∫⁻ s in Ioc 0 (2 * π), ‖v (helicalScrewCyl3 σ s p)‖ₑ ^ 2) ∂cyl3Measure :=
    lintegral_mono fun p ↦ enorm_helicalAvg_pointwise_sq_le (fun s ↦ helicalScrewCyl3 σ s p) v σ
      (hv.eNorm.comp (hm.comp (measurable_const.prodMk measurable_id))).aemeasurable
  refine hpt.trans ?_
  rw [lintegral_const_mul _ hmeas.lintegral_prod_right']
  exact mul_le_mul_right (lintegral_lintegral_swap (μ := cyl3Measure.restrict S)
    (ν := volume.restrict (Ioc 0 (2 * π))) (f := fun p s ↦ ‖v (helicalScrewCyl3 σ s p)‖ₑ ^ 2)
    (hmeas.aemeasurable (μ := (cyl3Measure.restrict S).prod
      (volume.restrict (Ioc 0 (2 * π)))))).le _

private lemma lintegral_sq_le_eLpNorm_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {v : α → EuclideanSpace ℝ (Fin 3)} (hv : AEStronglyMeasurable v μ) :
    ∫⁻ a, ‖v a‖ₑ ^ 2 ∂μ = eLpNorm v 2 μ ^ 2 := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by simp) hv,
    ENNReal.toReal_ofNat, one_div, ← ENNReal.rpow_two, ← ENNReal.rpow_mul,
    show (2 : ℝ)⁻¹ * 2 = 1 by norm_num, ENNReal.rpow_one]
  simp only [ENNReal.rpow_two]

private lemma periodic_setLIntegral_Ioc_eq {f : ℝ → ℝ≥0∞}
    (hf : Function.Periodic f (2 * π)) (a b : ℝ) :
    ∫⁻ t in Ioc a (a + 2 * π), f t = ∫⁻ t in Ioc b (b + 2 * π), f t := by
  refine (isAddFundamentalDomain_Ioc two_pi_pos a).setLIntegral_eq
    (isAddFundamentalDomain_Ioc two_pi_pos b) f fun g t ↦ ?_
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp g.2
  change f (g.1 + t) = f t; rw [← hk, add_comm]; exact (hf.zsmul k) t

private lemma periodic_lintegral_Ico_add {f : ℝ → ℝ≥0∞}
    (hf : Function.Periodic f (2 * π)) (s : ℝ) :
    ∫⁻ t in Ico (-π) π, f (t + s) = ∫⁻ t in Ico (-π) π, f t := by
  have hIco : ∀ g : ℝ → ℝ≥0∞, ∫⁻ t in Ico (-π) π, g t = ∫⁻ t in Ioc (-π) (-π + 2 * π), g t :=
    fun g ↦ by rw [show (-π + 2 * π : ℝ) = π by ring, restrict_Ico_eq_restrict_Ioc]
  rw [hIco (fun t ↦ f (t + s)), hIco f]
  have hmp := (measurePreserving_add_right (volume : Measure ℝ) s).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.addRight s).measurableEmbedding f (Ioc (-π + s) (-π + s + 2 * π))
  have hpre : (fun t : ℝ ↦ t + s) ⁻¹' Ioc (-π + s) (-π + s + 2 * π) = Ioc (-π) (-π + 2 * π) := by
    ext t; simp only [mem_preimage, mem_Ioc]; constructor <;>
      exact fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩
  change ∫⁻ t in (fun t : ℝ ↦ t + s) ⁻¹' Ioc (-π + s) (-π + s + 2 * π), f (t + s) = _ at hmp
  rw [hpre] at hmp; exact hmp.trans (periodic_setLIntegral_Ioc_eq hf (-π + s) (-π))

private lemma lintegral_slabCylinder_zero_eq_ball_Ico {R : ℝ} (hR : R ≠ 0)
    {G : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ y in slabCylinder 0 R, G y =
      ∫⁻ u in ball (0 : EuclideanSpace ℝ (Fin 2)) |R|, ∫⁻ z in Ico (-π) π, G (lift23 u z) := by
  have hRpos : 0 < |R| := abs_pos.mpr hR
  have hslab : slabCylinder (0 : EuclideanSpace ℝ (Fin 3)) R =
      slabCylinder (0 : EuclideanSpace ℝ (Fin 3)) |R| := by ext y; simp [mem_slabCylinder, sq_abs]
  have hmp := measurePreserving_vec3EquivProd.setLIntegral_comp_preimage_emb
    vec3EquivProd.measurableEmbedding (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ G (lift23 p.1 p.2))
    (ball (0 : EuclideanSpace ℝ (Fin 2)) |R| ×ˢ Ico (-π) π)
  have hpre : vec3EquivProd ⁻¹' (ball (0 : EuclideanSpace ℝ (Fin 2)) |R| ×ˢ Ico (-π) π) =
      slabCylinder 0 R := by
    rw [hslab]; ext y
    change (projXY y ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) |R| ∧ y 2 ∈ Ico (-π) π) ↔
      y ∈ slabCylinder 0 |R|
    rw [mem_slabCylinder_iff_ball hRpos,
      show projXY (0 : EuclideanSpace ℝ (Fin 3)) = 0 by ext i; fin_cases i <;> rfl]
  rw [hpre] at hmp
  simp_rw [show ∀ y, G (lift23 (vec3EquivProd y).1 (vec3EquivProd y).2) = G y from
    fun y ↦ congrArg G (lift23_projXY y)] at hmp
  have hmeas_prod : AEMeasurable (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ G (lift23 p.1 p.2))
      ((volume : Measure (EuclideanSpace ℝ (Fin 2))).prod volume |>.restrict
        (ball (0 : EuclideanSpace ℝ (Fin 2)) |R| ×ˢ Ico (-π) π)) := by
    rw [← Measure.volume_eq_prod]
    exact (hG.comp vec3EquivProd.symm.measurable).aemeasurable.restrict
  rw [hmp, Measure.volume_eq_prod]
  exact setLIntegral_prod _ hmeas_prod

private lemma lintegral_slabCylinder_helicalScrew_eq {σ R : ℝ} (hR : R ≠ 0)
    {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hv : StronglyMeasurable v)
    (hv_per : ∀ y, v (y + toLp 2 ![0, 0, 2 * π]) = v y) (s : ℝ) :
    ∫⁻ y in slabCylinder 0 R, ‖v (helicalScrew σ s y)‖ₑ ^ 2 =
      ∫⁻ y in slabCylinder 0 R, ‖v y‖ₑ ^ 2 := by
  rw [lintegral_slabCylinder_zero_eq_ball_Ico hR (G := fun y ↦ ‖v (helicalScrew σ s y)‖ₑ ^ 2)
      ((hv.eNorm.pow_const 2).comp (contDiff_helicalScrew σ s).continuous.measurable),
    lintegral_slabCylinder_zero_eq_ball_Ico hR (hv.eNorm.pow_const 2)]
  have hrot_per : ∀ u : EuclideanSpace ℝ (Fin 2),
      ∫⁻ z in Ico (-π) π, ‖v (helicalScrew σ s (lift23 u z))‖ₑ ^ 2 =
        ∫⁻ z in Ico (-π) π, ‖v (lift23 (rot2 (σ * s) u) z)‖ₑ ^ 2 := fun u ↦ by
    simp_rw [show ∀ z : ℝ, helicalScrew σ s (lift23 u z) =
        lift23 (rot2 (σ * s) u) (z + s) from fun z ↦ by ext i; fin_cases i <;> simp]
    refine periodic_lintegral_Ico_add (f := fun z ↦ ‖v (lift23 (rot2 (σ * s) u) z)‖ₑ ^ 2)
      (fun z ↦ by
        have hadd : lift23 (rot2 (σ * s) u) (z + 2 * π) =
            lift23 (rot2 (σ * s) u) z + toLp 2 ![0, 0, 2 * π] := by
          ext i; fin_cases i <;> simp
        dsimp only; rw [hadd, hv_per]) s
  simp_rw [hrot_per]
  have hmp := (rot2_measurePreserving (σ * s)).setLIntegral_comp_preimage_emb
    (rot2 (σ * s)).toHomeomorph.measurableEmbedding
    (fun w ↦ ∫⁻ z in Ico (-π) π, ‖v (lift23 w z)‖ₑ ^ 2)
    (ball (0 : EuclideanSpace ℝ (Fin 2)) |R|)
  rwa [show rot2 (σ * s) ⁻¹' ball (0 : EuclideanSpace ℝ (Fin 2)) |R| =
    ball (0 : EuclideanSpace ℝ (Fin 2)) |R| from by ext u; simp [mem_ball, dist_zero_right]] at hmp

/-- Helical averaging on `ℝ³` does not increase the `L²` seminorm of `2π`-periodic vector fields
on any centered slab cylinder `slabCylinder 0 R`. -/
theorem eLpNorm_helicalAvgVec_slabCylinder_le (σ R : ℝ)
    {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hv : StronglyMeasurable v)
    (hv_per : ∀ y, v (y + toLp 2 ![0, 0, 2 * π]) = v y) :
    eLpNorm (helicalAvgVec σ v) 2 (volume.restrict (slabCylinder 0 R)) ≤
      eLpNorm v 2 (volume.restrict (slabCylinder 0 R)) := by
  by_cases hR : R = 0
  · subst hR
    have hempty : slabCylinder (0 : EuclideanSpace ℝ (Fin 3)) 0 = ∅ := by
      ext y; simp only [mem_slabCylinder, PiLp.zero_apply, sub_zero, mem_empty_iff_false, iff_false,
        not_and]; intro hsq _; linarith [sq_nonneg (y 0), sq_nonneg (y 1)]
    rw [hempty, Measure.restrict_empty, eLpNorm_measure_zero]; exact bot_le
  · refine eLpNorm_two_le_of_lintegral_sq_le (stronglyMeasurable_helicalAvgVec σ hv) ?_
    have hpt : ∫⁻ y in slabCylinder 0 R, ‖helicalAvgVec σ v y‖ₑ ^ 2 ≤
        ∫⁻ y in slabCylinder 0 R, ((ENNReal.ofReal (2 * π))⁻¹ *
          ∫⁻ s in Ioc 0 (2 * π), ‖v (helicalScrew σ s y)‖ₑ ^ 2) :=
      lintegral_mono fun y ↦ enorm_helicalAvg_pointwise_sq_le (fun s ↦ helicalScrew σ s y) v σ
        (hv.eNorm.comp ((continuous_helicalScrew_left σ y).measurable)).aemeasurable
    have hmeas : Measurable (fun q : EuclideanSpace ℝ (Fin 3) × ℝ ↦
        ‖v (helicalScrew σ q.2 q.1)‖ₑ ^ 2) :=
      (hv.eNorm.pow_const 2).comp (continuous_helicalScrew_swap σ).measurable
    refine hpt.trans ?_
    rw [lintegral_const_mul _ hmeas.lintegral_prod_right',
      lintegral_lintegral_swap (μ := (volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict
        (slabCylinder 0 R)) (ν := volume.restrict (Ioc 0 (2 * π)))
        (f := fun y s ↦ ‖v (helicalScrew σ s y)‖ₑ ^ 2)
        (hmeas.aemeasurable (μ := ((volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict
          (slabCylinder 0 R)).prod (volume.restrict (Ioc 0 (2 * π)))))]
    simp_rw [lintegral_slabCylinder_helicalScrew_eq hR hv hv_per, setLIntegral_const, volume_Ioc,
      sub_zero]
    rw [mul_left_comm, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr two_pi_pos).ne'
      ENNReal.ofReal_ne_top, mul_one, lintegral_sq_le_eLpNorm_sq hv.aestronglyMeasurable.restrict]

/-- Helical averaging on `Cyl3` does not increase the `L²` seminorm on any vertical cylinder
`C(0, R)`. -/
theorem eLpNorm_helicalAvgCyl3Vec_verticalCylinder_le (σ R : ℝ)
    {v : Cyl3 → EuclideanSpace ℝ (Fin 3)} (hv : StronglyMeasurable v) :
    eLpNorm (helicalAvgCyl3Vec σ v) 2 (cyl3Measure.restrict (verticalCylinder 0 R)) ≤
      eLpNorm v 2 (cyl3Measure.restrict (verticalCylinder 0 R)) := by
  refine eLpNorm_two_le_of_lintegral_sq_le (stronglyMeasurable_helicalAvgCyl3Vec σ hv) ?_
  have hs : ∀ s : ℝ, ∫⁻ p in verticalCylinder 0 R, ‖v (helicalScrewCyl3 σ s p)‖ₑ ^ 2 ∂cyl3Measure =
      ∫⁻ q in verticalCylinder 0 R, ‖v q‖ₑ ^ 2 ∂cyl3Measure := fun s ↦ by
    have hmp := (helicalScrewCyl3_measurePreserving σ s).setLIntegral_comp_preimage_emb
      (helicalScrewCyl3Equiv σ s).measurableEmbedding (fun q ↦ ‖v q‖ₑ ^ 2) (verticalCylinder 0 R)
    rwa [preimage_helicalScrewCyl3_verticalCylinder] at hmp
  refine (lintegral_enorm_helicalAvgCyl3Vec_sq_le σ hv (verticalCylinder 0 R)).trans ?_
  simp_rw [hs, setLIntegral_const, volume_Ioc, sub_zero]
  rw [mul_left_comm, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr two_pi_pos).ne'
    ENNReal.ofReal_ne_top, mul_one, lintegral_sq_le_eLpNorm_sq hv.aestronglyMeasurable.restrict]

/-- Helical averaging on `Cyl3` does not increase the uniformly local `L²_uloc` seminorm. -/
theorem eUlocLpNorm_helicalAvgCyl3Vec_le (σ R : ℝ)
    {v : Cyl3 → EuclideanSpace ℝ (Fin 3)} (hv : StronglyMeasurable v) :
    eUlocLpNorm cyl3Measure R 2 (helicalAvgCyl3Vec σ v) ≤ eUlocLpNorm cyl3Measure R 2 v := by
  refine eUlocLpNorm_le_iff.mpr fun x₀ ↦
    eLpNorm_two_le_of_lintegral_sq_le (stronglyMeasurable_helicalAvgCyl3Vec σ hv) ?_
  refine (lintegral_enorm_helicalAvgCyl3Vec_sq_le σ hv (closedBall x₀ R)).trans ?_
  have hs : ∀ s : ℝ, ∫⁻ p in closedBall x₀ R, ‖v (helicalScrewCyl3 σ s p)‖ₑ ^ 2 ∂cyl3Measure ≤
      (eUlocLpNorm cyl3Measure R 2 v) ^ 2 := fun s ↦ by
    have hmp := (helicalScrewCyl3_measurePreserving σ s).setLIntegral_comp_preimage_emb
      (helicalScrewCyl3Equiv σ s).measurableEmbedding (fun q ↦ ‖v q‖ₑ ^ 2)
      (closedBall (helicalScrewCyl3 σ s x₀) R)
    rw [preimage_helicalScrewCyl3_closedBall, ← helicalScrewCyl3_add, neg_add_cancel,
      helicalScrewCyl3_zero] at hmp
    have hpow := ENNReal.rpow_le_rpow (le_eUlocLpNorm (helicalScrewCyl3 σ s x₀)
      (μ := cyl3Measure) (R := R) (p := 2) (f := v)) (by norm_num : (0 : ℝ) ≤ 2)
    simp only [ENNReal.rpow_two] at hpow
    rw [← lintegral_sq_le_eLpNorm_sq
      (μ := cyl3Measure.restrict (closedBall (helicalScrewCyl3 σ s x₀) R))
      hv.aestronglyMeasurable.restrict] at hpow
    exact hmp.trans_le hpow
  have hint : ∫⁻ s in Ioc 0 (2 * π),
        ∫⁻ p in closedBall x₀ R, ‖v (helicalScrewCyl3 σ s p)‖ₑ ^ 2 ∂cyl3Measure ≤
      ENNReal.ofReal (2 * π) * (eUlocLpNorm cyl3Measure R 2 v) ^ 2 := by
    refine (setLIntegral_mono' measurableSet_Ioc fun s _ ↦ hs s).trans_eq ?_
    rw [setLIntegral_const, volume_Ioc, sub_zero, mul_comm]
  refine (mul_le_mul_right hint _).trans_eq ?_
  rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr two_pi_pos).ne'
    ENNReal.ofReal_ne_top, one_mul]

end HelicalAveraging

end PeriodicCylinder
