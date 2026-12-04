module

public import PaperLib.Analysis.Elasticity.WalpoleProjector
public import Mathlib.LinearAlgebra.Matrix.Diagonal

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Poisson-Kirchhoff Plate Constitutive Tensors, Rayleigh Bounds, and Square-Root Factorization

Continuum-mechanics constitutive algebra for isotropic Poisson-Kirchhoff plates built on
`PaperLib.Analysis.Elasticity.WalpoleProjector`:

1. **Flexural rigidity and 2D/3D plate stiffness tensors**:
   - `Elasticity.plateFlexuralRigidity`: flexural rigidity $D = E h_b^3 / (12 (1 - \nu^2))$ for
     plate thickness $h_b$, Young's modulus $E$, and Poisson's ratio $\nu$.
   - `Elasticity.kirchhoffPlateTensor2D`: two-dimensional fourth-order Poisson-Kirchhoff plate
     bending stiffness tensor on `Fin 2` and its identification with an isotropic Walpole tensor
     $D(1 + \nu)\mathcal{J}^{(2)} + D(1 - \nu)\mathcal{K}^{(2)}$.
   - `Elasticity.kirchhoffPlateTensor3D` and `Elasticity.kirchhoffPlateTensor3DNormalized`:
     ambient three-dimensional embedding on `Fin 3` acting on the horizontal coordinate plane
     ($i, j, k, l < 2$) and vanishing whenever any index equals `2`, together with the mass-density
     normalized tensor $\rho_w^{-1} \mathcal{C}$.
2. **Index symmetries, spectral quadratic form, and Rayleigh bounds**:
   - Minor and major symmetries of the 2D, 3D, and normalized plate stiffness tensors.
   - Exact spectral quadratic-form decomposition `Elasticity.quadContract_kirchhoffPlateTensor3D`
     into rank-1 spherical and rank-2 deviatoric in-plane curvature modes.
   - Exact Rayleigh coercivity lower bound $D(1 - |\nu|)\|A\|_{\mathrm{F}}^2 \le \mathcal{C} ::
     (A \otimes A)$ and strict positive definiteness on nonzero symmetric in-plane matrices, and
     the unconstrained Rayleigh trace upper bound $\mathcal{C} :: (A \otimes A) \le
     D(1 + |\nu|)\|A\|_{\mathrm{F}}^2$ for arbitrary matrices $A$.
3. **Closed-form fourth-order square-root tensor**:
   - `Elasticity.kirchhoffPlateTensorSqrt3D` and
     `Elasticity.kirchhoffPlateTensorSqrt3DNormalized` defined via the orthogonal rank-1 spherical
     and rank-2 deviatoric projectors on the top-left `2 × 2` block with eigenvalues
     $\sqrt{D(1 + \nu)}$ and $\sqrt{D(1 - \nu)}$, proving minor/major symmetries, exact
     composition $\mathcal{C}^{1/2} : \mathcal{C}^{1/2} = \mathcal{C}$, energy inner-product
     identities, and the Frobenius operator bound.
4. **Physical parameter witness and sharpness counterexamples**:
   - Concrete floating-ice plate parameter witness ($h_b = 2$, $E = 1.19 \times 10^{10}$,
     $\nu = 0.13$, $\rho_w = 1000$) establishing strict positive definiteness and exact square-root
     factorization, together with sharpness witnesses showing $e_2 \otimes e_2$ lies in the
     kernel of $\mathcal{C}$ and $\mathrm{diag}(1, 1, 0)$ at $\nu = 1/2$ saturates the
     $(1 + |\nu|)$ factor in the trace upper bound.

## Main declarations

- `Elasticity.plateFlexuralRigidity`, `Elasticity.kirchhoffPlateTensor2D`,
  `Elasticity.kirchhoffPlateTensor3D`, `Elasticity.kirchhoffPlateTensor3DNormalized`.
- `Elasticity.hasMinorSymm_kirchhoffPlateTensor2D`,
  `Elasticity.hasMajorSymm_kirchhoffPlateTensor2D`,
  `Elasticity.hasMinorSymm_kirchhoffPlateTensor3D`,
  `Elasticity.hasMajorSymm_kirchhoffPlateTensor3D`.
- `Elasticity.quadContract_kirchhoffPlateTensor3D`,
  `Elasticity.quadContract_kirchhoffPlateTensor3D_ge`,
  `Elasticity.quadContract_kirchhoffPlateTensor3D_pos`,
  `Elasticity.quadContract_kirchhoffPlateTensor3D_le`.
- `Elasticity.plateSphericalProjector3D`, `Elasticity.plateDeviatoricProjector3D`,
  `Elasticity.kirchhoffPlateTensorSqrt3D`, `Elasticity.kirchhoffPlateTensorSqrt3DNormalized`,
  `Elasticity.hasMinorSymm_kirchhoffPlateTensorSqrt3D`,
  `Elasticity.hasMajorSymm_kirchhoffPlateTensorSqrt3D`,
  `Elasticity.tensorComp_kirchhoffPlateTensorSqrt3D_self`,
  `Elasticity.norm_applyMatrix_kirchhoffPlateTensorSqrt3D_sq`,
  `Elasticity.inner_applyMatrix_kirchhoffPlateTensorSqrt3D_eq`,
  `Elasticity.norm_applyMatrix_kirchhoffPlateTensorSqrt3D_sq_le`.
- Concrete witness and sharpness theorems `Elasticity.kirchhoffPlate_ice_witness_pos`,
  `Elasticity.kirchhoffPlate_ice_witness_sqrt`, `Elasticity.kirchhoffPlate_offPlane_kernel`,
  `Elasticity.kirchhoffPlate_trace_bound_sharp_half`.
-/

@[expose] public section

namespace Elasticity

open Matrix
open scoped Matrix.Norms.Frobenius InnerProductSpace

private lemma one_add_pos_of_abs_lt_one {ν : ℝ} (hν : |ν| < 1) : 0 < 1 + ν := by
  linarith [(abs_lt.mp hν).1]

private lemma one_sub_pos_of_abs_lt_one {ν : ℝ} (hν : |ν| < 1) : 0 < 1 - ν := by
  linarith [(abs_lt.mp hν).2]

private lemma one_sub_sq_pos_of_abs_lt_one {ν : ℝ} (hν : |ν| < 1) : 0 < 1 - ν ^ 2 := by
  have h1 : 0 < 1 + ν := one_add_pos_of_abs_lt_one hν
  have h2 : 0 < 1 - ν := one_sub_pos_of_abs_lt_one hν
  have hmul : 1 - ν ^ 2 = (1 - ν) * (1 + ν) := by ring
  rw [hmul]
  exact mul_pos h2 h1

private lemma one_sub_sq_ne_zero_of_abs_lt_one {ν : ℝ} (hν : |ν| < 1) : 1 - ν ^ 2 ≠ 0 :=
  (one_sub_sq_pos_of_abs_lt_one hν).ne'

private lemma one_add_ne_zero_of_one_sub_sq_ne_zero {ν : ℝ} (hν : 1 - ν ^ 2 ≠ 0) :
    1 + ν ≠ 0 := by
  intro h
  apply hν
  have hmul : 1 - ν ^ 2 = (1 - ν) * (1 + ν) := by ring
  rw [hmul, h, mul_zero]

private lemma fin3_castSucc_mk {i : Fin 3} (hi : i.val < 2) :
    Fin.castSucc (⟨i.val, hi⟩ : Fin 2) = i := by
  ext; rfl

private lemma sum_fin3_eq_sum_fin2_add_two (f : Fin 3 → ℝ) :
    ∑ i : Fin 3, f i = (∑ i : Fin 2, f i.castSucc) + f 2 := by
  rw [Fin.sum_univ_three, Fin.sum_univ_two, Fin.castSucc_zero, Fin.castSucc_one]

/-! ### 1. Flexural Rigidity and 2D/3D Poisson-Kirchhoff Plate Stiffness Tensors -/

section PlateDefinitions

/-- Flexural rigidity $D = E h_b^3 / (12 (1 - \nu^2))$ of an isotropic Poisson-Kirchhoff plate
with thickness `h_b`, Young's modulus `E`, and Poisson's ratio `ν`. -/
noncomputable def plateFlexuralRigidity (h_b E ν : ℝ) : ℝ :=
  (E * h_b ^ 3) / (12 * (1 - ν ^ 2))

theorem plateFlexuralRigidity_def (h_b E ν : ℝ) :
    plateFlexuralRigidity h_b E ν = (E * h_b ^ 3) / (12 * (1 - ν ^ 2)) := rfl

/-- Nonnegativity of flexural rigidity for `0 ≤ h_b`, `0 ≤ E`, and `|ν| < 1`. -/
theorem plateFlexuralRigidity_nonneg {h_b E ν : ℝ} (hhb : 0 ≤ h_b) (hE : 0 ≤ E) (hν : |ν| < 1) :
    0 ≤ plateFlexuralRigidity h_b E ν := by
  rw [plateFlexuralRigidity_def]
  have hden : 0 < 12 * (1 - ν ^ 2) := by linarith [one_sub_sq_pos_of_abs_lt_one hν]
  positivity

/-- Strict positivity of flexural rigidity for `0 < h_b`, `0 < E`, and `|ν| < 1`. -/
theorem plateFlexuralRigidity_pos {h_b E ν : ℝ} (hhb : 0 < h_b) (hE : 0 < E) (hν : |ν| < 1) :
    0 < plateFlexuralRigidity h_b E ν := by
  rw [plateFlexuralRigidity_def]
  have hden : 0 < 12 * (1 - ν ^ 2) := by linarith [one_sub_sq_pos_of_abs_lt_one hν]
  positivity

/-- Two-dimensional Poisson-Kirchhoff plate bending stiffness tensor on `Fin 2`:
`C_{ijkl} = (h_b ^ 3 / 12) * ((E / (2 * (1 + ν))) * (δ_{ik} δ_{jl} + δ_{il} δ_{jk}) +
  ((ν * E) / (1 - ν ^ 2)) * δ_{ij} δ_{kl})`. -/
noncomputable def kirchhoffPlateTensor2D (h_b E ν : ℝ) : FourthOrderTensor (Fin 2) :=
  fun i j k l ↦
    let δ : Matrix (Fin 2) (Fin 2) ℝ := 1
    (h_b ^ 3 / 12) *
      ((E / (2 * (1 + ν))) * (δ i k * δ j l + δ i l * δ j k) +
        ((ν * E) / (1 - ν ^ 2)) * (δ i j * δ k l))

theorem kirchhoffPlateTensor2D_def (h_b E ν : ℝ) :
    kirchhoffPlateTensor2D h_b E ν = fun i j k l ↦
      (h_b ^ 3 / 12) *
        ((E / (2 * (1 + ν))) *
            ((1 : Matrix (Fin 2) (Fin 2) ℝ) i k * (1 : Matrix (Fin 2) (Fin 2) ℝ) j l +
              (1 : Matrix (Fin 2) (Fin 2) ℝ) i l * (1 : Matrix (Fin 2) (Fin 2) ℝ) j k) +
          ((ν * E) / (1 - ν ^ 2)) *
            ((1 : Matrix (Fin 2) (Fin 2) ℝ) i j * (1 : Matrix (Fin 2) (Fin 2) ℝ) k l)) := rfl

@[simp, grind =]
theorem kirchhoffPlateTensor2D_apply (h_b E ν : ℝ) (i j k l : Fin 2) :
    kirchhoffPlateTensor2D h_b E ν i j k l =
      (h_b ^ 3 / 12) *
        ((E / (2 * (1 + ν))) *
            ((1 : Matrix (Fin 2) (Fin 2) ℝ) i k * (1 : Matrix (Fin 2) (Fin 2) ℝ) j l +
              (1 : Matrix (Fin 2) (Fin 2) ℝ) i l * (1 : Matrix (Fin 2) (Fin 2) ℝ) j k) +
          ((ν * E) / (1 - ν ^ 2)) *
            ((1 : Matrix (Fin 2) (Fin 2) ℝ) i j * (1 : Matrix (Fin 2) (Fin 2) ℝ) k l)) := rfl

/-- When `1 - ν ^ 2 ≠ 0`, `kirchhoffPlateTensor2D h_b E ν` coincides with the 2D Walpole
isotropic tensor `isotropicTensor (D * (1 + ν)) (D * (1 - ν))` where
`D = plateFlexuralRigidity h_b E ν`. -/
theorem kirchhoffPlateTensor2D_eq_isotropicTensor {h_b E ν : ℝ} (hν : 1 - ν ^ 2 ≠ 0) :
    kirchhoffPlateTensor2D h_b E ν =
      isotropicTensor (plateFlexuralRigidity h_b E ν * (1 + ν))
        (plateFlexuralRigidity h_b E ν * (1 - ν)) := by
  have h1ν : 1 + ν ≠ 0 := one_add_ne_zero_of_one_sub_sq_ne_zero hν
  funext i j k l
  simp only [kirchhoffPlateTensor2D_apply, isotropicTensor_apply, deviatoricProjector_apply,
    symmIdentity_apply, sphericalProjector_apply, plateFlexuralRigidity_def, Fintype.card_fin,
    Nat.cast_ofNat]
  field_simp [h1ν, hν]
  ring

/-- Embeds a two-dimensional fourth-order tensor on `Fin 2` into the top-left `2 × 2` block of
`FourthOrderTensor (Fin 3)`, vanishing whenever any index equals `2`. -/
def lift2DTensor3D (C : FourthOrderTensor (Fin 2)) : FourthOrderTensor (Fin 3) :=
  fun i j k l ↦
    if h : i.val < 2 ∧ j.val < 2 ∧ k.val < 2 ∧ l.val < 2 then
      C ⟨i.val, h.1⟩ ⟨j.val, h.2.1⟩ ⟨k.val, h.2.2.1⟩ ⟨l.val, h.2.2.2⟩
    else 0

theorem lift2DTensor3D_def (C : FourthOrderTensor (Fin 2)) :
    lift2DTensor3D C = fun i j k l ↦
      if h : i.val < 2 ∧ j.val < 2 ∧ k.val < 2 ∧ l.val < 2 then
        C ⟨i.val, h.1⟩ ⟨j.val, h.2.1⟩ ⟨k.val, h.2.2.1⟩ ⟨l.val, h.2.2.2⟩
      else 0 := rfl

private lemma lift2DTensor3D_eq_zero_of_not (C : FourthOrderTensor (Fin 2)) {i j k l : Fin 3}
    (h : ¬ (i.val < 2 ∧ j.val < 2 ∧ k.val < 2 ∧ l.val < 2)) :
    lift2DTensor3D C i j k l = 0 := by
  dsimp only [lift2DTensor3D_def]; exact dite_eq_right h

@[simp, grind =]
theorem lift2DTensor3D_apply_castSucc (C : FourthOrderTensor (Fin 2)) (i j k l : Fin 2) :
    lift2DTensor3D C i.castSucc j.castSucc k.castSucc l.castSucc = C i j k l := by
  dsimp only [lift2DTensor3D_def]
  rw [dite_eq_left ⟨i.isLt, j.isLt, k.isLt, l.isLt⟩]; rfl

@[simp, grind =] theorem lift2DTensor3D_apply_two_first (C : FourthOrderTensor (Fin 2))
    (j k l : Fin 3) : lift2DTensor3D C 2 j k l = 0 := lift2DTensor3D_eq_zero_of_not C (by omega)

@[simp, grind =] theorem lift2DTensor3D_apply_two_second (C : FourthOrderTensor (Fin 2))
    (i k l : Fin 3) : lift2DTensor3D C i 2 k l = 0 := lift2DTensor3D_eq_zero_of_not C (by omega)

@[simp, grind =] theorem lift2DTensor3D_apply_two_third (C : FourthOrderTensor (Fin 2))
    (i j l : Fin 3) : lift2DTensor3D C i j 2 l = 0 := lift2DTensor3D_eq_zero_of_not C (by omega)

@[simp, grind =] theorem lift2DTensor3D_apply_two_fourth (C : FourthOrderTensor (Fin 2))
    (i j k : Fin 3) : lift2DTensor3D C i j k 2 = 0 := lift2DTensor3D_eq_zero_of_not C (by omega)

theorem lift2DTensor3D_add (A B : FourthOrderTensor (Fin 2)) :
    lift2DTensor3D (A + B) = lift2DTensor3D A + lift2DTensor3D B := by
  funext i j k l
  simp only [lift2DTensor3D_def, Pi.add_apply]
  split_ifs <;> simp

theorem lift2DTensor3D_smul (c : ℝ) (A : FourthOrderTensor (Fin 2)) :
    lift2DTensor3D (c • A) = c • lift2DTensor3D A := by
  funext i j k l
  simp only [lift2DTensor3D_def, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem hasMinorSymm_lift2DTensor3D {C : FourthOrderTensor (Fin 2)} (hC : HasMinorSymm C) :
    HasMinorSymm (lift2DTensor3D C) := by
  rw [hasMinorSymm_iff] at hC ⊢
  intro i j k l
  dsimp only [lift2DTensor3D_def]
  constructor
  · by_cases h1 : i.val < 2 ∧ j.val < 2 ∧ k.val < 2 ∧ l.val < 2
    · have h2 : j.val < 2 ∧ i.val < 2 ∧ k.val < 2 ∧ l.val < 2 := ⟨h1.2.1, h1.1, h1.2.2⟩
      rw [dite_eq_left h2, dite_eq_left h1]
      exact (hC ⟨i.val, h1.1⟩ ⟨j.val, h1.2.1⟩ ⟨k.val, h1.2.2.1⟩ ⟨l.val, h1.2.2.2⟩).1
    · have h2 : ¬ (j.val < 2 ∧ i.val < 2 ∧ k.val < 2 ∧ l.val < 2) := fun h ↦ h1 ⟨h.2.1, h.1, h.2.2⟩
      rw [dite_eq_right h2, dite_eq_right h1]
  · by_cases h1 : i.val < 2 ∧ j.val < 2 ∧ k.val < 2 ∧ l.val < 2
    · have h2 : i.val < 2 ∧ j.val < 2 ∧ l.val < 2 ∧ k.val < 2 :=
        ⟨h1.1, h1.2.1, h1.2.2.2, h1.2.2.1⟩
      rw [dite_eq_left h2, dite_eq_left h1]
      exact (hC ⟨i.val, h1.1⟩ ⟨j.val, h1.2.1⟩ ⟨k.val, h1.2.2.1⟩ ⟨l.val, h1.2.2.2⟩).2
    · have h2 : ¬ (i.val < 2 ∧ j.val < 2 ∧ l.val < 2 ∧ k.val < 2) :=
        fun h ↦ h1 ⟨h.1, h.2.1, h.2.2.2, h.2.2.1⟩
      rw [dite_eq_right h2, dite_eq_right h1]

theorem hasMajorSymm_lift2DTensor3D {C : FourthOrderTensor (Fin 2)} (hC : HasMajorSymm C) :
    HasMajorSymm (lift2DTensor3D C) := by
  rw [hasMajorSymm_iff] at hC ⊢
  intro i j k l
  dsimp only [lift2DTensor3D_def]
  by_cases h1 : i.val < 2 ∧ j.val < 2 ∧ k.val < 2 ∧ l.val < 2
  · have h2 : k.val < 2 ∧ l.val < 2 ∧ i.val < 2 ∧ j.val < 2 :=
      ⟨h1.2.2.1, h1.2.2.2, h1.1, h1.2.1⟩
    rw [dite_eq_left h2, dite_eq_left h1]
    exact hC ⟨i.val, h1.1⟩ ⟨j.val, h1.2.1⟩ ⟨k.val, h1.2.2.1⟩ ⟨l.val, h1.2.2.2⟩
  · have h2 : ¬ (k.val < 2 ∧ l.val < 2 ∧ i.val < 2 ∧ j.val < 2) :=
      fun h ↦ h1 ⟨h.2.2.1, h.2.2.2, h.1, h.2.1⟩
    rw [dite_eq_right h2, dite_eq_right h1]

private lemma lift2DTensor3D_eq_of_castSucc {C : FourthOrderTensor (Fin 2)}
    {T : FourthOrderTensor (Fin 3)}
    (h1 : ∀ a b c d : Fin 2, C a b c d = T a.castSucc b.castSucc c.castSucc d.castSucc)
    (h2 : ∀ i j k l : Fin 3, ¬ (i.val < 2 ∧ j.val < 2 ∧ k.val < 2 ∧ l.val < 2) → T i j k l = 0) :
    lift2DTensor3D C = T := by
  funext i j k l
  by_cases h : i.val < 2 ∧ j.val < 2 ∧ k.val < 2 ∧ l.val < 2
  · rcases h with ⟨hi, hj, hk, hl⟩
    obtain ⟨a, rfl⟩ : ∃ a : Fin 2, a.castSucc = i := ⟨⟨i.val, hi⟩, fin3_castSucc_mk hi⟩
    obtain ⟨b, rfl⟩ : ∃ b : Fin 2, b.castSucc = j := ⟨⟨j.val, hj⟩, fin3_castSucc_mk hj⟩
    obtain ⟨c, rfl⟩ : ∃ c : Fin 2, c.castSucc = k := ⟨⟨k.val, hk⟩, fin3_castSucc_mk hk⟩
    obtain ⟨d, rfl⟩ : ∃ d : Fin 2, d.castSucc = l := ⟨⟨l.val, hl⟩, fin3_castSucc_mk hl⟩
    rw [lift2DTensor3D_apply_castSucc, h1 a b c d]
  · rw [lift2DTensor3D_eq_zero_of_not C h, h2 i j k l h]

theorem tensorComp_lift2DTensor3D (A B : FourthOrderTensor (Fin 2)) :
    tensorComp (lift2DTensor3D A) (lift2DTensor3D B) = lift2DTensor3D (tensorComp A B) := by
  refine (lift2DTensor3D_eq_of_castSucc (fun a b c d ↦ ?_) (fun i j k l h ↦ ?_)).symm
  · simp_rw [tensorComp_apply, sum_fin3_eq_sum_fin2_add_two]
    simp only [lift2DTensor3D_apply_two_fourth, lift2DTensor3D_apply_two_third,
      lift2DTensor3D_apply_castSucc, zero_mul, Fin.sum_univ_two, add_zero]
  · rw [tensorComp_apply]
    refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
    by_cases hpq : p.val < 2 ∧ q.val < 2
    · have hij : ¬ (i.val < 2 ∧ j.val < 2) ∨ ¬ (k.val < 2 ∧ l.val < 2) := by omega
      rcases hij with hij | hkl
      · rw [lift2DTensor3D_eq_zero_of_not A (by omega), zero_mul]
      · rw [lift2DTensor3D_eq_zero_of_not B (by omega), mul_zero]
    · rw [lift2DTensor3D_eq_zero_of_not A (by omega), zero_mul]

/-- Three-dimensional Poisson-Kirchhoff plate bending stiffness tensor on `Fin 3`, coinciding
with `kirchhoffPlateTensor2D` on indices `< 2` and vanishing whenever any index equals `2`. -/
noncomputable def kirchhoffPlateTensor3D (h_b E ν : ℝ) : FourthOrderTensor (Fin 3) :=
  lift2DTensor3D (kirchhoffPlateTensor2D h_b E ν)

theorem kirchhoffPlateTensor3D_def (h_b E ν : ℝ) :
    kirchhoffPlateTensor3D h_b E ν = lift2DTensor3D (kirchhoffPlateTensor2D h_b E ν) := rfl

@[simp, grind =]
theorem kirchhoffPlateTensor3D_apply_castSucc (h_b E ν : ℝ) (i j k l : Fin 2) :
    kirchhoffPlateTensor3D h_b E ν i.castSucc j.castSucc k.castSucc l.castSucc =
      kirchhoffPlateTensor2D h_b E ν i j k l :=
  lift2DTensor3D_apply_castSucc (kirchhoffPlateTensor2D h_b E ν) i j k l

@[simp, grind =] theorem kirchhoffPlateTensor3D_apply_two_first (h_b E ν : ℝ) (j k l : Fin 3) :
    kirchhoffPlateTensor3D h_b E ν 2 j k l = 0 :=
  lift2DTensor3D_apply_two_first (kirchhoffPlateTensor2D h_b E ν) j k l

@[simp, grind =] theorem kirchhoffPlateTensor3D_apply_two_second (h_b E ν : ℝ) (i k l : Fin 3) :
    kirchhoffPlateTensor3D h_b E ν i 2 k l = 0 :=
  lift2DTensor3D_apply_two_second (kirchhoffPlateTensor2D h_b E ν) i k l

@[simp, grind =] theorem kirchhoffPlateTensor3D_apply_two_third (h_b E ν : ℝ) (i j l : Fin 3) :
    kirchhoffPlateTensor3D h_b E ν i j 2 l = 0 :=
  lift2DTensor3D_apply_two_third (kirchhoffPlateTensor2D h_b E ν) i j l

@[simp, grind =] theorem kirchhoffPlateTensor3D_apply_two_fourth (h_b E ν : ℝ) (i j k : Fin 3) :
    kirchhoffPlateTensor3D h_b E ν i j k 2 = 0 :=
  lift2DTensor3D_apply_two_fourth (kirchhoffPlateTensor2D h_b E ν) i j k

theorem kirchhoffPlateTensor3D_apply_of_lt (h_b E ν : ℝ) {i j k l : Fin 3}
    (hi : i.val < 2) (hj : j.val < 2) (hk : k.val < 2) (hl : l.val < 2) :
    kirchhoffPlateTensor3D h_b E ν i j k l =
      kirchhoffPlateTensor2D h_b E ν ⟨i.val, hi⟩ ⟨j.val, hj⟩ ⟨k.val, hk⟩ ⟨l.val, hl⟩ := by
  dsimp only [kirchhoffPlateTensor3D_def, lift2DTensor3D_def]
  exact dite_eq_left ⟨hi, hj, hk, hl⟩

/-- Mass-density normalized 3D Poisson-Kirchhoff plate stiffness tensor `ρ_w⁻¹ • C`. -/
noncomputable def kirchhoffPlateTensor3DNormalized (h_b E ν ρ_w : ℝ) :
    FourthOrderTensor (Fin 3) :=
  ρ_w⁻¹ • kirchhoffPlateTensor3D h_b E ν

theorem kirchhoffPlateTensor3DNormalized_def (h_b E ν ρ_w : ℝ) :
    kirchhoffPlateTensor3DNormalized h_b E ν ρ_w =
      ρ_w⁻¹ • kirchhoffPlateTensor3D h_b E ν := rfl

@[simp, grind =]
theorem kirchhoffPlateTensor3DNormalized_apply (h_b E ν ρ_w : ℝ) (i j k l : Fin 3) :
    kirchhoffPlateTensor3DNormalized h_b E ν ρ_w i j k l =
      ρ_w⁻¹ * kirchhoffPlateTensor3D h_b E ν i j k l := rfl

end PlateDefinitions

/-! ### 2. Index Symmetries, Spectral Quadratic Form, and Rayleigh Bounds -/

section SymmetriesAndRayleigh

/-- Minor symmetries of the 2D Poisson-Kirchhoff plate stiffness tensor. -/
theorem hasMinorSymm_kirchhoffPlateTensor2D (h_b E ν : ℝ) :
    HasMinorSymm (kirchhoffPlateTensor2D h_b E ν) := by
  rw [hasMinorSymm_iff]
  intro i j k l
  constructor
  · simp only [kirchhoffPlateTensor2D_apply]
    rw [isSymm_one.apply i j]
    ring
  · simp only [kirchhoffPlateTensor2D_apply]
    rw [isSymm_one.apply k l]
    ring

/-- Major symmetry of the 2D Poisson-Kirchhoff plate stiffness tensor. -/
theorem hasMajorSymm_kirchhoffPlateTensor2D (h_b E ν : ℝ) :
    HasMajorSymm (kirchhoffPlateTensor2D h_b E ν) := by
  rw [hasMajorSymm_iff]
  intro i j k l
  simp only [kirchhoffPlateTensor2D_apply]
  rw [isSymm_one.apply k i, isSymm_one.apply l j, isSymm_one.apply k j, isSymm_one.apply l i]
  ring

/-- Minor symmetries of the 3D Poisson-Kirchhoff plate stiffness tensor. -/
theorem hasMinorSymm_kirchhoffPlateTensor3D (h_b E ν : ℝ) :
    HasMinorSymm (kirchhoffPlateTensor3D h_b E ν) :=
  hasMinorSymm_lift2DTensor3D (hasMinorSymm_kirchhoffPlateTensor2D h_b E ν)

/-- Major symmetry of the 3D Poisson-Kirchhoff plate stiffness tensor. -/
theorem hasMajorSymm_kirchhoffPlateTensor3D (h_b E ν : ℝ) :
    HasMajorSymm (kirchhoffPlateTensor3D h_b E ν) :=
  hasMajorSymm_lift2DTensor3D (hasMajorSymm_kirchhoffPlateTensor2D h_b E ν)

/-- Minor symmetries of the normalized 3D Poisson-Kirchhoff plate stiffness tensor. -/
theorem hasMinorSymm_kirchhoffPlateTensor3DNormalized (h_b E ν ρ_w : ℝ) :
    HasMinorSymm (kirchhoffPlateTensor3DNormalized h_b E ν ρ_w) :=
  hasMinorSymm_smul _ (hasMinorSymm_kirchhoffPlateTensor3D h_b E ν)

/-- Major symmetry of the normalized 3D Poisson-Kirchhoff plate stiffness tensor. -/
theorem hasMajorSymm_kirchhoffPlateTensor3DNormalized (h_b E ν ρ_w : ℝ) :
    HasMajorSymm (kirchhoffPlateTensor3DNormalized h_b E ν ρ_w) :=
  hasMajorSymm_smul _ (hasMajorSymm_kirchhoffPlateTensor3D h_b E ν)

/-- Exact spectral quadratic-form decomposition of `kirchhoffPlateTensor3D`:
when `1 - ν ^ 2 ≠ 0`, for every `A : Matrix (Fin 3) (Fin 3) ℝ`,
`C :: (A ⊗ A) = D * (1 + ν) * ((A₀₀ + A₁₁)² / 2) +
  D * (1 - ν) * ((A₀₀ - A₁₁)² / 2 + (A₀₁ + A₁₀)² / 2)`. -/
theorem quadContract_kirchhoffPlateTensor3D {h_b E ν : ℝ} (hν : 1 - ν ^ 2 ≠ 0)
    (A : Matrix (Fin 3) (Fin 3) ℝ) :
    quadContract (kirchhoffPlateTensor3D h_b E ν) (outerProd A A) =
      plateFlexuralRigidity h_b E ν * (1 + ν) * ((A 0 0 + A 1 1) ^ 2 / 2) +
        plateFlexuralRigidity h_b E ν * (1 - ν) *
          ((A 0 0 - A 1 1) ^ 2 / 2 + (A 0 1 + A 1 0) ^ 2 / 2) := by
  have h1ν : 1 + ν ≠ 0 := one_add_ne_zero_of_one_sub_sq_ne_zero hν
  rw [quadContract_def]
  simp_rw [sum_fin3_eq_sum_fin2_add_two]
  simp only [outerProd_apply, kirchhoffPlateTensor3D_apply_two_first,
    kirchhoffPlateTensor3D_apply_two_second, kirchhoffPlateTensor3D_apply_two_third,
    kirchhoffPlateTensor3D_apply_two_fourth, zero_mul, add_zero,
    kirchhoffPlateTensor3D_apply_castSucc, Fin.sum_univ_two, Fin.castSucc_zero,
    Fin.castSucc_one, kirchhoffPlateTensor2D_apply, plateFlexuralRigidity_def, Matrix.one_apply]
  norm_num
  field_simp [h1ν, hν]
  ring

/-- Frobenius inner product form `⟪A, C : A⟫` of `quadContract_kirchhoffPlateTensor3D`. -/
theorem inner_applyMatrix_kirchhoffPlateTensor3D {h_b E ν : ℝ} (hν : 1 - ν ^ 2 ≠ 0)
    (A : Matrix (Fin 3) (Fin 3) ℝ) :
    ⟪A, applyMatrix (kirchhoffPlateTensor3D h_b E ν) A⟫_ℝ =
      plateFlexuralRigidity h_b E ν * (1 + ν) * ((A 0 0 + A 1 1) ^ 2 / 2) +
        plateFlexuralRigidity h_b E ν * (1 - ν) *
          ((A 0 0 - A 1 1) ^ 2 / 2 + (A 0 1 + A 1 0) ^ 2 / 2) := by
  rw [← quadContract_outerProd_right, quadContract_kirchhoffPlateTensor3D hν]

/-- Unconditional nonnegativity of the plate bending quadratic form for `0 ≤ h_b`, `0 ≤ E`, and
`|ν| < 1`. -/
theorem quadContract_kirchhoffPlateTensor3D_nonneg {h_b E ν : ℝ}
    (hhb : 0 ≤ h_b) (hE : 0 ≤ E) (hν : |ν| < 1) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    0 ≤ quadContract (kirchhoffPlateTensor3D h_b E ν) (outerProd A A) := by
  rw [quadContract_kirchhoffPlateTensor3D (one_sub_sq_ne_zero_of_abs_lt_one hν)]
  have hD : 0 ≤ plateFlexuralRigidity h_b E ν := plateFlexuralRigidity_nonneg hhb hE hν
  have h1 : 0 < 1 + ν := one_add_pos_of_abs_lt_one hν
  have h2 : 0 < 1 - ν := one_sub_pos_of_abs_lt_one hν
  positivity

private lemma frobenius_norm_sq_fin3 (A : Matrix (Fin 3) (Fin 3) ℝ) :
    ‖A‖ ^ 2 =
      A 0 0 ^ 2 + A 0 1 ^ 2 + A 0 2 ^ 2 +
        A 1 0 ^ 2 + A 1 1 ^ 2 + A 1 2 ^ 2 +
        A 2 0 ^ 2 + A 2 1 ^ 2 + A 2 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
  simp only [Fin.sum_univ_three]
  ring

private lemma frobenius_norm_sq_fin3_symm_inPlane {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hAsymm : A.IsSymm) (hA2 : ∀ i : Fin 3, A i 2 = 0) :
    ‖A‖ ^ 2 =
      (A 0 0 + A 1 1) ^ 2 / 2 + ((A 0 0 - A 1 1) ^ 2 / 2 + (A 0 1 + A 1 0) ^ 2 / 2) := by
  have h02 : A 0 2 = 0 := hA2 0
  have h12 : A 1 2 = 0 := hA2 1
  have h22 : A 2 2 = 0 := hA2 2
  have h20 : A 2 0 = 0 := by rw [← hAsymm.apply 2 0, h02]
  have h21 : A 2 1 = 0 := by rw [← hAsymm.apply 2 1, h12]
  have h10 : A 1 0 = A 0 1 := (hAsymm.apply 1 0).symm
  rw [frobenius_norm_sq_fin3, h02, h12, h22, h20, h21, h10]
  ring

/-- Rayleigh coercivity lower bound on symmetric in-plane matrices (`A.IsSymm` and
`∀ i, A i 2 = 0`):
`plateFlexuralRigidity h_b E ν * (1 - |ν|) * ‖A‖ ^ 2 ≤ C :: (A ⊗ A)`. -/
theorem quadContract_kirchhoffPlateTensor3D_ge {h_b E ν : ℝ}
    (hhb : 0 ≤ h_b) (hE : 0 ≤ E) (hν : |ν| < 1)
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hAsymm : A.IsSymm) (hA2 : ∀ i : Fin 3, A i 2 = 0) :
    plateFlexuralRigidity h_b E ν * (1 - |ν|) * ‖A‖ ^ 2 ≤
      quadContract (kirchhoffPlateTensor3D h_b E ν) (outerProd A A) := by
  rw [quadContract_kirchhoffPlateTensor3D (one_sub_sq_ne_zero_of_abs_lt_one hν),
    frobenius_norm_sq_fin3_symm_inPlane hAsymm hA2]
  set D := plateFlexuralRigidity h_b E ν
  set S1 := (A 0 0 + A 1 1) ^ 2 / 2
  set S2 := (A 0 0 - A 1 1) ^ 2 / 2 + (A 0 1 + A 1 0) ^ 2 / 2
  have hD : 0 ≤ D := plateFlexuralRigidity_nonneg hhb hE hν
  have hS1 : 0 ≤ S1 := by positivity
  have hS2 : 0 ≤ S2 := by positivity
  have hcomb : (1 - |ν|) * (S1 + S2) ≤ (1 + ν) * S1 + (1 - ν) * S2 := by
    nlinarith [neg_abs_le ν, le_abs_self ν]
  nlinarith

/-- Strict positive definiteness of `kirchhoffPlateTensor3D` on nonzero symmetric in-plane
matrices whenever `0 < h_b`, `0 < E`, and `|ν| < 1`. -/
theorem quadContract_kirchhoffPlateTensor3D_pos {h_b E ν : ℝ}
    (hhb : 0 < h_b) (hE : 0 < E) (hν : |ν| < 1)
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hAsymm : A.IsSymm) (hA2 : ∀ i : Fin 3, A i 2 = 0)
    (hAne : A ≠ 0) :
    0 < quadContract (kirchhoffPlateTensor3D h_b E ν) (outerProd A A) := by
  have hD : 0 < plateFlexuralRigidity h_b E ν := plateFlexuralRigidity_pos hhb hE hν
  have h1ν : 0 < 1 - |ν| := by linarith
  have hnorm : 0 < ‖A‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hAne)
  have hlow : 0 < plateFlexuralRigidity h_b E ν * (1 - |ν|) * ‖A‖ ^ 2 := by positivity
  exact lt_of_lt_of_le hlow (quadContract_kirchhoffPlateTensor3D_ge hhb.le hE.le hν hAsymm hA2)

/-- Unconstrained Rayleigh trace upper bound for arbitrary matrices `A : Matrix (Fin 3) (Fin 3) ℝ`:
`C :: (A ⊗ A) ≤ plateFlexuralRigidity h_b E ν * (1 + |ν|) * ‖A‖ ^ 2`. -/
theorem quadContract_kirchhoffPlateTensor3D_le {h_b E ν : ℝ}
    (hhb : 0 ≤ h_b) (hE : 0 ≤ E) (hν : |ν| < 1) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    quadContract (kirchhoffPlateTensor3D h_b E ν) (outerProd A A) ≤
      plateFlexuralRigidity h_b E ν * (1 + |ν|) * ‖A‖ ^ 2 := by
  rw [quadContract_kirchhoffPlateTensor3D (one_sub_sq_ne_zero_of_abs_lt_one hν)]
  set D := plateFlexuralRigidity h_b E ν
  set S1 := (A 0 0 + A 1 1) ^ 2 / 2
  set S2 := (A 0 0 - A 1 1) ^ 2 / 2 + (A 0 1 + A 1 0) ^ 2 / 2
  have hD : 0 ≤ D := plateFlexuralRigidity_nonneg hhb hE hν
  have hS1 : 0 ≤ S1 := by positivity
  have hS2 : 0 ≤ S2 := by positivity
  have hsum : S1 + S2 ≤ ‖A‖ ^ 2 := by
    rw [frobenius_norm_sq_fin3]
    dsimp only [S1, S2]
    nlinarith [sq_nonneg (A 0 1 - A 1 0), sq_nonneg (A 0 2), sq_nonneg (A 1 2),
      sq_nonneg (A 2 0), sq_nonneg (A 2 1), sq_nonneg (A 2 2)]
  have hcomb : (1 + ν) * S1 + (1 - ν) * S2 ≤ (1 + |ν|) * ‖A‖ ^ 2 := by
    nlinarith [neg_abs_le ν, le_abs_self ν, abs_nonneg ν]
  nlinarith

/-- Rayleigh coercivity lower bound for the mass-density normalized plate tensor. -/
theorem quadContract_kirchhoffPlateTensor3DNormalized_ge {h_b E ν ρ_w : ℝ}
    (hhb : 0 ≤ h_b) (hE : 0 ≤ E) (hν : |ν| < 1) (hρ : 0 ≤ ρ_w)
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hAsymm : A.IsSymm) (hA2 : ∀ i : Fin 3, A i 2 = 0) :
    ρ_w⁻¹ * plateFlexuralRigidity h_b E ν * (1 - |ν|) * ‖A‖ ^ 2 ≤
      quadContract (kirchhoffPlateTensor3DNormalized h_b E ν ρ_w) (outerProd A A) := by
  rw [kirchhoffPlateTensor3DNormalized_def, quadContract_smul_left, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (by simpa [mul_assoc] using quadContract_kirchhoffPlateTensor3D_ge hhb hE hν hAsymm hA2)
    (inv_nonneg.mpr hρ)

/-- Strict positive definiteness of the mass-density normalized plate tensor on nonzero symmetric
in-plane matrices for `0 < ρ_w`. -/
theorem quadContract_kirchhoffPlateTensor3DNormalized_pos {h_b E ν ρ_w : ℝ}
    (hhb : 0 < h_b) (hE : 0 < E) (hν : |ν| < 1) (hρ : 0 < ρ_w)
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hAsymm : A.IsSymm) (hA2 : ∀ i : Fin 3, A i 2 = 0)
    (hAne : A ≠ 0) :
    0 < quadContract (kirchhoffPlateTensor3DNormalized h_b E ν ρ_w) (outerProd A A) := by
  rw [kirchhoffPlateTensor3DNormalized_def, quadContract_smul_left]
  exact mul_pos (inv_pos.mpr hρ)
    (quadContract_kirchhoffPlateTensor3D_pos hhb hE hν hAsymm hA2 hAne)

/-- Unconstrained Rayleigh trace upper bound for the mass-density normalized plate tensor. -/
theorem quadContract_kirchhoffPlateTensor3DNormalized_le {h_b E ν ρ_w : ℝ}
    (hhb : 0 ≤ h_b) (hE : 0 ≤ E) (hν : |ν| < 1) (hρ : 0 ≤ ρ_w)
    (A : Matrix (Fin 3) (Fin 3) ℝ) :
    quadContract (kirchhoffPlateTensor3DNormalized h_b E ν ρ_w) (outerProd A A) ≤
      ρ_w⁻¹ * plateFlexuralRigidity h_b E ν * (1 + |ν|) * ‖A‖ ^ 2 := by
  rw [kirchhoffPlateTensor3DNormalized_def, quadContract_smul_left, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (by simpa [mul_assoc] using quadContract_kirchhoffPlateTensor3D_le hhb hE hν A)
    (inv_nonneg.mpr hρ)

end SymmetriesAndRayleigh

/-! ### 3. Closed-Form Fourth-Order Square-Root Tensor -/

section SquareRootTensor

/-- Orthogonal rank-1 spherical projector on the top-left `2 × 2` block of `Fin 3`. -/
noncomputable def plateSphericalProjector3D : FourthOrderTensor (Fin 3) :=
  lift2DTensor3D (sphericalProjector (ι := Fin 2))

theorem plateSphericalProjector3D_def :
    plateSphericalProjector3D = lift2DTensor3D (sphericalProjector (ι := Fin 2)) := rfl

/-- Orthogonal rank-2 deviatoric projector on the top-left `2 × 2` block of `Fin 3`. -/
noncomputable def plateDeviatoricProjector3D : FourthOrderTensor (Fin 3) :=
  lift2DTensor3D (deviatoricProjector (ι := Fin 2))

theorem plateDeviatoricProjector3D_def :
    plateDeviatoricProjector3D = lift2DTensor3D (deviatoricProjector (ι := Fin 2)) := rfl

theorem hasMinorSymm_plateSphericalProjector3D : HasMinorSymm plateSphericalProjector3D :=
  hasMinorSymm_lift2DTensor3D hasMinorSymm_sphericalProjector

theorem hasMajorSymm_plateSphericalProjector3D : HasMajorSymm plateSphericalProjector3D :=
  hasMajorSymm_lift2DTensor3D hasMajorSymm_sphericalProjector

theorem hasMinorSymm_plateDeviatoricProjector3D : HasMinorSymm plateDeviatoricProjector3D :=
  hasMinorSymm_lift2DTensor3D hasMinorSymm_deviatoricProjector

theorem hasMajorSymm_plateDeviatoricProjector3D : HasMajorSymm plateDeviatoricProjector3D :=
  hasMajorSymm_lift2DTensor3D hasMajorSymm_deviatoricProjector

theorem tensorComp_plateSphericalProjector3D_self :
    tensorComp plateSphericalProjector3D plateSphericalProjector3D = plateSphericalProjector3D := by
  rw [plateSphericalProjector3D_def, tensorComp_lift2DTensor3D, tensorComp_sphericalProjector_self]

theorem tensorComp_plateDeviatoricProjector3D_self :
    tensorComp plateDeviatoricProjector3D plateDeviatoricProjector3D =
      plateDeviatoricProjector3D := by
  rw [plateDeviatoricProjector3D_def, tensorComp_lift2DTensor3D,
    tensorComp_deviatoricProjector_self]

theorem tensorComp_plateSphericalProjector3D_deviatoricProjector :
    tensorComp plateSphericalProjector3D plateDeviatoricProjector3D = 0 := by
  rw [plateSphericalProjector3D_def, plateDeviatoricProjector3D_def, tensorComp_lift2DTensor3D,
    tensorComp_sphericalProjector_deviatoricProjector]
  funext i j k l; simp [lift2DTensor3D_def]

theorem tensorComp_plateDeviatoricProjector3D_sphericalProjector :
    tensorComp plateDeviatoricProjector3D plateSphericalProjector3D = 0 := by
  rw [plateSphericalProjector3D_def, plateDeviatoricProjector3D_def, tensorComp_lift2DTensor3D,
    tensorComp_deviatoricProjector_sphericalProjector]
  funext i j k l; simp [lift2DTensor3D_def]

/-- Explicit rank-1 outer-product representation `E₀ ⊗ E₀` of `plateSphericalProjector3D` with
unit in-plane spherical mode `E₀ = (1 / √2) diag(1, 1, 0)`. -/
theorem plateSphericalProjector3D_eq_outerProd :
    let s : ℝ := 1 / Real.sqrt 2
    let E₀ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![s, 0, 0], ![0, s, 0], ![0, 0, 0]]
    plateSphericalProjector3D = outerProd E₀ E₀ := by
  intro s E₀
  have hs : s * s = 1 / 2 := by
    dsimp only [s]; rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
  have h2r : ∀ j, E₀ 2 j = 0 := fun j ↦ by fin_cases j <;> rfl
  have h2c : ∀ i, E₀ i 2 = 0 := fun i ↦ by fin_cases i <;> rfl
  rw [plateSphericalProjector3D_def]
  refine lift2DTensor3D_eq_of_castSucc (fun a b c d ↦ ?_) (fun i j k l h ↦ ?_)
  · fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp [outerProd_apply, E₀, sphericalProjector_apply, hs]
  · rcases (by omega : i = 2 ∨ j = 2 ∨ k = 2 ∨ l = 2) with rfl | rfl | rfl | rfl <;>
      simp [outerProd_apply, h2r, h2c]

/-- Explicit rank-2 outer-product representation `E₁ ⊗ E₁ + E₂ ⊗ E₂` of
`plateDeviatoricProjector3D` with orthonormal in-plane deviatoric modes
`E₁ = (1 / √2) diag(1, -1, 0)` and `E₂ = (1 / √2) (e₀ ⊗ e₁ + e₁ ⊗ e₀)`. -/
theorem plateDeviatoricProjector3D_eq_outerProd :
    let s : ℝ := 1 / Real.sqrt 2
    let E₁ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![s, 0, 0], ![0, -s, 0], ![0, 0, 0]]
    let E₂ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, s, 0], ![s, 0, 0], ![0, 0, 0]]
    plateDeviatoricProjector3D = outerProd E₁ E₁ + outerProd E₂ E₂ := by
  intro s E₁ E₂
  have hs : s * s = 1 / 2 := by
    dsimp only [s]; rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
  have h1r : ∀ j, E₁ 2 j = 0 := fun j ↦ by fin_cases j <;> rfl
  have h1c : ∀ i, E₁ i 2 = 0 := fun i ↦ by fin_cases i <;> rfl
  have h2r : ∀ j, E₂ 2 j = 0 := fun j ↦ by fin_cases j <;> rfl
  have h2c : ∀ i, E₂ i 2 = 0 := fun i ↦ by fin_cases i <;> rfl
  rw [plateDeviatoricProjector3D_def]
  refine lift2DTensor3D_eq_of_castSucc (fun a b c d ↦ ?_) (fun i j k l h ↦ ?_)
  · fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp [outerProd_apply, E₁, E₂, deviatoricProjector_apply, symmIdentity_apply,
        sphericalProjector_apply, hs] <;> norm_num
  · rcases (by omega : i = 2 ∨ j = 2 ∨ k = 2 ∨ l = 2) with rfl | rfl | rfl | rfl <;>
      simp [outerProd_apply, h1r, h1c, h2r, h2c]

/-- Spectral Walpole decomposition of `kirchhoffPlateTensor3D h_b E ν` when `1 - ν ^ 2 ≠ 0`:
`C = (D * (1 + ν)) • plateSphericalProjector3D + (D * (1 - ν)) • plateDeviatoricProjector3D`. -/
theorem kirchhoffPlateTensor3D_eq_spectral_sum {h_b E ν : ℝ} (hν : 1 - ν ^ 2 ≠ 0) :
    kirchhoffPlateTensor3D h_b E ν =
      (plateFlexuralRigidity h_b E ν * (1 + ν)) • plateSphericalProjector3D +
        (plateFlexuralRigidity h_b E ν * (1 - ν)) • plateDeviatoricProjector3D := by
  rw [kirchhoffPlateTensor3D_def, kirchhoffPlateTensor2D_eq_isotropicTensor hν,
    isotropicTensor_def, lift2DTensor3D_add, lift2DTensor3D_smul, lift2DTensor3D_smul,
    plateSphericalProjector3D_def, plateDeviatoricProjector3D_def]

/-- Closed-form fourth-order square-root stiffness tensor `C^{1/2}` for the 3D Poisson-Kirchhoff
plate model, built from `plateSphericalProjector3D` and `plateDeviatoricProjector3D` with
eigenvalues `Real.sqrt (D * (1 + ν))` and `Real.sqrt (D * (1 - ν))`. -/
noncomputable def kirchhoffPlateTensorSqrt3D (h_b E ν : ℝ) : FourthOrderTensor (Fin 3) :=
  Real.sqrt (plateFlexuralRigidity h_b E ν * (1 + ν)) • plateSphericalProjector3D +
    Real.sqrt (plateFlexuralRigidity h_b E ν * (1 - ν)) • plateDeviatoricProjector3D

theorem kirchhoffPlateTensorSqrt3D_def (h_b E ν : ℝ) :
    kirchhoffPlateTensorSqrt3D h_b E ν =
      Real.sqrt (plateFlexuralRigidity h_b E ν * (1 + ν)) • plateSphericalProjector3D +
        Real.sqrt (plateFlexuralRigidity h_b E ν * (1 - ν)) • plateDeviatoricProjector3D := rfl

@[simp, grind =] theorem kirchhoffPlateTensorSqrt3D_apply_two_first (h_b E ν : ℝ)
    (j k l : Fin 3) : kirchhoffPlateTensorSqrt3D h_b E ν 2 j k l = 0 := by
  simp [kirchhoffPlateTensorSqrt3D_def, plateSphericalProjector3D_def,
    plateDeviatoricProjector3D_def]

@[simp, grind =] theorem kirchhoffPlateTensorSqrt3D_apply_two_second (h_b E ν : ℝ)
    (i k l : Fin 3) : kirchhoffPlateTensorSqrt3D h_b E ν i 2 k l = 0 := by
  simp [kirchhoffPlateTensorSqrt3D_def, plateSphericalProjector3D_def,
    plateDeviatoricProjector3D_def]

@[simp, grind =] theorem kirchhoffPlateTensorSqrt3D_apply_two_third (h_b E ν : ℝ)
    (i j l : Fin 3) : kirchhoffPlateTensorSqrt3D h_b E ν i j 2 l = 0 := by
  simp [kirchhoffPlateTensorSqrt3D_def, plateSphericalProjector3D_def,
    plateDeviatoricProjector3D_def]

@[simp, grind =] theorem kirchhoffPlateTensorSqrt3D_apply_two_fourth (h_b E ν : ℝ)
    (i j k : Fin 3) : kirchhoffPlateTensorSqrt3D h_b E ν i j k 2 = 0 := by
  simp [kirchhoffPlateTensorSqrt3D_def, plateSphericalProjector3D_def,
    plateDeviatoricProjector3D_def]

/-- Minor symmetries of `kirchhoffPlateTensorSqrt3D`. -/
theorem hasMinorSymm_kirchhoffPlateTensorSqrt3D (h_b E ν : ℝ) :
    HasMinorSymm (kirchhoffPlateTensorSqrt3D h_b E ν) :=
  hasMinorSymm_add (hasMinorSymm_smul _ hasMinorSymm_plateSphericalProjector3D)
    (hasMinorSymm_smul _ hasMinorSymm_plateDeviatoricProjector3D)

/-- Major symmetry of `kirchhoffPlateTensorSqrt3D`. -/
theorem hasMajorSymm_kirchhoffPlateTensorSqrt3D (h_b E ν : ℝ) :
    HasMajorSymm (kirchhoffPlateTensorSqrt3D h_b E ν) :=
  hasMajorSymm_add (hasMajorSymm_smul _ hasMajorSymm_plateSphericalProjector3D)
    (hasMajorSymm_smul _ hasMajorSymm_plateDeviatoricProjector3D)

/-- Exact fourth-order square-root composition identity `C^{1/2} : C^{1/2} = C` for `0 ≤ h_b`,
`0 ≤ E`, and `|ν| < 1`. -/
theorem tensorComp_kirchhoffPlateTensorSqrt3D_self {h_b E ν : ℝ}
    (hhb : 0 ≤ h_b) (hE : 0 ≤ E) (hν : |ν| < 1) :
    tensorComp (kirchhoffPlateTensorSqrt3D h_b E ν) (kirchhoffPlateTensorSqrt3D h_b E ν) =
      kirchhoffPlateTensor3D h_b E ν := by
  set D := plateFlexuralRigidity h_b E ν
  have hD : 0 ≤ D := plateFlexuralRigidity_nonneg hhb hE hν
  have h1 : 0 ≤ D * (1 + ν) := mul_nonneg hD (one_add_pos_of_abs_lt_one hν).le
  have h2 : 0 ≤ D * (1 - ν) := mul_nonneg hD (one_sub_pos_of_abs_lt_one hν).le
  rw [kirchhoffPlateTensorSqrt3D_def, tensorComp_add_left, tensorComp_add_right,
    tensorComp_add_right, tensorComp_smul_left, tensorComp_smul_left, tensorComp_smul_left,
    tensorComp_smul_left, tensorComp_smul_right, tensorComp_smul_right, tensorComp_smul_right,
    tensorComp_smul_right, tensorComp_plateSphericalProjector3D_self,
    tensorComp_plateSphericalProjector3D_deviatoricProjector,
    tensorComp_plateDeviatoricProjector3D_sphericalProjector,
    tensorComp_plateDeviatoricProjector3D_self]
  simp only [smul_zero, add_zero, zero_add, smul_smul]
  rw [Real.mul_self_sqrt h1, Real.mul_self_sqrt h2,
    ← kirchhoffPlateTensor3D_eq_spectral_sum (one_sub_sq_ne_zero_of_abs_lt_one hν)]

/-- Polarization inner-product identity `⟪C^{1/2} : A, C^{1/2} : B⟫ = ⟪C : A, B⟫`. -/
theorem inner_applyMatrix_kirchhoffPlateTensorSqrt3D_eq {h_b E ν : ℝ}
    (hhb : 0 ≤ h_b) (hE : 0 ≤ E) (hν : |ν| < 1) (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    ⟪applyMatrix (kirchhoffPlateTensorSqrt3D h_b E ν) A,
      applyMatrix (kirchhoffPlateTensorSqrt3D h_b E ν) B⟫_ℝ =
      ⟪applyMatrix (kirchhoffPlateTensor3D h_b E ν) A, B⟫_ℝ := by
  rw [frobenius_inner_applyMatrix_of_hasMajorSymm (hasMajorSymm_kirchhoffPlateTensorSqrt3D h_b E ν),
    ← applyMatrix_tensorComp, tensorComp_kirchhoffPlateTensorSqrt3D_self hhb hE hν]

/-- Frobenius norm-squared identity `‖C^{1/2} : A‖ ^ 2 = C :: (A ⊗ A)`. -/
theorem norm_applyMatrix_kirchhoffPlateTensorSqrt3D_sq {h_b E ν : ℝ}
    (hhb : 0 ≤ h_b) (hE : 0 ≤ E) (hν : |ν| < 1) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    ‖applyMatrix (kirchhoffPlateTensorSqrt3D h_b E ν) A‖ ^ 2 =
      quadContract (kirchhoffPlateTensor3D h_b E ν) (outerProd A A) := by
  rw [← real_inner_self_eq_norm_sq, inner_applyMatrix_kirchhoffPlateTensorSqrt3D_eq hhb hE hν,
    real_inner_comm, ← quadContract_outerProd_right]

/-- Frobenius norm-squared inner-product identity `‖C^{1/2} : A‖ ^ 2 = ⟪A, C : A⟫`. -/
theorem norm_applyMatrix_kirchhoffPlateTensorSqrt3D_sq_eq_inner {h_b E ν : ℝ}
    (hhb : 0 ≤ h_b) (hE : 0 ≤ E) (hν : |ν| < 1) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    ‖applyMatrix (kirchhoffPlateTensorSqrt3D h_b E ν) A‖ ^ 2 =
      ⟪A, applyMatrix (kirchhoffPlateTensor3D h_b E ν) A⟫_ℝ := by
  rw [norm_applyMatrix_kirchhoffPlateTensorSqrt3D_sq hhb hE hν, quadContract_outerProd_right]

/-- Frobenius operator bound for the square-root plate tensor:
`‖C^{1/2} : A‖ ^ 2 ≤ plateFlexuralRigidity h_b E ν * (1 + |ν|) * ‖A‖ ^ 2`. -/
theorem norm_applyMatrix_kirchhoffPlateTensorSqrt3D_sq_le {h_b E ν : ℝ}
    (hhb : 0 ≤ h_b) (hE : 0 ≤ E) (hν : |ν| < 1) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    ‖applyMatrix (kirchhoffPlateTensorSqrt3D h_b E ν) A‖ ^ 2 ≤
      plateFlexuralRigidity h_b E ν * (1 + |ν|) * ‖A‖ ^ 2 := by
  rw [norm_applyMatrix_kirchhoffPlateTensorSqrt3D_sq hhb hE hν]
  exact quadContract_kirchhoffPlateTensor3D_le hhb hE hν A

/-- Mass-density normalized fourth-order square-root stiffness tensor
`C_ρ^{1/2} = √(ρ_w⁻¹) • C^{1/2}`. -/
noncomputable def kirchhoffPlateTensorSqrt3DNormalized (h_b E ν ρ_w : ℝ) :
    FourthOrderTensor (Fin 3) :=
  Real.sqrt ρ_w⁻¹ • kirchhoffPlateTensorSqrt3D h_b E ν

theorem kirchhoffPlateTensorSqrt3DNormalized_def (h_b E ν ρ_w : ℝ) :
    kirchhoffPlateTensorSqrt3DNormalized h_b E ν ρ_w =
      Real.sqrt ρ_w⁻¹ • kirchhoffPlateTensorSqrt3D h_b E ν := rfl

theorem tensorComp_kirchhoffPlateTensorSqrt3DNormalized_self {h_b E ν ρ_w : ℝ}
    (hhb : 0 ≤ h_b) (hE : 0 ≤ E) (hν : |ν| < 1) (hρ : 0 ≤ ρ_w) :
    tensorComp (kirchhoffPlateTensorSqrt3DNormalized h_b E ν ρ_w)
        (kirchhoffPlateTensorSqrt3DNormalized h_b E ν ρ_w) =
      kirchhoffPlateTensor3DNormalized h_b E ν ρ_w := by
  rw [kirchhoffPlateTensorSqrt3DNormalized_def, tensorComp_smul_left, tensorComp_smul_right,
    smul_smul, Real.mul_self_sqrt (inv_nonneg.mpr hρ),
    tensorComp_kirchhoffPlateTensorSqrt3D_self hhb hE hν, kirchhoffPlateTensor3DNormalized_def]

theorem inner_applyMatrix_kirchhoffPlateTensorSqrt3DNormalized_eq {h_b E ν ρ_w : ℝ}
    (hhb : 0 ≤ h_b) (hE : 0 ≤ E) (hν : |ν| < 1) (hρ : 0 ≤ ρ_w)
    (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    ⟪applyMatrix (kirchhoffPlateTensorSqrt3DNormalized h_b E ν ρ_w) A,
      applyMatrix (kirchhoffPlateTensorSqrt3DNormalized h_b E ν ρ_w) B⟫_ℝ =
      ⟪applyMatrix (kirchhoffPlateTensor3DNormalized h_b E ν ρ_w) A, B⟫_ℝ := by
  have hmaj : HasMajorSymm (kirchhoffPlateTensorSqrt3DNormalized h_b E ν ρ_w) :=
    hasMajorSymm_smul _ (hasMajorSymm_kirchhoffPlateTensorSqrt3D h_b E ν)
  rw [frobenius_inner_applyMatrix_of_hasMajorSymm hmaj, ← applyMatrix_tensorComp,
    tensorComp_kirchhoffPlateTensorSqrt3DNormalized_self hhb hE hν hρ]

end SquareRootTensor

/-! ### 4. Concrete Physical Witness and Sharpness Counterexamples -/

section Witnesses

/-- Concrete floating-ice plate parameter witness (`h_b = 2`, `E = 1.19e10`, `ν = 0.13`):
strict positivity of flexural rigidity. -/
theorem kirchhoffPlate_ice_witness_rigidity_pos : 0 < plateFlexuralRigidity 2 1.19e10 0.13 :=
  plateFlexuralRigidity_pos (by norm_num) (by norm_num) (by norm_num)

/-- Concrete floating-ice plate witness (`h_b = 2`, `E = 1.19e10`, `ν = 0.13`, `ρ_w = 1000`):
strict positive definiteness of both `kirchhoffPlateTensor3D` and `kirchhoffPlateTensor3DNormalized`
on every nonzero symmetric in-plane matrix (and explicitly on `diag(1, 0, 0)`). -/
theorem kirchhoffPlate_ice_witness_pos {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hAsymm : A.IsSymm) (hA2 : ∀ i : Fin 3, A i 2 = 0) (hAne : A ≠ 0) :
    0 < quadContract (kirchhoffPlateTensor3D 2 1.19e10 0.13) (outerProd A A) ∧
      0 < quadContract (kirchhoffPlateTensor3DNormalized 2 1.19e10 0.13 1000) (outerProd A A) :=
  ⟨quadContract_kirchhoffPlateTensor3D_pos (by norm_num) (by norm_num) (by norm_num)
      hAsymm hA2 hAne,
    quadContract_kirchhoffPlateTensor3DNormalized_pos (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hAsymm hA2 hAne⟩

/-- Concrete nonzero symmetric in-plane matrix witness `diag(1, 0, 0)` for the floating-ice
parameters `(2, 1.19e10, 0.13, 1000)`. -/
theorem kirchhoffPlate_ice_witness_diag0 :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 0, 0]
    A.IsSymm ∧ (∀ i : Fin 3, A i 2 = 0) ∧ A ≠ 0 ∧
      0 < quadContract (kirchhoffPlateTensor3D 2 1.19e10 0.13) (outerProd A A) := by
  intro A
  have hsymm : A.IsSymm := Matrix.isSymm_diagonal _
  have hA2 : ∀ i : Fin 3, A i 2 = 0 := fun i ↦ by fin_cases i <;> simp [A]
  have hne : A ≠ 0 := fun h0 ↦ by simpa [A] using congrFun (congrFun h0 0) 0
  exact ⟨hsymm, hA2, hne, (kirchhoffPlate_ice_witness_pos hsymm hA2 hne).1⟩

/-- Concrete floating-ice plate witness (`h_b = 2`, `E = 1.19e10`, `ν = 0.13`, `ρ_w = 1000`):
exact square-root tensor composition identities `C^{1/2} : C^{1/2} = C` and
`C_ρ^{1/2} : C_ρ^{1/2} = C_ρ`. -/
theorem kirchhoffPlate_ice_witness_sqrt :
    tensorComp (kirchhoffPlateTensorSqrt3D 2 1.19e10 0.13)
        (kirchhoffPlateTensorSqrt3D 2 1.19e10 0.13) = kirchhoffPlateTensor3D 2 1.19e10 0.13 ∧
      tensorComp (kirchhoffPlateTensorSqrt3DNormalized 2 1.19e10 0.13 1000)
          (kirchhoffPlateTensorSqrt3DNormalized 2 1.19e10 0.13 1000) =
        kirchhoffPlateTensor3DNormalized 2 1.19e10 0.13 1000 :=
  ⟨tensorComp_kirchhoffPlateTensorSqrt3D_self (by norm_num) (by norm_num) (by norm_num),
    tensorComp_kirchhoffPlateTensorSqrt3DNormalized_self (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)⟩

/-- Sharpness witness (a): the off-plane symmetric rank-one matrix `e_2 ⊗ e_2 = diag(0, 0, 1)` is
nonzero and symmetric yet lies in the kernel of `kirchhoffPlateTensor3D h_b E ν` for all
parameters `(h_b, E, ν)`. -/
theorem kirchhoffPlate_offPlane_kernel (h_b E ν : ℝ) :
    let e22 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![0, 0, 1]
    e22.IsSymm ∧ e22 ≠ 0 ∧
      applyMatrix (kirchhoffPlateTensor3D h_b E ν) e22 = 0 ∧
      quadContract (kirchhoffPlateTensor3D h_b E ν) (outerProd e22 e22) = 0 := by
  intro e22
  have happ : applyMatrix (kirchhoffPlateTensor3D h_b E ν) e22 = 0 := by
    ext i j; simp only [applyMatrix_apply, Matrix.zero_apply, e22, Matrix.diagonal_apply]
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three]
  refine ⟨Matrix.isSymm_diagonal _, fun h0 ↦ ?_, happ, ?_⟩
  · have h22 : e22 2 2 = (0 : Matrix (Fin 3) (Fin 3) ℝ) 2 2 := congrFun (congrFun h0 2) 2
    simp [e22] at h22
  · rw [quadContract_outerProd_right, happ, inner_zero_right]

/-- Sharpness witness (b): at `ν = 1 / 2`, the symmetric in-plane matrix `A = diag(1, 1, 0)`
achieves `C :: (A ⊗ A) = (3 / 2) * D * ‖A‖ ^ 2`, saturating the `(1 + |ν|)` Rayleigh upper bound. -/
theorem kirchhoffPlate_trace_bound_sharp_half (h_b E : ℝ) :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 1, 0]
    A.IsSymm ∧ (∀ i : Fin 3, A i 2 = 0) ∧ ‖A‖ ^ 2 = 2 ∧
      quadContract (kirchhoffPlateTensor3D h_b E (1 / 2)) (outerProd A A) =
        (3 / 2) * plateFlexuralRigidity h_b E (1 / 2) * ‖A‖ ^ 2 := by
  intro A
  have hnorm : ‖A‖ ^ 2 = 2 := by rw [frobenius_norm_sq_fin3]; simp [A]; norm_num
  refine ⟨Matrix.isSymm_diagonal _, fun i ↦ by fin_cases i <;> simp [A], hnorm, ?_⟩
  rw [quadContract_kirchhoffPlateTensor3D (by norm_num), hnorm]
  simp [A]; ring

/-- Strict separation at `ν = 1 / 2`: for `0 < h_b` and `0 < E`, `A = diag(1, 1, 0)` satisfies
`D * ‖A‖ ^ 2 < C :: (A ⊗ A)`, proving the `(1 + |ν|)` factor in the Rayleigh trace upper bound
cannot be dropped when `ν ≠ 0`. -/
theorem kirchhoffPlate_trace_bound_strict_half {h_b E : ℝ} (hhb : 0 < h_b) (hE : 0 < E) :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 1, 0]
    plateFlexuralRigidity h_b E (1 / 2) * ‖A‖ ^ 2 <
      quadContract (kirchhoffPlateTensor3D h_b E (1 / 2)) (outerProd A A) := by
  intro A
  rcases kirchhoffPlate_trace_bound_sharp_half h_b E with ⟨_, _, hnorm, hquad⟩
  have hD : 0 < plateFlexuralRigidity h_b E (1 / 2) :=
    plateFlexuralRigidity_pos hhb hE (by norm_num)
  change quadContract (kirchhoffPlateTensor3D h_b E (1 / 2)) (outerProd A A) =
    (3 / 2) * plateFlexuralRigidity h_b E (1 / 2) * ‖A‖ ^ 2 at hquad
  change ‖A‖ ^ 2 = 2 at hnorm
  rw [hquad, hnorm]; linarith

end Witnesses

end Elasticity
