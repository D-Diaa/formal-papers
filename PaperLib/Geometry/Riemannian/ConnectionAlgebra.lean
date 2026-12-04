module

public import Mathlib.Algebra.LieRinehartAlgebra.Defs
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Positivity

/-!
# Algebraic Identities for Affine Connections and Berger Spheres

This module develops reusable algebraic results for affine connections, torsion tensors, affine
vector fields, and left-invariant Berger sphere metrics following P. Petersen, *Riemannian
Geometry* (3rd ed., Springer GTM 171, 2016), Chapters 2–4:

- **Torsion as a `(1, 2)`-tensor**: for any affine connection `nabla` on the Lie–Rinehart algebra
  of `R`-derivations `Derivation R A A` (satisfying `A`-linearity in the first slot and the Leibniz
  rule in the second), its torsion `Derivation.connectionTorsion nabla X Y = nabla X Y - nabla Y X -
  ⁅X, Y⁆` is skew-symmetric and `A`-bilinear (`Derivation.connectionTorsionBilin`,
  `Derivation.affine_connection_torsion_is_tensor`).
- **Second covariant derivative of an affine vector field**: for any torsion-free `R`-bilinear
  connection `nabla` on a Lie algebra `L`, an affine vector field `X` (`L_X ∇ = 0`) satisfies
  `∇²_{U, V} X = -R(X, U) V` (`LieAlgebra.affine_vector_field_second_covariant_deriv`).
- **Berger spheres `(S³, g_ε)`**: on the Lie algebra `𝔰𝔲(2) ≃ ℝ³` with bracket
  `Riemannian.bergerBracket` and scaled metric `Riemannian.bergerMetric ε`, we compute the unique
  left-invariant Levi–Civita connection `Riemannian.bergerLeviCivita ε`
  (`eq_bergerLeviCivita_of_koszul`), its Riemann curvature `Riemannian.bergerCurvature ε`, and
  covariant derivative `Riemannian.bergerCovDerivCurvature ε`, and prove the sharp classification
  `Riemannian.berger_sphere_parallel_curvature_iff`: for `ε > 0`, `∇R = 0` holds if and only if
  `ε = 1` (the round unit 3-sphere). In particular, every squashed or stretched Berger sphere
  (`ε > 0`, `ε ≠ 1`) fails to be locally symmetric
  (`Riemannian.berger_sphere_not_parallel_curvature`).

## Main declarations

- `Derivation.connectionTorsion`, `Derivation.connectionTorsion_def`,
  `Derivation.connectionTorsion_skew`, `Derivation.connectionTorsionBilin`,
  `Derivation.affine_connection_torsion_is_tensor`
- `LieAlgebra.affine_vector_field_second_covariant_deriv`
- `Riemannian.bergerBracket`, `Riemannian.bergerMetric`, `Riemannian.bergerLeviCivita`,
  `Riemannian.bergerCurvature`, `Riemannian.bergerCovDerivCurvature`
- `Riemannian.bergerLeviCivita_koszul`, `Riemannian.eq_bergerLeviCivita_of_koszul`,
  `Riemannian.berger_sphere_parallel_curvature_iff`,
  `Riemannian.berger_sphere_not_parallel_curvature`
-/

@[expose] public section

/-! ### Torsion tensor of an affine connection on derivations -/

namespace Derivation

/-- The torsion `T(X, Y) = ∇_X Y - ∇_Y X - [X, Y]` of an affine connection `nabla` on the
Lie–Rinehart module `Derivation R A A` of `R`-derivations of a commutative `R`-algebra `A`. -/
def connectionTorsion {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (nabla : Derivation R A A → Derivation R A A → Derivation R A A)
    (X Y : Derivation R A A) : Derivation R A A :=
  nabla X Y - nabla Y X - ⁅X, Y⁆

/-- Definitional unfolding of `Derivation.connectionTorsion`. -/
theorem connectionTorsion_def {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (nabla : Derivation R A A → Derivation R A A → Derivation R A A)
    (X Y : Derivation R A A) :
    connectionTorsion nabla X Y = nabla X Y - nabla Y X - ⁅X, Y⁆ := rfl

/-- The torsion of any affine connection vanishes on the diagonal. -/
@[simp, grind =]
theorem connectionTorsion_self {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (nabla : Derivation R A A → Derivation R A A → Derivation R A A)
    (X : Derivation R A A) :
    connectionTorsion nabla X X = 0 := by
  simp [connectionTorsion_def]

/-- The torsion of any affine connection is skew-symmetric: `T(X, Y) = -T(Y, X)`. -/
theorem connectionTorsion_skew {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (nabla : Derivation R A A → Derivation R A A → Derivation R A A)
    (X Y : Derivation R A A) :
    connectionTorsion nabla X Y = -connectionTorsion nabla Y X := by
  ext g
  simp only [connectionTorsion_def, neg_apply, sub_apply, Derivation.commutator_apply]
  ring

/-- The torsion `T(X, Y) = ∇_X Y - ∇_Y X - [X, Y]` of an affine connection on `Derivation R A A`
is `A`-bilinear, i.e., defines a `(1, 2)`-tensor over `A` (Petersen). -/
theorem affine_connection_torsion_is_tensor
    (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
    (nabla : Derivation R A A → Derivation R A A → Derivation R A A)
    (h_add_left : ∀ X₁ X₂ Y, nabla (X₁ + X₂) Y = nabla X₁ Y + nabla X₂ Y)
    (h_smul_left : ∀ (f : A) X Y, nabla (f • X) Y = f • nabla X Y)
    (h_add_right : ∀ X Y₁ Y₂, nabla X (Y₁ + Y₂) = nabla X Y₁ + nabla X Y₂)
    (h_leibniz : ∀ (f : A) X Y, nabla X (f • Y) = (X f) • Y + f • nabla X Y) :
    (∀ X₁ X₂ Y, connectionTorsion nabla (X₁ + X₂) Y =
      connectionTorsion nabla X₁ Y + connectionTorsion nabla X₂ Y) ∧
    (∀ (f : A) X Y, connectionTorsion nabla (f • X) Y = f • connectionTorsion nabla X Y) ∧
    (∀ X Y₁ Y₂, connectionTorsion nabla X (Y₁ + Y₂) =
      connectionTorsion nabla X Y₁ + connectionTorsion nabla X Y₂) ∧
    (∀ (f : A) X Y, connectionTorsion nabla X (f • Y) = f • connectionTorsion nabla X Y) := by
  have h_lie_smul_left : ∀ (f : A) (X Y : Derivation R A A),
      ⁅f • X, Y⁆ = f • ⁅X, Y⁆ - (Y f) • X := fun f X Y ↦ by
    ext g
    simp only [Derivation.commutator_apply, smul_apply, smul_eq_mul,
      Derivation.leibniz, sub_apply]
    ring
  have h_lie_smul_right : ∀ (f : A) (X Y : Derivation R A A),
      ⁅X, f • Y⁆ = f • ⁅X, Y⁆ + (X f) • Y := fun f X Y ↦ by
    ext g
    simp only [Derivation.commutator_apply, smul_apply, smul_eq_mul,
      Derivation.leibniz, add_apply]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X₁ X₂ Y
    rw [connectionTorsion_def, connectionTorsion_def, connectionTorsion_def,
      h_add_left, h_add_right, add_lie]
    abel
  · intro f X Y
    rw [connectionTorsion_def, connectionTorsion_def, h_smul_left, h_leibniz, h_lie_smul_left]
    ext g
    simp only [sub_apply, smul_apply, add_apply, smul_eq_mul]
    ring
  · intro X Y₁ Y₂
    rw [connectionTorsion_def, connectionTorsion_def, connectionTorsion_def,
      h_add_right, h_add_left, lie_add]
    abel
  · intro f X Y
    rw [connectionTorsion_def, connectionTorsion_def, h_leibniz, h_smul_left, h_lie_smul_right]
    ext g
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]
    ring

/-- The torsion of an affine connection packaged as an `A`-bilinear `(1, 2)`-tensor
`Derivation R A A →ₗ[A] Derivation R A A →ₗ[A] Derivation R A A`. -/
def connectionTorsionBilin
    {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (nabla : Derivation R A A → Derivation R A A → Derivation R A A)
    (h_add_left : ∀ X₁ X₂ Y, nabla (X₁ + X₂) Y = nabla X₁ Y + nabla X₂ Y)
    (h_smul_left : ∀ (f : A) X Y, nabla (f • X) Y = f • nabla X Y)
    (h_add_right : ∀ X Y₁ Y₂, nabla X (Y₁ + Y₂) = nabla X Y₁ + nabla X Y₂)
    (h_leibniz : ∀ (f : A) X Y, nabla X (f • Y) = (X f) • Y + f • nabla X Y) :
    Derivation R A A →ₗ[A] Derivation R A A →ₗ[A] Derivation R A A :=
  let h := affine_connection_torsion_is_tensor R A nabla h_add_left h_smul_left h_add_right
    h_leibniz
  LinearMap.mk₂ A (connectionTorsion nabla) h.1 h.2.1 h.2.2.1 h.2.2.2

/-- Evaluation of `Derivation.connectionTorsionBilin`. -/
@[simp, grind =]
theorem connectionTorsionBilin_apply
    {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (nabla : Derivation R A A → Derivation R A A → Derivation R A A)
    (h_add_left : ∀ X₁ X₂ Y, nabla (X₁ + X₂) Y = nabla X₁ Y + nabla X₂ Y)
    (h_smul_left : ∀ (f : A) X Y, nabla (f • X) Y = f • nabla X Y)
    (h_add_right : ∀ X Y₁ Y₂, nabla X (Y₁ + Y₂) = nabla X Y₁ + nabla X Y₂)
    (h_leibniz : ∀ (f : A) X Y, nabla X (f • Y) = (X f) • Y + f • nabla X Y)
    (X Y : Derivation R A A) :
    connectionTorsionBilin nabla h_add_left h_smul_left h_add_right h_leibniz X Y =
      connectionTorsion nabla X Y := rfl

end Derivation

/-! ### Second covariant derivative of an affine vector field -/

namespace LieAlgebra

/-- For a torsion-free `R`-bilinear connection `nabla` on a Lie algebra `L`, any affine vector field
`X` (satisfying `L_X ∇ = 0`, i.e., `[X, ∇_U V] - ∇_{[X, U]} V - ∇_U [X, V] = 0`) satisfies the
second covariant derivative identity `∇²_{U, V} X = -R(X, U) V` (Petersen). -/
theorem affine_vector_field_second_covariant_deriv
    {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (nabla : L →ₗ[R] L →ₗ[R] L)
    (h_torsion : ∀ U V : L, nabla U V - nabla V U = ⁅U, V⁆)
    (X : L)
    (h_affine : ∀ U V : L, ⁅X, nabla U V⁆ - nabla ⁅X, U⁆ V - nabla U ⁅X, V⁆ = 0)
    (U V : L) :
    nabla U (nabla V X) - nabla (nabla U V) X =
      -(nabla X (nabla U V) - nabla U (nabla X V) - nabla ⁅X, U⁆ V) := by
  have h : (nabla X (nabla U V) - nabla (nabla U V) X) - nabla ⁅X, U⁆ V -
      (nabla U (nabla X V) - nabla U (nabla V X)) = 0 := by
    have h1 := h_affine U V
    rw [← h_torsion X (nabla U V), ← h_torsion X V, map_sub] at h1
    exact h1
  calc nabla U (nabla V X) - nabla (nabla U V) X
      = ((nabla X (nabla U V) - nabla (nabla U V) X) - nabla ⁅X, U⁆ V -
          (nabla U (nabla X V) - nabla U (nabla V X))) -
          (nabla X (nabla U V) - nabla U (nabla X V) - nabla ⁅X, U⁆ V) := by abel
    _ = 0 - (nabla X (nabla U V) - nabla U (nabla X V) - nabla ⁅X, U⁆ V) := by rw [h]
    _ = -(nabla X (nabla U V) - nabla U (nabla X V) - nabla ⁅X, U⁆ V) := by abel

end LieAlgebra

/-! ### Berger spheres `(S³, g_ε)` and parallel curvature classification -/

namespace Riemannian

/-- The left-invariant Lie bracket on `𝔰𝔲(2) ≃ ℝ³` in the standard Hopf frame `(X₁, X₂, X₃)`
satisfying `[X₁, X₂] = 2 X₃`, `[X₂, X₃] = 2 X₁`, `[X₃, X₁] = 2 X₂`. -/
def bergerBracket (X Y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![2 * (X 1 * Y 2 - X 2 * Y 1),
    2 * (X 2 * Y 0 - X 0 * Y 2),
    2 * (X 0 * Y 1 - X 1 * Y 0)]

/-- Definitional unfolding of `Riemannian.bergerBracket`. -/
theorem bergerBracket_def (X Y : Fin 3 → ℝ) :
    bergerBracket X Y =
      ![2 * (X 1 * Y 2 - X 2 * Y 1),
        2 * (X 2 * Y 0 - X 0 * Y 2),
        2 * (X 0 * Y 1 - X 1 * Y 0)] := rfl

/-- The Lie bracket on `𝔰𝔲(2)` vanishes on identical vectors. -/
@[simp, grind =]
theorem bergerBracket_self (X : Fin 3 → ℝ) : bergerBracket X X = 0 := by
  ext i
  fin_cases i <;> simp [bergerBracket] <;> ring

/-- The left-invariant Berger metric `g_ε` on `S³` scaled by `ε²` along the Hopf fiber `X₃`. -/
def bergerMetric (ε : ℝ) (X Y : Fin 3 → ℝ) : ℝ :=
  X 0 * Y 0 + X 1 * Y 1 + ε ^ 2 * X 2 * Y 2

/-- Definitional unfolding of `Riemannian.bergerMetric`. -/
theorem bergerMetric_def (ε : ℝ) (X Y : Fin 3 → ℝ) :
    bergerMetric ε X Y = X 0 * Y 0 + X 1 * Y 1 + ε ^ 2 * X 2 * Y 2 := rfl

/-- The Berger metric vanishes when its first argument is zero. -/
@[simp, grind =]
theorem bergerMetric_zero_left (ε : ℝ) (Y : Fin 3 → ℝ) : bergerMetric ε 0 Y = 0 := by
  simp [bergerMetric]

/-- The Berger metric vanishes when its second argument is zero. -/
@[simp, grind =]
theorem bergerMetric_zero_right (ε : ℝ) (X : Fin 3 → ℝ) : bergerMetric ε X 0 = 0 := by
  simp [bergerMetric]

/-- The explicit left-invariant Levi–Civita connection `∇^ε` of the Berger metric `g_ε` on `S³`. -/
def bergerLeviCivita (ε : ℝ) (X Y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![ε ^ 2 * X 1 * Y 2 + (ε ^ 2 - 2) * X 2 * Y 1,
    (2 - ε ^ 2) * X 2 * Y 0 - ε ^ 2 * X 0 * Y 2,
    X 0 * Y 1 - X 1 * Y 0]

/-- Definitional unfolding of `Riemannian.bergerLeviCivita`. -/
theorem bergerLeviCivita_def (ε : ℝ) (X Y : Fin 3 → ℝ) :
    bergerLeviCivita ε X Y =
      ![ε ^ 2 * X 1 * Y 2 + (ε ^ 2 - 2) * X 2 * Y 1,
        (2 - ε ^ 2) * X 2 * Y 0 - ε ^ 2 * X 0 * Y 2,
        X 0 * Y 1 - X 1 * Y 0] := rfl

/-- The Riemann curvature tensor `R(X, Y) Z = ∇_X ∇_Y Z - ∇_Y ∇_X Z - ∇_{[X, Y]} Z` of the Berger
sphere `(S³, g_ε)`. -/
def bergerCurvature (ε : ℝ) (X Y Z : Fin 3 → ℝ) : Fin 3 → ℝ :=
  bergerLeviCivita ε X (bergerLeviCivita ε Y Z) -
    bergerLeviCivita ε Y (bergerLeviCivita ε X Z) -
    bergerLeviCivita ε (bergerBracket X Y) Z

/-- Definitional unfolding of `Riemannian.bergerCurvature`. -/
theorem bergerCurvature_def (ε : ℝ) (X Y Z : Fin 3 → ℝ) :
    bergerCurvature ε X Y Z =
      bergerLeviCivita ε X (bergerLeviCivita ε Y Z) -
        bergerLeviCivita ε Y (bergerLeviCivita ε X Z) -
        bergerLeviCivita ε (bergerBracket X Y) Z := rfl

/-- The covariant derivative `(∇_W R)(X, Y) Z` of the Riemann curvature tensor of the Berger sphere
`(S³, g_ε)`. -/
def bergerCovDerivCurvature (ε : ℝ) (W X Y Z : Fin 3 → ℝ) : Fin 3 → ℝ :=
  bergerLeviCivita ε W (bergerCurvature ε X Y Z) -
    bergerCurvature ε (bergerLeviCivita ε W X) Y Z -
    bergerCurvature ε X (bergerLeviCivita ε W Y) Z -
    bergerCurvature ε X Y (bergerLeviCivita ε W Z)

/-- Definitional unfolding of `Riemannian.bergerCovDerivCurvature`. -/
theorem bergerCovDerivCurvature_def (ε : ℝ) (W X Y Z : Fin 3 → ℝ) :
    bergerCovDerivCurvature ε W X Y Z =
      bergerLeviCivita ε W (bergerCurvature ε X Y Z) -
        bergerCurvature ε (bergerLeviCivita ε W X) Y Z -
        bergerCurvature ε X (bergerLeviCivita ε W Y) Z -
        bergerCurvature ε X Y (bergerLeviCivita ε W Z) := rfl

/-- `Riemannian.bergerLeviCivita ε` satisfies the left-invariant Koszul formula for `g_ε`. -/
theorem bergerLeviCivita_koszul (ε : ℝ) (X Y Z : Fin 3 → ℝ) :
    2 * bergerMetric ε (bergerLeviCivita ε X Y) Z =
      bergerMetric ε (bergerBracket X Y) Z -
      bergerMetric ε (bergerBracket Y Z) X +
      bergerMetric ε (bergerBracket Z X) Y := by
  simp only [bergerMetric, bergerLeviCivita, bergerBracket, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- For `ε ≠ 0`, any left-invariant connection satisfying the Koszul formula for `g_ε` equals
`Riemannian.bergerLeviCivita ε`. -/
theorem eq_bergerLeviCivita_of_koszul {ε : ℝ} (hε : ε ≠ 0)
    (nabla : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (h_koszul : ∀ X Y Z : Fin 3 → ℝ,
      2 * bergerMetric ε (nabla X Y) Z =
        bergerMetric ε (bergerBracket X Y) Z -
        bergerMetric ε (bergerBracket Y Z) X +
        bergerMetric ε (bergerBracket Z X) Y)
    (X Y : Fin 3 → ℝ) :
    nabla X Y = bergerLeviCivita ε X Y := by
  ext i
  fin_cases i
  · have h0 := h_koszul X Y ![1, 0, 0]
    simp [bergerMetric, bergerBracket, bergerLeviCivita] at h0 ⊢
    linarith
  · have h1 := h_koszul X Y ![0, 1, 0]
    simp [bergerMetric, bergerBracket, bergerLeviCivita] at h1 ⊢
    linarith
  · have h2 := h_koszul X Y ![0, 0, 1]
    simp only [bergerMetric, bergerBracket, bergerLeviCivita, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, mul_zero, zero_mul, add_zero, zero_add, sub_zero,
      mul_one, one_mul, Fin.reduceFinMk, Fin.isValue] at h2 ⊢
    have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε
    have hmul : ε ^ 2 * (nabla X Y 2 - (X 0 * Y 1 - X 1 * Y 0)) = 0 := by linarith
    have hsub : nabla X Y 2 - (X 0 * Y 1 - X 1 * Y 0) = 0 :=
      (mul_eq_zero.mp hmul).resolve_left hε2
    linarith

/-- Sharp classification of locally symmetric Berger spheres (Petersen): for `ε > 0`, the Berger
sphere `(S³, g_ε)` has parallel curvature tensor (`∇R = 0`) if and only if `ε = 1` (the round
3-sphere). -/
theorem berger_sphere_parallel_curvature_iff {ε : ℝ} (hε_pos : 0 < ε) :
    (∀ W X Y Z : Fin 3 → ℝ, bergerCovDerivCurvature ε W X Y Z = 0) ↔ ε = 1 := by
  constructor
  · intro h_par
    have h_eval : bergerCovDerivCurvature ε ![1, 0, 0] ![1, 0, 0] ![0, 1, 0] ![0, 0, 1] 0 =
        4 * ε ^ 2 * (1 - ε ^ 2) := by
      simp only [bergerCovDerivCurvature, bergerCurvature, bergerLeviCivita, bergerBracket,
        Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    have h_zero : bergerCovDerivCurvature ε ![1, 0, 0] ![1, 0, 0] ![0, 1, 0] ![0, 0, 1] 0 = 0 := by
      rw [h_par ![1, 0, 0] ![1, 0, 0] ![0, 1, 0] ![0, 0, 1], Pi.zero_apply]
    have h_eq : 4 * ε ^ 2 * (1 - ε ^ 2) = 0 := h_eval.symm.trans h_zero
    have hε2 : 0 < ε ^ 2 := by positivity
    have h_diff : (1 - ε) * (1 + ε) = 0 := by nlinarith
    rcases mul_eq_zero.mp h_diff with h1 | h2
    · linarith
    · linarith
  · rintro rfl W X Y Z
    ext i
    fin_cases i <;>
      simp [bergerCovDerivCurvature, bergerCurvature, bergerLeviCivita, bergerBracket] <;>
      ring

/-- For `ε > 0` with `ε ≠ 1`, the Berger sphere `(S³, g_ε)` does not have parallel curvature tensor
with respect to its Levi–Civita connection determined by the Koszul formula (Petersen). -/
theorem berger_sphere_not_parallel_curvature
    (ε : ℝ) (hε_pos : 0 < ε) (hε_ne : ε ≠ 1)
    (nabla : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (h_koszul : ∀ X Y Z : Fin 3 → ℝ,
      2 * bergerMetric ε (nabla X Y) Z =
        bergerMetric ε (bergerBracket X Y) Z -
        bergerMetric ε (bergerBracket Y Z) X +
        bergerMetric ε (bergerBracket Z X) Y) :
    let R : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun X Y Z ↦
      nabla X (nabla Y Z) - nabla Y (nabla X Z) - nabla (bergerBracket X Y) Z
    let nablaR : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
      fun W X Y Z ↦
        nabla W (R X Y Z) - R (nabla W X) Y Z - R X (nabla W Y) Z - R X Y (nabla W Z)
    ¬∀ W X Y Z : Fin 3 → ℝ, nablaR W X Y Z = 0 := by
  intro R nablaR h_par
  have hnabla : nabla = bergerLeviCivita ε :=
    funext fun X ↦ funext fun Y ↦ eq_bergerLeviCivita_of_koszul hε_pos.ne' nabla h_koszul X Y
  have hpar' : ∀ W X Y Z : Fin 3 → ℝ, bergerCovDerivCurvature ε W X Y Z = 0 := by
    intro W X Y Z
    have h := h_par W X Y Z
    simpa only [nablaR, R, hnabla, bergerCovDerivCurvature, bergerCurvature] using h
  exact hε_ne ((berger_sphere_parallel_curvature_iff hε_pos).mp hpar')

end Riemannian
