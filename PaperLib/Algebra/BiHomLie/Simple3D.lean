module

public import PaperLib.Algebra.BiHomLie.Nijenhuis
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import PaperLib.Algebra.BiHomLie.Sl2Automorphisms

/-!
# Classification of Three-Dimensional Simple Multiplicative BiHom-Lie Algebras

This module develops the explicit four-family classification of regular three-dimensional simple
multiplicative BiHom-Lie algebras over an algebraically closed field of characteristic zero,
together with pairwise isomorphism invariants and Nijenhuis classification.

## Main declarations

- `PaperLib.BiHomAlgebra.mkFin3Bracket`: coordinatewise bilinear bracket constructor on
  `Fin 3 → K`.
- `PaperLib.BiHomAlgebra.simple3DL1`, `PaperLib.BiHomAlgebra.simple3DL2`,
  `PaperLib.BiHomAlgebra.simple3DL3`, `PaperLib.BiHomAlgebra.simple3DL4`: the four explicit
  `3`-dimensional multiplicative BiHom-Lie families on `Fin 3 → K`, proved regular and simple
  whenever `(2 : K) ≠ 0` (and `a, b ≠ 0` for `L₁`).
- `PaperLib.BiHomAlgebra.exists_bihomAlgebraEquiv_simple3D`: classification showing every regular
  simple `3`-dimensional multiplicative BiHom-Lie algebra over an algebraically closed field of
  characteristic zero is isomorphic to one of `simple3DL1 a b`, `simple3DL2`, `simple3DL3 a`, or
  `simple3DL4`.
- `PaperLib.BiHomAlgebra.fixedSubmodule_simple3DL1_eq_top`,
  `PaperLib.BiHomAlgebra.fixedSubmodule_simple3DL1_eq_span`,
  `PaperLib.BiHomAlgebra.fixedSubmodule_simple3DL2`,
  `PaperLib.BiHomAlgebra.fixedSubmodule_simple3DL3`,
  `PaperLib.BiHomAlgebra.fixedSubmodule_simple3DL4`,
  `PaperLib.BiHomAlgebra.not_isomorphic_simple3DL1_simple3DL2`,
  `PaperLib.BiHomAlgebra.not_isomorphic_simple3DL1_simple3DL3`,
  `PaperLib.BiHomAlgebra.not_isomorphic_simple3DL1_simple3DL4`,
  `PaperLib.BiHomAlgebra.not_isomorphic_simple3DL2_simple3DL3`,
  `PaperLib.BiHomAlgebra.not_isomorphic_simple3DL2_simple3DL4`,
  `PaperLib.BiHomAlgebra.not_isomorphic_simple3DL3_simple3DL4`,
  `PaperLib.BiHomAlgebra.simple3DL1_equiv_iff`,
  `PaperLib.BiHomAlgebra.simple3DL3_equiv_iff`: fixed-point subspaces, pairwise family separation,
  and parameter isomorphism invariants.
- `PaperLib.BiHomAlgebra.simple3DL4_isNijenhuis_iff`: every Nijenhuis operator on `simple3DL4` is
  scalar whenever `(2 : K) ≠ 0`.
-/

@[expose] public section

namespace PaperLib.BiHomAlgebra

section ConjHelpers

open LieAlgebra.SpecialLinear

private lemma gl_inv_mul_val {R : Type*} [CommRing R] (g : Matrix.GeneralLinearGroup (Fin 2) R) :
    g⁻¹.val * g.val = 1 := by
  rw [← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel, Matrix.GeneralLinearGroup.coe_one]

private lemma gl_mul_inv_val {R : Type*} [CommRing R] (g : Matrix.GeneralLinearGroup (Fin 2) R) :
    g.val * g⁻¹.val = 1 := by
  rw [← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel, Matrix.GeneralLinearGroup.coe_one]

private lemma slFinTwoAd_conj_apply {K : Type*} [Field K]
    (u g : Matrix.GeneralLinearGroup (Fin 2) K) (X : sl (Fin 2) K) :
    slFinTwoAd u (slFinTwoAd g X) = slFinTwoAd (u * g * u⁻¹) (slFinTwoAd u X) := by
  have hu : u * g = (u * g * u⁻¹) * u := by group
  rw [← LieEquiv.trans_apply, ← slFinTwoAd_mul, ← LieEquiv.trans_apply, ← slFinTwoAd_mul]
  exact congrArg (fun a ↦ slFinTwoAd a X) hu

private lemma slFinTwoAd_conj_comm {K : Type*} [Field K]
    (u g k : Matrix.GeneralLinearGroup (Fin 2) K)
    (hcomm : ∀ X : sl (Fin 2) K, slFinTwoAd g (slFinTwoAd k X) = slFinTwoAd k (slFinTwoAd g X))
    (X : sl (Fin 2) K) :
    slFinTwoAd (u * g * u⁻¹) (slFinTwoAd (u * k * u⁻¹) X) =
      slFinTwoAd (u * k * u⁻¹) (slFinTwoAd (u * g * u⁻¹) X) := by
  calc slFinTwoAd (u * g * u⁻¹) (slFinTwoAd (u * k * u⁻¹) X)
      = slFinTwoAd (u * g * u⁻¹)
          (slFinTwoAd (u * k * u⁻¹) (slFinTwoAd u ((slFinTwoAd u).symm X))) := by
          rw [LieEquiv.apply_symm_apply]
    _ = slFinTwoAd u (slFinTwoAd g (slFinTwoAd k ((slFinTwoAd u).symm X))) := by
          rw [← slFinTwoAd_conj_apply, ← slFinTwoAd_conj_apply]
    _ = slFinTwoAd u (slFinTwoAd k (slFinTwoAd g ((slFinTwoAd u).symm X))) := by rw [hcomm]
    _ = slFinTwoAd (u * k * u⁻¹) (slFinTwoAd (u * g * u⁻¹) X) := by
          rw [slFinTwoAd_conj_apply u k, slFinTwoAd_conj_apply u g, LieEquiv.apply_symm_apply]

private def yauTwistConjEquiv {K : Type*} [Field K]
    (u g k : Matrix.GeneralLinearGroup (Fin 2) K)
    (hcomm : ∀ X : sl (Fin 2) K, slFinTwoAd g (slFinTwoAd k X) = slFinTwoAd k (slFinTwoAd g X)) :
    BiHomAlgebraEquiv
      (yauTwistLie (slFinTwoAd g).toLieHom (slFinTwoAd k).toLieHom hcomm)
      (yauTwistLie (slFinTwoAd (u * g * u⁻¹)).toLieHom (slFinTwoAd (u * k * u⁻¹)).toLieHom
        (slFinTwoAd_conj_comm u g k hcomm)) where
  toLinearEquiv := (slFinTwoAd u).toLinearEquiv
  map_leftTwist' X := slFinTwoAd_conj_apply u g X
  map_rightTwist' X := slFinTwoAd_conj_apply u k X
  map_mul' X Y := by
    change slFinTwoAd u ⁅slFinTwoAd g X, slFinTwoAd k Y⁆ =
      ⁅slFinTwoAd (u * g * u⁻¹) (slFinTwoAd u X), slFinTwoAd (u * k * u⁻¹) (slFinTwoAd u Y)⁆
    rw [LieEquiv.map_lie, slFinTwoAd_conj_apply u g X, slFinTwoAd_conj_apply u k Y]

end ConjHelpers

section ExplicitFamilies

/-- Helper packaging coordinatewise bilinear brackets on `Fin 3 → K`. -/
def mkFin3Bracket {K : Type*} [CommRing K]
    (f : (Fin 3 → K) → (Fin 3 → K) → Fin 3 → K)
    (haddL : ∀ x₁ x₂ y, f (x₁ + x₂) y = f x₁ y + f x₂ y)
    (hsmulL : ∀ (c : K) x y, f (c • x) y = c • f x y)
    (haddR : ∀ x y₁ y₂, f x (y₁ + y₂) = f x y₁ + f x y₂)
    (hsmulR : ∀ (c : K) x y, f x (c • y) = c • f x y) :
    (Fin 3 → K) →ₗ[K] (Fin 3 → K) →ₗ[K] (Fin 3 → K) where
  toFun x := ⟨⟨f x, haddR x⟩, fun c y ↦ hsmulR c x y⟩
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ haddL x₁ x₂ y
  map_smul' c x := LinearMap.ext fun y ↦ hsmulL c x y

/-- Family `L₁(a, b)` of `3`-dimensional multiplicative BiHom-Lie algebras on `Fin 3 → K` with
twists `diag(1, a, a⁻¹)` and `diag(1, b, b⁻¹)`. -/
def simple3DL1 {K : Type*} [Field K] (a b : K) : BiHomAlgebra K (Fin 3 → K) where
  leftTwist := Matrix.toLin' (Matrix.diagonal ![1, a, a⁻¹])
  rightTwist := Matrix.toLin' (Matrix.diagonal ![1, b, b⁻¹])
  comm_twist' x := by
    ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  mul := mkFin3Bracket
    (fun x y ↦ ![x 1 * y 2 * (a * b⁻¹) - x 2 * y 1 * (b * a⁻¹),
      2 * b * x 0 * y 1 - 2 * a * x 1 * y 0,
      2 * a⁻¹ * x 2 * y 0 - 2 * b⁻¹ * x 0 * y 2])
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)

@[simp, grind =]
theorem simple3DL1_leftTwist {K : Type*} [Field K] (a b : K) (x : Fin 3 → K) :
    (simple3DL1 a b).leftTwist x = ![x 0, a * x 1, a⁻¹ * x 2] := by
  ext i; fin_cases i <;> simp [simple3DL1, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

@[simp, grind =]
theorem simple3DL1_rightTwist {K : Type*} [Field K] (a b : K) (x : Fin 3 → K) :
    (simple3DL1 a b).rightTwist x = ![x 0, b * x 1, b⁻¹ * x 2] := by
  ext i; fin_cases i <;> simp [simple3DL1, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

@[simp, grind =]
theorem simple3DL1_mul {K : Type*} [Field K] (a b : K) (x y : Fin 3 → K) :
    (simple3DL1 a b).mul x y =
      ![x 1 * y 2 * (a * b⁻¹) - x 2 * y 1 * (b * a⁻¹),
        2 * b * x 0 * y 1 - 2 * a * x 1 * y 0,
        2 * a⁻¹ * x 2 * y 0 - 2 * b⁻¹ * x 0 * y 2] := rfl

/-- Family `L₂` of `3`-dimensional multiplicative BiHom-Lie algebras on `Fin 3 → K` with
`α = id` and unipotent `β` (`Matrix.of ![![1, 1, 0], ![0, 1, 1], ![0, 0, 1]]`). -/
def simple3DL2 {K : Type*} [CommRing K] : BiHomAlgebra K (Fin 3 → K) where
  leftTwist := LinearMap.id
  rightTwist := Matrix.toLin' (Matrix.of ![![1, 1, 0], ![0, 1, 1], ![0, 0, 1]])
  comm_twist' _ := rfl
  mul := mkFin3Bracket
    (fun x y ↦
      ![2 * x 0 * y 1 + x 0 * y 2 - 2 * x 1 * y 0 - 2 * x 1 * y 1 + x 1 * y 2 +
          x 2 * y 0 - x 2 * y 2,
        2 * x 0 * y 2 + x 1 * y 2 - 2 * x 2 * y 0 - 3 * x 2 * y 1 - x 2 * y 2,
        2 * x 1 * y 2 - 2 * x 2 * y 1 - 2 * x 2 * y 2])
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)

@[simp, grind =]
theorem simple3DL2_leftTwist {K : Type*} [CommRing K] (x : Fin 3 → K) :
    (simple3DL2 (K := K)).leftTwist x = x := rfl

@[simp, grind =]
theorem simple3DL2_rightTwist {K : Type*} [CommRing K] (x : Fin 3 → K) :
    (simple3DL2 (K := K)).rightTwist x = ![x 0 + x 1, x 1 + x 2, x 2] := by
  ext i; fin_cases i <;> simp [simple3DL2, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

@[simp, grind =]
theorem simple3DL2_mul {K : Type*} [CommRing K] (x y : Fin 3 → K) :
    (simple3DL2 (K := K)).mul x y =
      ![2 * x 0 * y 1 + x 0 * y 2 - 2 * x 1 * y 0 - 2 * x 1 * y 1 + x 1 * y 2 +
          x 2 * y 0 - x 2 * y 2,
        2 * x 0 * y 2 + x 1 * y 2 - 2 * x 2 * y 0 - 3 * x 2 * y 1 - x 2 * y 2,
        2 * x 1 * y 2 - 2 * x 2 * y 1 - 2 * x 2 * y 2] := rfl

/-- Family `L₃(a)` of `3`-dimensional multiplicative BiHom-Lie algebras on `Fin 3 → K` with two
commuting unipotent twists `M(1)` and `M(a)`. -/
def simple3DL3 {K : Type*} [Field K] (a : K) : BiHomAlgebra K (Fin 3 → K) where
  leftTwist := Matrix.toLin' (Matrix.of ![![1, 1, 0], ![0, 1, 1], ![0, 0, 1]])
  rightTwist := Matrix.toLin' (Matrix.of ![![1, a, (a ^ 2 - a) / 2], ![0, 1, a], ![0, 0, 1]])
  comm_twist' x := by
    ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  mul := mkFin3Bracket
    (fun x y ↦
      ![2 * x 0 * y 1 + (2 * a - 1) * x 0 * y 2 - 2 * x 1 * y 0 + 2 * (1 - a) * x 1 * y 1 +
          (3 * a - a ^ 2) * x 1 * y 2 - x 2 * y 0 - (a + 1) * x 2 * y 1 +
          (1 - a) * (a + 2) / 2 * x 2 * y 2,
        2 * x 0 * y 2 + 3 * x 1 * y 2 - 2 * x 2 * y 0 - (1 + 2 * a) * x 2 * y 1 +
          (1 - a ^ 2) * x 2 * y 2,
        2 * x 1 * y 2 - 2 * x 2 * y 1 + 2 * (1 - a) * x 2 * y 2])
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)

@[simp, grind =]
theorem simple3DL3_leftTwist {K : Type*} [Field K] (a : K) (x : Fin 3 → K) :
    (simple3DL3 a).leftTwist x = ![x 0 + x 1, x 1 + x 2, x 2] := by
  ext i; fin_cases i <;> simp [simple3DL3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

@[simp, grind =]
theorem simple3DL3_rightTwist {K : Type*} [Field K] (a : K) (x : Fin 3 → K) :
    (simple3DL3 a).rightTwist x =
      ![x 0 + a * x 1 + (a ^ 2 - a) / 2 * x 2, x 1 + a * x 2, x 2] := by
  ext i; fin_cases i <;> simp [simple3DL3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

@[simp, grind =]
theorem simple3DL3_mul {K : Type*} [Field K] (a : K) (x y : Fin 3 → K) :
    (simple3DL3 a).mul x y =
      ![2 * x 0 * y 1 + (2 * a - 1) * x 0 * y 2 - 2 * x 1 * y 0 + 2 * (1 - a) * x 1 * y 1 +
          (3 * a - a ^ 2) * x 1 * y 2 - x 2 * y 0 - (a + 1) * x 2 * y 1 +
          (1 - a) * (a + 2) / 2 * x 2 * y 2,
        2 * x 0 * y 2 + 3 * x 1 * y 2 - 2 * x 2 * y 0 - (1 + 2 * a) * x 2 * y 1 +
          (1 - a ^ 2) * x 2 * y 2,
        2 * x 1 * y 2 - 2 * x 2 * y 1 + 2 * (1 - a) * x 2 * y 2] := rfl

/-- Family `L₄` of `3`-dimensional multiplicative BiHom-Lie algebras on `Fin 3 → K` with twists
`diag(1, -1, -1)` and `diag(-1, 1, -1)`. -/
def simple3DL4 {K : Type*} [CommRing K] : BiHomAlgebra K (Fin 3 → K) where
  leftTwist := Matrix.toLin' (Matrix.diagonal ![1, -1, -1])
  rightTwist := Matrix.toLin' (Matrix.diagonal ![-1, 1, -1])
  comm_twist' x := by
    ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  mul := mkFin3Bracket
    (fun x y ↦ ![-2 * (x 1 * y 2 + x 2 * y 1), -2 * (x 0 * y 2 + x 2 * y 0),
      2 * (x 0 * y 1 - x 1 * y 0)])
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)

@[simp, grind =]
theorem simple3DL4_leftTwist {K : Type*} [CommRing K] (x : Fin 3 → K) :
    (simple3DL4 (K := K)).leftTwist x = ![x 0, -x 1, -x 2] := by
  ext i; fin_cases i <;> simp [simple3DL4, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

@[simp, grind =]
theorem simple3DL4_rightTwist {K : Type*} [CommRing K] (x : Fin 3 → K) :
    (simple3DL4 (K := K)).rightTwist x = ![-x 0, x 1, -x 2] := by
  ext i; fin_cases i <;> simp [simple3DL4, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

@[simp, grind =]
theorem simple3DL4_mul {K : Type*} [CommRing K] (x y : Fin 3 → K) :
    (simple3DL4 (K := K)).mul x y =
      ![-2 * (x 1 * y 2 + x 2 * y 1), -2 * (x 0 * y 2 + x 2 * y 0),
        2 * (x 0 * y 1 - x 1 * y 0)] := rfl

section ExplicitEquivYauTwist

open LieAlgebra.SpecialLinear

private def mkGL2 {R : Type*} [CommRing R] (a₀₀ a₀₁ a₁₀ a₁₁ b₀₀ b₀₁ b₁₀ b₁₁ : R)
    (hl : Matrix.of ![![a₀₀, a₀₁], ![a₁₀, a₁₁]] * Matrix.of ![![b₀₀, b₀₁], ![b₁₀, b₁₁]] = 1)
    (hr : Matrix.of ![![b₀₀, b₀₁], ![b₁₀, b₁₁]] * Matrix.of ![![a₀₀, a₀₁], ![a₁₀, a₁₁]] = 1) :
    Matrix.GeneralLinearGroup (Fin 2) R :=
  ⟨Matrix.of ![![a₀₀, a₀₁], ![a₁₀, a₁₁]], Matrix.of ![![b₀₀, b₀₁], ![b₁₀, b₁₁]], hl, hr⟩

private lemma mat2_mul {R : Type*} [CommRing R] (a₀₀ a₀₁ a₁₀ a₁₁ b₀₀ b₀₁ b₁₀ b₁₁ : R) :
    Matrix.of ![![a₀₀, a₀₁], ![a₁₀, a₁₁]] * Matrix.of ![![b₀₀, b₀₁], ![b₁₀, b₁₁]] =
      Matrix.of ![![a₀₀ * b₀₀ + a₀₁ * b₁₀, a₀₀ * b₀₁ + a₀₁ * b₁₁],
        ![a₁₀ * b₀₀ + a₁₁ * b₁₀, a₁₀ * b₀₁ + a₁₁ * b₁₁]] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]

private lemma mat2_eq {R : Type*} {a₀₀ a₀₁ a₁₀ a₁₁ b₀₀ b₀₁ b₁₀ b₁₁ : R}
    (h00 : a₀₀ = b₀₀) (h01 : a₀₁ = b₀₁) (h10 : a₁₀ = b₁₀) (h11 : a₁₁ = b₁₁) :
    Matrix.of ![![a₀₀, a₀₁], ![a₁₀, a₁₁]] = Matrix.of ![![b₀₀, b₀₁], ![b₁₀, b₁₁]] := by
  subst h00 h01 h10 h11; rfl

private def diagGL {K : Type*} [Field K] (u : K) (hu : u ≠ 0) :
    Matrix.GeneralLinearGroup (Fin 2) K :=
  mkGL2 u 0 0 1 u⁻¹ 0 0 1
    (by rw [mat2_mul]; ext i j; fin_cases i <;> fin_cases j <;> simp [hu])
    (by rw [mat2_mul]; ext i j; fin_cases i <;> fin_cases j <;> simp [hu])

private lemma diagGL_val {K : Type*} [Field K] (u : K) (hu : u ≠ 0) :
    (diagGL u hu).val = Matrix.of ![![u, 0], ![0, 1]] := rfl

private def unipotentGL {R : Type*} [CommRing R] (t : R) :
    Matrix.GeneralLinearGroup (Fin 2) R :=
  mkGL2 1 t 0 1 1 (-t) 0 1
    (by rw [mat2_mul]; ext i j; fin_cases i <;> fin_cases j <;> simp)
    (by rw [mat2_mul]; ext i j; fin_cases i <;> fin_cases j <;> simp)

private lemma unipotentGL_val {R : Type*} [CommRing R] (t : R) :
    (unipotentGL t).val = Matrix.of ![![1, t], ![0, 1]] := rfl

private def swapGL {R : Type*} [CommRing R] : Matrix.GeneralLinearGroup (Fin 2) R :=
  mkGL2 0 1 1 0 0 1 1 0
    (by rw [mat2_mul]; ext i j; fin_cases i <;> fin_cases j <;> simp)
    (by rw [mat2_mul]; ext i j; fin_cases i <;> fin_cases j <;> simp)

private lemma swapGL_val {R : Type*} [CommRing R] :
    (swapGL (R := R)).val = Matrix.of ![![0, 1], ![1, 0]] := rfl

private lemma mat2_comm {R : Type*} [CommRing R] (a₀₀ a₀₁ a₁₀ a₁₁ b₀₀ b₀₁ b₁₀ b₁₁ : R) :
    Matrix.of ![![a₀₀, a₀₁], ![a₁₀, a₁₁]] * Matrix.of ![![b₀₀, b₀₁], ![b₁₀, b₁₁]] -
      Matrix.of ![![b₀₀, b₀₁], ![b₁₀, b₁₁]] * Matrix.of ![![a₀₀, a₀₁], ![a₁₀, a₁₁]] =
      Matrix.of
        ![![(a₀₀ * b₀₀ + a₀₁ * b₁₀) - (b₀₀ * a₀₀ + b₀₁ * a₁₀),
            (a₀₀ * b₀₁ + a₀₁ * b₁₁) - (b₀₀ * a₀₁ + b₀₁ * a₁₁)],
          ![(a₁₀ * b₀₀ + a₁₁ * b₁₀) - (b₁₀ * a₀₀ + b₁₁ * a₁₀),
            (a₁₀ * b₀₁ + a₁₁ * b₁₁) - (b₁₀ * a₀₁ + b₁₁ * a₁₁)]] := by
  rw [mat2_mul, mat2_mul]; ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma slFinTwoAd_eq_of_mul {R : Type*} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin 2) R) {X Y : sl (Fin 2) R}
    (h : g.val * X.val = Y.val * g.val) : slFinTwoAd g X = Y := Subtype.ext <| by
  rw [slFinTwoAd_val, h, Matrix.mul_assoc, gl_mul_inv_val g, Matrix.mul_one]

private lemma vec3_ext {α : Type*} {u v : Fin 3 → α} (h0 : u 0 = v 0) (h1 : u 1 = v 1)
    (h2 : u 2 = v 2) : u = v := by ext i; fin_cases i <;> assumption

private lemma sl_ext {R : Type*} [CommRing R] {X Y : sl (Fin 2) R}
    (h00 : X.val 0 0 = Y.val 0 0) (h01 : X.val 0 1 = Y.val 0 1)
    (h10 : X.val 1 0 = Y.val 1 0) (h11 : X.val 1 1 = Y.val 1 1) : X = Y := Subtype.ext <| by
  ext i j; fin_cases i <;> fin_cases j <;> assumption

private def slFinTwoCoordEquiv1 {R : Type*} [CommRing R] : (Fin 3 → R) ≃ₗ[R] sl (Fin 2) R where
  toFun v := ⟨Matrix.of ![![v 0, v 1], ![v 2, -v 0]], by
    rw [mem_sl_iff, Matrix.trace_fin_two]; simp⟩
  invFun X := ![X.val 0 0, X.val 0 1, X.val 1 0]
  left_inv v := by ext i; fin_cases i <;> rfl
  right_inv X := sl_ext rfl rfl rfl (TauCeti.val_one_one_eq_neg_val_zero_zero X).symm
  map_add' _ _ := sl_ext rfl rfl rfl (by dsimp; ring)
  map_smul' _ _ := sl_ext rfl rfl rfl (by dsimp; ring)

private def slFinTwoCoordEquiv23 {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    (Fin 3 → K) ≃ₗ[K] sl (Fin 2) K where
  toFun v := ⟨Matrix.of ![![-v 1 + 2⁻¹ * v 2, 2 * v 0 - 2⁻¹ * v 2], ![-v 2, v 1 - 2⁻¹ * v 2]], by
    rw [mem_sl_iff, Matrix.trace_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring⟩
  invFun X := ![2⁻¹ * (X.val 0 1 - 2⁻¹ * X.val 1 0), -X.val 0 0 - 2⁻¹ * X.val 1 0, -X.val 1 0]
  left_inv v := by
    have h4 : (4 : K) ≠ 0 := by
      rw [show (4 : K) = 2 * 2 by ring]; exact mul_ne_zero h2 h2
    refine vec3_ext ?_ ?_ ?_ <;> dsimp <;> field_simp [h2, h4] <;> ring
  right_inv X := by
    have h11 : X.val 1 1 = -X.val 0 0 := TauCeti.val_one_one_eq_neg_val_zero_zero X
    have h4 : (4 : K) ≠ 0 := by
      rw [show (4 : K) = 2 * 2 by ring]; exact mul_ne_zero h2 h2
    refine sl_ext ?_ ?_ ?_ ?_ <;> dsimp <;> (try rw [h11]) <;> field_simp [h2, h4] <;> ring
  map_add' _ _ := sl_ext (by dsimp; ring) (by dsimp; ring) (by dsimp; ring) (by dsimp; ring)
  map_smul' _ _ := sl_ext (by dsimp; ring) (by dsimp; ring) (by dsimp; ring) (by dsimp; ring)

private def slFinTwoCoordEquiv4 {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    (Fin 3 → K) ≃ₗ[K] sl (Fin 2) K where
  toFun v := ⟨Matrix.of ![![v 0, v 1 + v 2], ![v 1 - v 2, -v 0]], by
    rw [mem_sl_iff, Matrix.trace_fin_two]; simp⟩
  invFun X := ![X.val 0 0, 2⁻¹ * (X.val 0 1 + X.val 1 0), 2⁻¹ * (X.val 0 1 - X.val 1 0)]
  left_inv v := by
    refine vec3_ext rfl ?_ ?_ <;> dsimp <;> field_simp [h2] <;> ring
  right_inv X := by
    have h11 : X.val 1 1 = -X.val 0 0 := TauCeti.val_one_one_eq_neg_val_zero_zero X
    refine sl_ext rfl ?_ ?_ h11.symm <;> dsimp <;> field_simp [h2] <;> ring
  map_add' _ _ := sl_ext rfl (by dsimp; ring) (by dsimp; ring) (by dsimp; ring)
  map_smul' _ _ := sl_ext rfl (by dsimp; ring) (by dsimp; ring) (by dsimp; ring)

private lemma ad_diagGL_coord1 {K : Type*} [Field K] {a : K} (ha : a ≠ 0) (x : Fin 3 → K) :
    slFinTwoAd (diagGL a ha) (slFinTwoCoordEquiv1 x) =
      slFinTwoCoordEquiv1 ![x 0, a * x 1, a⁻¹ * x 2] := by
  refine slFinTwoAd_eq_of_mul (diagGL a ha) ?_
  dsimp only [slFinTwoCoordEquiv1, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  rw [diagGL_val, mat2_mul, mat2_mul]; refine mat2_eq ?_ ?_ ?_ ?_ <;> dsimp <;> field_simp <;> ring

private lemma ad_unipotentGL_coord23 {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (t : K) (x : Fin 3 → K) :
    slFinTwoAd (unipotentGL t) (slFinTwoCoordEquiv23 h2 x) =
      slFinTwoCoordEquiv23 h2 ![x 0 + t * x 1 + (t ^ 2 - t) / 2 * x 2, x 1 + t * x 2, x 2] := by
  refine slFinTwoAd_eq_of_mul (unipotentGL t) ?_
  dsimp only [slFinTwoCoordEquiv23, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  rw [unipotentGL_val, mat2_mul, mat2_mul]
  refine mat2_eq ?_ ?_ ?_ ?_ <;> dsimp <;> field_simp <;> ring

private lemma diagGL_ad_comm {K : Type*} [Field K] {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (X : sl (Fin 2) K) :
    slFinTwoAd (diagGL a ha) (slFinTwoAd (diagGL b hb) X) =
      slFinTwoAd (diagGL b hb) (slFinTwoAd (diagGL a ha) X) := by
  have hmul : diagGL a ha * diagGL b hb = diagGL b hb * diagGL a ha := Units.ext <| by
    rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul,
      diagGL_val, diagGL_val, mat2_mul, mat2_mul]
    refine mat2_eq ?_ ?_ ?_ ?_ <;> simp [mul_comm]
  rw [← LieEquiv.trans_apply, ← slFinTwoAd_mul, hmul, slFinTwoAd_mul, LieEquiv.trans_apply]

private lemma unipotentGL_ad_comm {K : Type*} [Field K] (a b : K) (X : sl (Fin 2) K) :
    slFinTwoAd (unipotentGL a) (slFinTwoAd (unipotentGL b) X) =
      slFinTwoAd (unipotentGL b) (slFinTwoAd (unipotentGL a) X) := by
  have hmul : unipotentGL a * unipotentGL b = unipotentGL b * unipotentGL a := Units.ext <| by
    rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul,
      unipotentGL_val, unipotentGL_val, mat2_mul, mat2_mul]
    refine mat2_eq ?_ ?_ ?_ ?_ <;> ring
  rw [← LieEquiv.trans_apply, ← slFinTwoAd_mul, hmul, slFinTwoAd_mul, LieEquiv.trans_apply]

private lemma diagNegOne_swapGL_ad_comm {K : Type*} [Field K] (X : sl (Fin 2) K) :
    slFinTwoAd (diagGL (-1 : K) (neg_ne_zero.mpr one_ne_zero)) (slFinTwoAd (swapGL (R := K)) X) =
      slFinTwoAd (swapGL (R := K))
        (slFinTwoAd (diagGL (-1 : K) (neg_ne_zero.mpr one_ne_zero)) X) := by
  have hmul : diagGL (-1 : K) (neg_ne_zero.mpr one_ne_zero) * swapGL =
      Matrix.GeneralLinearGroup.scalar (Fin 2) (-1 : Kˣ) *
        (swapGL * diagGL (-1 : K) (neg_ne_zero.mpr one_ne_zero)) := Units.ext <| by
    rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul,
      Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_scalar,
      diagGL_val, swapGL_val,
      show Matrix.scalar (Fin 2) ((-1 : Kˣ) : K) = Matrix.of ![![(-1 : K), 0], ![0, -1]] by
        ext i j; fin_cases i <;> fin_cases j <;> simp,
      mat2_mul, mat2_mul, mat2_mul]
    refine mat2_eq ?_ ?_ ?_ ?_ <;> simp
  rw [← LieEquiv.trans_apply, ← slFinTwoAd_mul, hmul, slFinTwoAd_mul, slFinTwoAd_scalar,
    LieEquiv.trans_apply, LieEquiv.refl_apply, slFinTwoAd_mul, LieEquiv.trans_apply]

private def simple3DL1EquivYauTwist {K : Type*} [Field K] {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    BiHomAlgebraEquiv (simple3DL1 a b)
      (yauTwistLie (slFinTwoAd (diagGL a ha)).toLieHom (slFinTwoAd (diagGL b hb)).toLieHom
        (diagGL_ad_comm ha hb)) where
  toLinearEquiv := slFinTwoCoordEquiv1
  map_leftTwist' x := by
    change slFinTwoCoordEquiv1 ((simple3DL1 a b).leftTwist x) =
      slFinTwoAd (diagGL a ha) (slFinTwoCoordEquiv1 x)
    rw [simple3DL1_leftTwist, ad_diagGL_coord1 ha x]
  map_rightTwist' x := by
    change slFinTwoCoordEquiv1 ((simple3DL1 a b).rightTwist x) =
      slFinTwoAd (diagGL b hb) (slFinTwoCoordEquiv1 x)
    rw [simple3DL1_rightTwist, ad_diagGL_coord1 hb x]
  map_mul' x y := by
    change slFinTwoCoordEquiv1 ((simple3DL1 a b).mul x y) =
      ⁅slFinTwoAd (diagGL a ha) (slFinTwoCoordEquiv1 x),
        slFinTwoAd (diagGL b hb) (slFinTwoCoordEquiv1 y)⁆
    rw [ad_diagGL_coord1 ha x, ad_diagGL_coord1 hb y, simple3DL1_mul]
    refine Subtype.ext ?_; rw [sl_bracket]
    dsimp only [slFinTwoCoordEquiv1, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rw [mat2_comm]; refine mat2_eq ?_ ?_ ?_ ?_ <;> dsimp <;> ring

private def simple3DL2EquivYauTwist {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    BiHomAlgebraEquiv (simple3DL2 (K := K))
      (yauTwistLie LieHom.id (slFinTwoAd (unipotentGL (1 : K))).toLieHom fun _ ↦ rfl) where
  toLinearEquiv := slFinTwoCoordEquiv23 h2
  map_leftTwist' _ := rfl
  map_rightTwist' x := by
    change slFinTwoCoordEquiv23 h2 ((simple3DL2 (K := K)).rightTwist x) =
      slFinTwoAd (unipotentGL (1 : K)) (slFinTwoCoordEquiv23 h2 x)
    rw [simple3DL2_rightTwist, ad_unipotentGL_coord23 h2 1 x]
    congr 1; refine vec3_ext ?_ ?_ rfl <;> simp
  map_mul' x y := by
    change slFinTwoCoordEquiv23 h2 ((simple3DL2 (K := K)).mul x y) =
      ⁅slFinTwoCoordEquiv23 h2 x, slFinTwoAd (unipotentGL (1 : K)) (slFinTwoCoordEquiv23 h2 y)⁆
    rw [ad_unipotentGL_coord23 h2 1 y, simple3DL2_mul]
    refine Subtype.ext ?_; rw [sl_bracket]
    dsimp only [slFinTwoCoordEquiv23, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rw [mat2_comm]; refine mat2_eq ?_ ?_ ?_ ?_ <;> dsimp <;> field_simp <;> ring

private def simple3DL3EquivYauTwist {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (a : K) :
    BiHomAlgebraEquiv (simple3DL3 a)
      (yauTwistLie (slFinTwoAd (unipotentGL (1 : K))).toLieHom
        (slFinTwoAd (unipotentGL a)).toLieHom (unipotentGL_ad_comm 1 a)) where
  toLinearEquiv := slFinTwoCoordEquiv23 h2
  map_leftTwist' x := by
    change slFinTwoCoordEquiv23 h2 ((simple3DL3 a).leftTwist x) =
      slFinTwoAd (unipotentGL (1 : K)) (slFinTwoCoordEquiv23 h2 x)
    rw [simple3DL3_leftTwist, ad_unipotentGL_coord23 h2 1 x]
    congr 1; refine vec3_ext ?_ ?_ rfl <;> simp
  map_rightTwist' x := by
    change slFinTwoCoordEquiv23 h2 ((simple3DL3 a).rightTwist x) =
      slFinTwoAd (unipotentGL a) (slFinTwoCoordEquiv23 h2 x)
    rw [simple3DL3_rightTwist, ad_unipotentGL_coord23 h2 a x]
  map_mul' x y := by
    change slFinTwoCoordEquiv23 h2 ((simple3DL3 a).mul x y) =
      ⁅slFinTwoAd (unipotentGL (1 : K)) (slFinTwoCoordEquiv23 h2 x),
        slFinTwoAd (unipotentGL a) (slFinTwoCoordEquiv23 h2 y)⁆
    rw [ad_unipotentGL_coord23 h2 1 x, ad_unipotentGL_coord23 h2 a y, simple3DL3_mul]
    refine Subtype.ext ?_; rw [sl_bracket]
    dsimp only [slFinTwoCoordEquiv23, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rw [mat2_comm]; refine mat2_eq ?_ ?_ ?_ ?_ <;> dsimp <;> field_simp <;> ring

private lemma ad_diagNegOne_coord4 {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (x : Fin 3 → K) :
    slFinTwoAd (diagGL (-1 : K) (neg_ne_zero.mpr one_ne_zero)) (slFinTwoCoordEquiv4 h2 x) =
      slFinTwoCoordEquiv4 h2 ![x 0, -x 1, -x 2] := by
  refine slFinTwoAd_eq_of_mul (diagGL (-1 : K) (neg_ne_zero.mpr one_ne_zero)) ?_
  dsimp only [slFinTwoCoordEquiv4, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  rw [diagGL_val, mat2_mul, mat2_mul]; refine mat2_eq ?_ ?_ ?_ ?_ <;> dsimp <;> ring

private lemma ad_swapGL_coord4 {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (x : Fin 3 → K) :
    slFinTwoAd (swapGL (R := K)) (slFinTwoCoordEquiv4 h2 x) =
      slFinTwoCoordEquiv4 h2 ![-x 0, x 1, -x 2] := by
  refine slFinTwoAd_eq_of_mul (swapGL (R := K)) ?_
  dsimp only [slFinTwoCoordEquiv4, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  rw [swapGL_val, mat2_mul, mat2_mul]; refine mat2_eq ?_ ?_ ?_ ?_ <;> dsimp <;> ring

private def simple3DL4EquivYauTwist {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    BiHomAlgebraEquiv (simple3DL4 (K := K))
      (yauTwistLie (slFinTwoAd (diagGL (-1 : K) (neg_ne_zero.mpr one_ne_zero))).toLieHom
        (slFinTwoAd (swapGL (R := K))).toLieHom diagNegOne_swapGL_ad_comm) where
  toLinearEquiv := slFinTwoCoordEquiv4 h2
  map_leftTwist' x := by
    change slFinTwoCoordEquiv4 h2 ((simple3DL4 (K := K)).leftTwist x) =
      slFinTwoAd (diagGL (-1 : K) (neg_ne_zero.mpr one_ne_zero)) (slFinTwoCoordEquiv4 h2 x)
    rw [simple3DL4_leftTwist, ad_diagNegOne_coord4 h2 x]
  map_rightTwist' x := by
    change slFinTwoCoordEquiv4 h2 ((simple3DL4 (K := K)).rightTwist x) =
      slFinTwoAd (swapGL (R := K)) (slFinTwoCoordEquiv4 h2 x)
    rw [simple3DL4_rightTwist, ad_swapGL_coord4 h2 x]
  map_mul' x y := by
    change slFinTwoCoordEquiv4 h2 ((simple3DL4 (K := K)).mul x y) =
      ⁅slFinTwoAd (diagGL (-1 : K) (neg_ne_zero.mpr one_ne_zero)) (slFinTwoCoordEquiv4 h2 x),
        slFinTwoAd (swapGL (R := K)) (slFinTwoCoordEquiv4 h2 y)⁆
    rw [ad_diagNegOne_coord4 h2 x, ad_swapGL_coord4 h2 y, simple3DL4_mul]
    refine Subtype.ext ?_; rw [sl_bracket]
    dsimp only [slFinTwoCoordEquiv4, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rw [mat2_comm]; refine mat2_eq ?_ ?_ ?_ ?_ <;> dsimp <;> ring

private lemma gl_conj_eq {K : Type*} [Field K] (u g res : Matrix.GeneralLinearGroup (Fin 2) K)
    (h : u.val * g.val = res.val * u.val) : u * g * u⁻¹ = res := Units.ext <| by
  rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul, h,
    Matrix.mul_assoc, gl_mul_inv_val u, Matrix.mul_one]

/-- For `a ≠ 0` and `b ≠ 0`, `simple3DL1 a b` is a multiplicative BiHom-Lie algebra. -/
theorem isBiHomLieAlgebra_simple3DL1 {K : Type*} [Field K] {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    (simple3DL1 a b).IsBiHomLieAlgebra :=
  have _ : (yauTwistLie (slFinTwoAd (diagGL a ha)).toLieHom
      (slFinTwoAd (diagGL b hb)).toLieHom (diagGL_ad_comm ha hb)).IsBiHomLieAlgebra :=
    isBiHomLieAlgebra_yauTwistLie _ _ (diagGL_ad_comm ha hb)
  (BiHomAlgebraEquiv.isBiHomLieAlgebra_iff (simple3DL1EquivYauTwist ha hb)).mpr inferInstance

/-- `simple3DL2` is a multiplicative BiHom-Lie algebra over any commutative ring `K`. -/
theorem isBiHomLieAlgebra_simple3DL2 {K : Type*} [CommRing K] :
    (simple3DL2 (K := K)).IsBiHomLieAlgebra where
  map_mul_left _ _ := rfl
  map_mul_right _ _ := by ext i; fin_cases i <;> simp <;> ring
  bihom_skew _ _ := by ext i; fin_cases i <;> simp <;> ring
  bihom_jacobi _ _ _ := by ext i; fin_cases i <;> simp [jacobi_def] <;> ring

/-- For `(2 : K) ≠ 0`, `simple3DL3 a` is a multiplicative BiHom-Lie algebra. -/
theorem isBiHomLieAlgebra_simple3DL3 {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (a : K) :
    (simple3DL3 a).IsBiHomLieAlgebra :=
  have _ : (yauTwistLie (slFinTwoAd (unipotentGL (1 : K))).toLieHom
      (slFinTwoAd (unipotentGL a)).toLieHom (unipotentGL_ad_comm 1 a)).IsBiHomLieAlgebra :=
    isBiHomLieAlgebra_yauTwistLie _ _ (unipotentGL_ad_comm 1 a)
  (BiHomAlgebraEquiv.isBiHomLieAlgebra_iff (simple3DL3EquivYauTwist h2 a)).mpr inferInstance

/-- `simple3DL4` is a multiplicative BiHom-Lie algebra over any commutative ring `K`. -/
theorem isBiHomLieAlgebra_simple3DL4 {K : Type*} [CommRing K] :
    (simple3DL4 (K := K)).IsBiHomLieAlgebra where
  map_mul_left _ _ := by ext i; fin_cases i <;> simp <;> ring
  map_mul_right _ _ := by ext i; fin_cases i <;> simp <;> ring
  bihom_skew _ _ := by ext i; fin_cases i <;> simp <;> ring
  bihom_jacobi _ _ _ := by ext i; fin_cases i <;> simp [jacobi_def] <;> ring

private lemma bijective_of_inv {α : Type*} (f g : α → α) (hl : ∀ x, g (f x) = x)
    (hr : ∀ y, f (g y) = y) : Function.Bijective f :=
  ⟨fun x y h ↦ by rw [← hl x, h, hl y], fun y ↦ ⟨g y, hr y⟩⟩

/-- For `a ≠ 0` and `b ≠ 0`, `simple3DL1 a b` is regular. -/
theorem isRegular_simple3DL1 {K : Type*} [Field K] {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    (simple3DL1 a b).IsRegular :=
  { (isBiHomLieAlgebra_simple3DL1 ha hb).toIsMultiplicative with
    bijective_leftTwist := bijective_of_inv _ (fun y ↦ ![y 0, a⁻¹ * y 1, a * y 2])
      (fun _ ↦ by rw [simple3DL1_leftTwist]; refine vec3_ext rfl ?_ ?_ <;> dsimp <;> field_simp)
      (fun _ ↦ by rw [simple3DL1_leftTwist]; refine vec3_ext rfl ?_ ?_ <;> dsimp <;> field_simp)
    bijective_rightTwist := bijective_of_inv _ (fun y ↦ ![y 0, b⁻¹ * y 1, b * y 2])
      (fun _ ↦ by rw [simple3DL1_rightTwist]; refine vec3_ext rfl ?_ ?_ <;> dsimp <;> field_simp)
      (fun _ ↦ by rw [simple3DL1_rightTwist]; refine vec3_ext rfl ?_ ?_ <;> dsimp <;> field_simp) }

/-- `simple3DL2` is regular over any commutative ring `K`. -/
theorem isRegular_simple3DL2 {K : Type*} [CommRing K] : (simple3DL2 (K := K)).IsRegular :=
  { (isBiHomLieAlgebra_simple3DL2 (K := K)).toIsMultiplicative with
    bijective_leftTwist := Function.bijective_id
    bijective_rightTwist := bijective_of_inv _ (fun y ↦ ![y 0 - y 1 + y 2, y 1 - y 2, y 2])
      (fun _ ↦ by rw [simple3DL2_rightTwist]; refine vec3_ext ?_ ?_ rfl <;> dsimp <;> ring)
      (fun _ ↦ by rw [simple3DL2_rightTwist]; refine vec3_ext ?_ ?_ rfl <;> dsimp <;> ring) }

/-- For `(2 : K) ≠ 0`, `simple3DL3 a` is regular. -/
theorem isRegular_simple3DL3 {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (a : K) :
    (simple3DL3 a).IsRegular :=
  { (isBiHomLieAlgebra_simple3DL3 h2 a).toIsMultiplicative with
    bijective_leftTwist := bijective_of_inv _ (fun y ↦ ![y 0 - y 1 + y 2, y 1 - y 2, y 2])
      (fun _ ↦ by rw [simple3DL3_leftTwist]; refine vec3_ext ?_ ?_ rfl <;> dsimp <;> ring)
      (fun _ ↦ by rw [simple3DL3_leftTwist]; refine vec3_ext ?_ ?_ rfl <;> dsimp <;> ring)
    bijective_rightTwist := bijective_of_inv _
      (fun y ↦ ![y 0 - a * y 1 + (a ^ 2 - (a ^ 2 - a) / 2) * y 2, y 1 - a * y 2, y 2])
      (fun _ ↦ by rw [simple3DL3_rightTwist]; refine vec3_ext ?_ ?_ rfl <;> dsimp <;> ring)
      (fun _ ↦ by rw [simple3DL3_rightTwist]; refine vec3_ext ?_ ?_ rfl <;> dsimp <;> ring) }

/-- `simple3DL4` is regular over any commutative ring `K`. -/
theorem isRegular_simple3DL4 {K : Type*} [CommRing K] : (simple3DL4 (K := K)).IsRegular :=
  { (isBiHomLieAlgebra_simple3DL4 (K := K)).toIsMultiplicative with
    bijective_leftTwist := bijective_of_inv _ (fun y ↦ ![y 0, -y 1, -y 2])
      (fun _ ↦ by rw [simple3DL4_leftTwist]; refine vec3_ext rfl ?_ ?_ <;> dsimp <;> ring)
      (fun _ ↦ by rw [simple3DL4_leftTwist]; refine vec3_ext rfl ?_ ?_ <;> dsimp <;> ring)
    bijective_rightTwist := bijective_of_inv _ (fun y ↦ ![-y 0, y 1, -y 2])
      (fun _ ↦ by rw [simple3DL4_rightTwist]; refine vec3_ext ?_ rfl ?_ <;> dsimp <;> ring)
      (fun _ ↦ by rw [simple3DL4_rightTwist]; refine vec3_ext ?_ rfl ?_ <;> dsimp <;> ring) }

/-- For `a ≠ 0`, `b ≠ 0`, and `(2 : K) ≠ 0`, `simple3DL1 a b` is simple. -/
theorem isSimple_simple3DL1 {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {a b : K} (ha : a ≠ 0)
    (hb : b ≠ 0) : (simple3DL1 a b).IsSimple :=
  have _ : LieAlgebra.IsSimple K (sl (Fin 2) K) := LieAlgebra.SpecialLinear.isSimple_slFinTwo h2
  (BiHomAlgebraEquiv.isSimple_iff (simple3DL1EquivYauTwist ha hb)).mpr
    (isSimple_yauTwist (slFinTwoAd (diagGL a ha)) (slFinTwoAd (diagGL b hb)) (diagGL_ad_comm ha hb))

/-- For `(2 : K) ≠ 0`, `simple3DL2` is simple. -/
theorem isSimple_simple3DL2 {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    (simple3DL2 (K := K)).IsSimple :=
  have _ : LieAlgebra.IsSimple K (sl (Fin 2) K) := LieAlgebra.SpecialLinear.isSimple_slFinTwo h2
  (BiHomAlgebraEquiv.isSimple_iff (simple3DL2EquivYauTwist h2)).mpr
    (isSimple_yauTwist LieEquiv.refl (slFinTwoAd (unipotentGL (1 : K))) fun _ ↦ rfl)

/-- For `(2 : K) ≠ 0`, `simple3DL3 a` is simple. -/
theorem isSimple_simple3DL3 {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (a : K) :
    (simple3DL3 a).IsSimple :=
  have _ : LieAlgebra.IsSimple K (sl (Fin 2) K) := LieAlgebra.SpecialLinear.isSimple_slFinTwo h2
  (BiHomAlgebraEquiv.isSimple_iff (simple3DL3EquivYauTwist h2 a)).mpr
    (isSimple_yauTwist (slFinTwoAd (unipotentGL (1 : K))) (slFinTwoAd (unipotentGL a))
      (unipotentGL_ad_comm 1 a))

/-- For `(2 : K) ≠ 0`, `simple3DL4` is simple. -/
theorem isSimple_simple3DL4 {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    (simple3DL4 (K := K)).IsSimple :=
  have _ : LieAlgebra.IsSimple K (sl (Fin 2) K) := LieAlgebra.SpecialLinear.isSimple_slFinTwo h2
  (BiHomAlgebraEquiv.isSimple_iff (simple3DL4EquivYauTwist h2)).mpr
    (isSimple_yauTwist (slFinTwoAd (diagGL (-1 : K) (neg_ne_zero.mpr one_ne_zero)))
      (slFinTwoAd (swapGL (R := K))) diagNegOne_swapGL_ad_comm)

end ExplicitEquivYauTwist

end ExplicitFamilies

/-! ### 3. Classification of Regular 3-Dimensional Simple Multiplicative BiHom-Lie Algebras -/

section Classification

open LieAlgebra.SpecialLinear

private lemma mat2_eta {R : Type*} (M : Matrix (Fin 2) (Fin 2) R) :
    M = Matrix.of ![![M 0 0, M 0 1], ![M 1 0, M 1 1]] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma scalar_mul_comm {R : Type*} [CommRing R] (c : Rˣ)
    (g : Matrix.GeneralLinearGroup (Fin 2) R) :
    Matrix.GeneralLinearGroup.scalar (Fin 2) c * g =
      g * Matrix.GeneralLinearGroup.scalar (Fin 2) c := by
  apply Units.ext; ext i j
  simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, mul_comm]

private lemma scalar_mul_of {R : Type*} [CommRing R] (c : Rˣ) (a₀₀ a₀₁ a₁₀ a₁₁ : R) :
    (Matrix.GeneralLinearGroup.scalar (Fin 2) c).val *
        Matrix.of ![![a₀₀, a₀₁], ![a₁₀, a₁₁]] =
      Matrix.of ![![(c : R) * a₀₀, (c : R) * a₀₁], ![(c : R) * a₁₀, (c : R) * a₁₁]] := by
  rw [Matrix.GeneralLinearGroup.coe_scalar,
    show Matrix.scalar (Fin 2) (c : R) = Matrix.of ![![(c : R), 0], ![0, (c : R)]] by
      ext i j; fin_cases i <;> fin_cases j <;> simp,
    mat2_mul]
  refine mat2_eq ?_ ?_ ?_ ?_ <;> ring

private lemma slFinTwoAd_scalar_mul {R : Type*} [CommRing R] (c : Rˣ)
    (g : Matrix.GeneralLinearGroup (Fin 2) R) :
    slFinTwoAd (Matrix.GeneralLinearGroup.scalar (Fin 2) c * g) = slFinTwoAd g := by
  ext X i j
  rw [slFinTwoAd_mul, LieEquiv.trans_apply, slFinTwoAd_scalar, LieEquiv.refl_apply]

private lemma gl_mul_eq {R : Type*} [CommRing R]
    (a b : Matrix.GeneralLinearGroup (Fin 2) R) : (a * b).val = a.val * b.val := rfl

private def yauTwistLieCast {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    {α₁ β₁ α₂ β₂ : L →ₗ⁅K⁆ L} {h₁ : ∀ x, α₁ (β₁ x) = β₁ (α₁ x)}
    {h₂ : ∀ x, α₂ (β₂ x) = β₂ (α₂ x)} (hα : α₁ = α₂) (hβ : β₁ = β₂) :
    BiHomAlgebraEquiv (yauTwistLie α₁ β₁ h₁) (yauTwistLie α₂ β₂ h₂) where
  toLinearEquiv := LinearEquiv.refl K L
  map_leftTwist' _ := by subst hα; rfl
  map_rightTwist' _ := by subst hβ; rfl
  map_mul' _ _ := by subst hα hβ; rfl

private lemma diagGL_one_eq {K : Type*} [Field K] (h : (1 : K) ≠ 0) :
    diagGL (1 : K) h = 1 :=
  Units.ext <| by ext i j; fin_cases i <;> fin_cases j <;> simp [diagGL_val]

private lemma diagGL_comm_mat {K : Type*} [Field K] {a : K} (ha : a ≠ 0)
    (k₁ : Matrix.GeneralLinearGroup (Fin 2) K) (d : Kˣ)
    (hmul : diagGL a ha * k₁ = Matrix.GeneralLinearGroup.scalar (Fin 2) d * (k₁ * diagGL a ha)) :
    Matrix.of
      ![![a * k₁.val 0 0, a * k₁.val 0 1], ![k₁.val 1 0, k₁.val 1 1]] =
      Matrix.of
        ![![(d : K) * (k₁.val 0 0 * a), (d : K) * k₁.val 0 1],
          ![(d : K) * (k₁.val 1 0 * a), (d : K) * k₁.val 1 1]] := by
  have hmat := congrArg Units.val hmul
  rw [gl_mul_eq (diagGL a ha) k₁, gl_mul_eq (Matrix.GeneralLinearGroup.scalar _ _),
    gl_mul_eq k₁ (diagGL a ha), diagGL_val, mat2_eta k₁.val, mat2_mul, mat2_mul,
    scalar_mul_of] at hmat
  exact Eq.trans (by refine mat2_eq ?_ ?_ ?_ ?_ <;> ring)
    (hmat.trans (by refine mat2_eq ?_ ?_ ?_ ?_ <;> ring))

private lemma unipotentGL_comm_mat {K : Type*} [Field K]
    (k₁ : Matrix.GeneralLinearGroup (Fin 2) K) (d : Kˣ)
    (hmul : unipotentGL 1 * k₁ =
      Matrix.GeneralLinearGroup.scalar (Fin 2) d * (k₁ * unipotentGL 1)) :
    Matrix.of
      ![![k₁.val 0 0 + k₁.val 1 0, k₁.val 0 1 + k₁.val 1 1], ![k₁.val 1 0, k₁.val 1 1]] =
      Matrix.of
        ![![(d : K) * k₁.val 0 0, (d : K) * (k₁.val 0 0 + k₁.val 0 1)],
          ![(d : K) * k₁.val 1 0, (d : K) * (k₁.val 1 0 + k₁.val 1 1)]] := by
  have hmat := congrArg Units.val hmul
  rw [gl_mul_eq (unipotentGL 1) k₁, gl_mul_eq (Matrix.GeneralLinearGroup.scalar _ _),
    gl_mul_eq k₁ (unipotentGL 1), unipotentGL_val, mat2_eta k₁.val, mat2_mul, mat2_mul,
    scalar_mul_of] at hmat
  exact Eq.trans (by refine mat2_eq ?_ ?_ ?_ ?_ <;> ring)
    (hmat.trans (by refine mat2_eq ?_ ?_ ?_ ?_ <;> ring))

private noncomputable def glOfCols {K : Type*} [Field K] (v₀ v₁ : Fin 2 → K)
    (hli : ∀ c₀ c₁ : K, c₀ • v₀ + c₁ • v₁ = 0 → c₀ = 0 ∧ c₁ = 0) :
    Matrix.GeneralLinearGroup (Fin 2) K :=
  let G : Matrix (Fin 2) (Fin 2) K := Matrix.of fun i j ↦ if j = 0 then v₀ i else v₁ i
  Matrix.GeneralLinearGroup.mkOfDetNeZero G <| fun h0 ↦ by
    obtain ⟨u, hu0, huG⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    obtain ⟨h0, h1⟩ := hli (u 0) (u 1) <| by
      ext i; have hi := congrFun huG i
      simp only [G, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Fin.isValue, ite_true, one_ne_zero, ite_false, Pi.zero_apply] at hi
      simpa [mul_comm, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hi
    exact hu0 (by ext i; fin_cases i <;> assumption)

private lemma glOfCols_mulVec_zero {K : Type*} [Field K] (v₀ v₁ : Fin 2 → K)
    (hli : ∀ c₀ c₁ : K, c₀ • v₀ + c₁ • v₁ = 0 → c₀ = 0 ∧ c₁ = 0) :
    Matrix.mulVec (glOfCols v₀ v₁ hli).val (Pi.single 0 (1 : K)) = v₀ := by
  ext i; simp [glOfCols, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma gl_normalForm {K : Type*} [Field K] [IsAlgClosed K] (h2 : (2 : K) ≠ 0)
    (g : Matrix.GeneralLinearGroup (Fin 2) K) :
    ∃ (u : Matrix.GeneralLinearGroup (Fin 2) K) (c : Kˣ),
      (∃ (a : K) (ha : a ≠ 0),
        u * g * u⁻¹ = Matrix.GeneralLinearGroup.scalar (Fin 2) c * diagGL a ha) ∨
      u * g * u⁻¹ = Matrix.GeneralLinearGroup.scalar (Fin 2) c * unipotentGL 1 := by
  let A := g.val
  obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq
    ((A 0 0 - A 1 1) ^ 2 + 4 * A 0 1 * A 1 0) zero_lt_two
  let l₁ : K := (A 0 0 + A 1 1 + δ) / 2; let l₂ : K := (A 0 0 + A 1 1 - δ) / 2
  have hchar : (A 0 0 - l₁) * (A 1 1 - l₁) - A 0 1 * A 1 0 = 0 := by
    dsimp only [l₁]; field_simp; linear_combination hδ
  have hdet_prod : l₁ * l₂ = A.det := by
    dsimp only [l₁, l₂]; rw [Matrix.det_fin_two]; field_simp; linear_combination -hδ
  have hA_det : A.det ≠ 0 := Matrix.GeneralLinearGroup.det_ne_zero g
  have hl₁ := left_ne_zero_of_mul (hdet_prod ▸ hA_det)
  have hl₂ := right_ne_zero_of_mul (hdet_prod ▸ hA_det)
  obtain ⟨v, hv0, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr (by
    rw [Matrix.det_fin_two]
    simpa [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply] using hchar :
      (A - l₁ • (1 : Matrix (Fin 2) (Fin 2) K)).det = 0)
  have hv_eig : Matrix.mulVec A v = l₁ • v := by
    rwa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv_ker
  have hw_ex : ∃ w : Fin 2 → K, ∀ c₀ c₁ : K, c₀ • v + c₁ • w = 0 → c₀ = 0 ∧ c₁ = 0 := by
    by_cases hv_z : v 0 = 0
    · have hv_one : v 1 ≠ 0 := fun hv1 ↦ hv0 (by ext i; fin_cases i <;> assumption)
      refine ⟨![1, 0], fun c₀ c₁ h ↦ ?_⟩
      have hc0 : c₀ = 0 := (mul_eq_zero.mp (by simpa using congrFun h 1)).resolve_right hv_one
      exact ⟨hc0, by simpa [hc0] using congrFun h 0⟩
    · refine ⟨![0, 1], fun c₀ c₁ h ↦ ?_⟩
      have hc0 : c₀ = 0 := (mul_eq_zero.mp (by simpa using congrFun h 0)).resolve_right hv_z
      exact ⟨hc0, by simpa [hc0] using congrFun h 1⟩
  obtain ⟨w, hli⟩ := hw_ex; let P := glOfCols v w hli; let g₁ := P⁻¹ * g * P
  have hg₁_col0 : Matrix.mulVec g₁.val (Pi.single 0 (1 : K)) = l₁ • Pi.single 0 (1 : K) := by
    have hP0 := glOfCols_mulVec_zero v w hli
    rw [show g₁.val = P⁻¹.val * (A * P.val) by simp [g₁, A, Matrix.mul_assoc],
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hP0, hv_eig, Matrix.mulVec_smul,
      ← hP0, Matrix.mulVec_mulVec, gl_inv_mul_val P, Matrix.one_mulVec]
  have hg₁_00 : g₁.val 0 0 = l₁ := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hg₁_col0 0
  have hg₁_10 : g₁.val 1 0 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hg₁_col0 1
  have hg₁_11 : g₁.val 1 1 = l₂ := by
    have htr : Matrix.trace g₁.val = Matrix.trace A := by
      change Matrix.trace (P⁻¹.val * A * P.val) = Matrix.trace A
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, gl_mul_inv_val P, Matrix.one_mul]
    have htr2 : g₁.val 0 0 + g₁.val 1 1 = A 0 0 + A 1 1 := by
      simpa [Matrix.trace_fin_two] using htr
    have hsum : l₁ + l₂ = A 0 0 + A 1 1 := by dsimp only [l₁, l₂]; field_simp; ring
    linear_combination htr2 - hsum - hg₁_00
  let t := g₁.val 0 1
  have hg₁_val : g₁.val = Matrix.of ![![l₁, t], ![0, l₂]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hg₁_00, hg₁_10, hg₁_11, t]
  by_cases hlam : l₁ = l₂
  · by_cases ht : t = 0
    · refine ⟨P⁻¹, Units.mk0 l₁ hl₁, Or.inl ⟨1, one_ne_zero, Units.ext <| by
        ext i j; rw [show P⁻¹ * g * (P⁻¹)⁻¹ = g₁ from by simp [g₁]]
        fin_cases i <;> fin_cases j <;>
          simp [hg₁_val, hlam, ht, diagGL_val, Matrix.GeneralLinearGroup.coe_scalar,
            Matrix.scalar_apply]⟩⟩
    · let D := diagGL (l₁ / t) (div_ne_zero hl₁ ht)
      refine ⟨D * P⁻¹, Units.mk0 l₁ hl₁, Or.inr ?_⟩
      rw [show (D * P⁻¹) * g * (D * P⁻¹)⁻¹ = D * g₁ * D⁻¹ by simp [g₁, mul_assoc]]
      refine gl_conj_eq D g₁ _ ?_
      rw [gl_mul_eq (Matrix.GeneralLinearGroup.scalar _ _), diagGL_val, hg₁_val, unipotentGL_val,
        scalar_mul_of, mat2_mul, mat2_mul]
      refine mat2_eq ?_ ?_ ?_ ?_ <;> dsimp <;> rw [hlam] <;> field_simp <;> ring
  · let U := unipotentGL (t / (l₁ - l₂))
    refine ⟨U * P⁻¹, Units.mk0 l₂ hl₂, Or.inl ⟨l₁ / l₂, div_ne_zero hl₁ hl₂, ?_⟩⟩
    rw [show (U * P⁻¹) * g * (U * P⁻¹)⁻¹ = U * g₁ * U⁻¹ by simp [g₁, mul_assoc]]
    refine gl_conj_eq U g₁ _ ?_
    rw [gl_mul_eq (Matrix.GeneralLinearGroup.scalar _ _), unipotentGL_val, hg₁_val, diagGL_val,
      scalar_mul_of, mat2_mul, mat2_mul]
    have hsub : l₁ - l₂ ≠ 0 := sub_ne_zero.mpr hlam
    refine mat2_eq ?_ ?_ ?_ ?_ <;> dsimp <;> field_simp <;> ring

private lemma gl_comm_scalar_pm_one {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {g k : Matrix.GeneralLinearGroup (Fin 2) K}
    (hcomm : ∀ X : sl (Fin 2) K, slFinTwoAd g (slFinTwoAd k X) = slFinTwoAd k (slFinTwoAd g X)) :
    ∃ d : Kˣ, ((d : K) = 1 ∨ (d : K) = -1) ∧
      g * k = Matrix.GeneralLinearGroup.scalar (Fin 2) d * (k * g) := by
  have heq : slFinTwoAd (g * k * (k * g)⁻¹) = LieEquiv.refl := by
    ext X i j
    have hgk : ∀ Y, slFinTwoAd (g * k) Y = slFinTwoAd (k * g) Y := fun Y ↦ by
      rw [slFinTwoAd_mul, LieEquiv.trans_apply, slFinTwoAd_mul, LieEquiv.trans_apply, hcomm]
    exact congrArg (fun M : sl (Fin 2) K ↦ M.val i j) (by
      rw [slFinTwoAd_mul, LieEquiv.trans_apply, hgk, ← LieEquiv.trans_apply, ← slFinTwoAd_mul,
        mul_inv_cancel, slFinTwoAd_one, LieEquiv.refl_apply])
  obtain ⟨d, hd⟩ := (slFinTwoAd_eq_refl_iff h2 (g * k * (k * g)⁻¹)).mp heq
  have hmul : g * k = Matrix.GeneralLinearGroup.scalar (Fin 2) d * (k * g) := by
    calc g * k = (g * k * (k * g)⁻¹) * (k * g) := by group
      _ = Matrix.GeneralLinearGroup.scalar (Fin 2) d * (k * g) := by rw [hd]
  have hdet := congrArg (fun x : Matrix.GeneralLinearGroup (Fin 2) K ↦ x.val.det) hmul
  simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_scalar,
    Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_two, Matrix.scalar_apply] at hdet
  have hd1 : (d : K) ^ 2 = 1 := sub_eq_zero.mp ((mul_eq_zero.mp
    (by linear_combination -hdet : ((d : K) ^ 2 - 1) * (g.val.det * k.val.det) = 0)).resolve_right
    (mul_ne_zero (Matrix.GeneralLinearGroup.det_ne_zero g)
      (Matrix.GeneralLinearGroup.det_ne_zero k)))
  exact ⟨d, sq_eq_one_iff.mp hd1, hmul⟩

private lemma exists_yauTwist_equiv_simple3D {K : Type*} [Field K] [IsAlgClosed K]
    (h2 : (2 : K) ≠ 0) (g k : Matrix.GeneralLinearGroup (Fin 2) K)
    (hcomm : ∀ X : sl (Fin 2) K, slFinTwoAd g (slFinTwoAd k X) = slFinTwoAd k (slFinTwoAd g X)) :
    (∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧
      Nonempty (BiHomAlgebraEquiv
        (yauTwistLie (slFinTwoAd g).toLieHom (slFinTwoAd k).toLieHom hcomm) (simple3DL1 a b))) ∨
    Nonempty (BiHomAlgebraEquiv
      (yauTwistLie (slFinTwoAd g).toLieHom (slFinTwoAd k).toLieHom hcomm) simple3DL2) ∨
    (∃ a : K, Nonempty (BiHomAlgebraEquiv
      (yauTwistLie (slFinTwoAd g).toLieHom (slFinTwoAd k).toLieHom hcomm) (simple3DL3 a))) ∨
    Nonempty (BiHomAlgebraEquiv
      (yauTwistLie (slFinTwoAd g).toLieHom (slFinTwoAd k).toLieHom hcomm) simple3DL4) := by
  obtain ⟨u, c₁, ⟨a, ha, hgu⟩ | hgu⟩ := gl_normalForm h2 g
  · obtain ⟨k₁, hk₁_def⟩ : ∃ k₁, k₁ = u * k * u⁻¹ := ⟨_, rfl⟩
    have hk₁_comm : ∀ X, slFinTwoAd (diagGL a ha) (slFinTwoAd k₁ X) =
        slFinTwoAd k₁ (slFinTwoAd (diagGL a ha) X) := fun X ↦ by
      simpa [hk₁_def, hgu, slFinTwoAd_scalar_mul] using slFinTwoAd_conj_comm u g k hcomm X
    by_cases ha1 : a = 1
    · subst ha1
      have hg_one : ∀ v : Matrix.GeneralLinearGroup (Fin 2) K,
          v * u * g * (v * u)⁻¹ = Matrix.GeneralLinearGroup.scalar (Fin 2) c₁ := fun v ↦ by
        calc v * u * g * (v * u)⁻¹ = v * (u * g * u⁻¹) * v⁻¹ := by group
          _ = v * Matrix.GeneralLinearGroup.scalar (Fin 2) c₁ * v⁻¹ := by
                rw [hgu, diagGL_one_eq ha, mul_one]
          _ = Matrix.GeneralLinearGroup.scalar (Fin 2) c₁ := by rw [← scalar_mul_comm]; group
      obtain ⟨v, c₂, ⟨b, hb, hkv⟩ | hkv⟩ := gl_normalForm h2 k₁
      · refine Or.inl ⟨1, b, one_ne_zero, hb,
          ⟨((yauTwistConjEquiv (v * u) g k hcomm).trans (yauTwistLieCast
            (congrArg LieEquiv.toLieHom (by
              rw [hg_one v, slFinTwoAd_scalar, diagGL_one_eq one_ne_zero, slFinTwoAd_one]))
            (congrArg LieEquiv.toLieHom (by
              rw [show v * u * k * (v * u)⁻¹ = v * k₁ * v⁻¹ by simp [hk₁_def, mul_assoc], hkv,
                slFinTwoAd_scalar_mul])))).trans (simple3DL1EquivYauTwist one_ne_zero hb).symm⟩⟩
      · refine Or.inr (Or.inl ⟨((yauTwistConjEquiv (v * u) g k hcomm).trans (yauTwistLieCast
            (by rw [hg_one v, slFinTwoAd_scalar]; rfl)
            (congrArg LieEquiv.toLieHom (by
              rw [show v * u * k * (v * u)⁻¹ = v * k₁ * v⁻¹ by simp [hk₁_def, mul_assoc], hkv,
                slFinTwoAd_scalar_mul])))).trans (simple3DL2EquivYauTwist h2).symm⟩)
    · obtain ⟨d, hd | hd, hmul⟩ := gl_comm_scalar_pm_one h2 hk₁_comm
      · have hmat := diagGL_comm_mat ha k₁ d hmul
        have h01 : a * k₁.val 0 1 = (d : K) * k₁.val 0 1 := by
          simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) K ↦ M 0 1) hmat
        have h10 : k₁.val 1 0 = (d : K) * (k₁.val 1 0 * a) := by
          simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) K ↦ M 1 0) hmat
        rw [hd] at h01 h10
        have hk01 : k₁.val 0 1 = 0 := (mul_eq_zero.mp
          (by linear_combination h01 : (a - 1) * k₁.val 0 1 = 0)).resolve_left (sub_ne_zero.mpr ha1)
        have hk10 : k₁.val 1 0 = 0 := (mul_eq_zero.mp
          (by linear_combination -h10 : (a - 1) * k₁.val 1 0 = 0)).resolve_left
          (sub_ne_zero.mpr ha1)
        have hdet := Matrix.GeneralLinearGroup.det_ne_zero k₁
        rw [Matrix.det_fin_two, hk01, hk10, mul_zero, sub_zero] at hdet
        have hk00 := left_ne_zero_of_mul hdet; have hk11 := right_ne_zero_of_mul hdet
        let b := k₁.val 0 0 / k₁.val 1 1; have hb : b ≠ 0 := div_ne_zero hk00 hk11
        have hk₁_eq : k₁ = Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 (k₁.val 1 1) hk11) *
            diagGL b hb := Units.ext <| by
          rw [gl_mul_eq (Matrix.GeneralLinearGroup.scalar _ _), diagGL_val, scalar_mul_of]
          conv_lhs => rw [mat2_eta k₁.val, hk01, hk10]
          refine mat2_eq (by dsimp only [Units.val_mk0, b]; field_simp) (by dsimp; ring)
            (by dsimp; ring) (by dsimp; ring)
        refine Or.inl ⟨a, b, ha, hb,
          ⟨((yauTwistConjEquiv u g k hcomm).trans (yauTwistLieCast
            (congrArg LieEquiv.toLieHom (by rw [hgu, slFinTwoAd_scalar_mul]))
            (congrArg LieEquiv.toLieHom (by
              rw [← hk₁_def, hk₁_eq, slFinTwoAd_scalar_mul])))).trans
            (simple3DL1EquivYauTwist ha hb).symm⟩⟩
      · have hmat := diagGL_comm_mat ha k₁ d hmul
        have h00 : a * k₁.val 0 0 = (d : K) * (k₁.val 0 0 * a) := by
          simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) K ↦ M 0 0) hmat
        have h11 : k₁.val 1 1 = (d : K) * k₁.val 1 1 := by
          simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) K ↦ M 1 1) hmat
        have h01 : a * k₁.val 0 1 = (d : K) * k₁.val 0 1 := by
          simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) K ↦ M 0 1) hmat
        rw [hd] at h00 h11 h01
        have hk00 : k₁.val 0 0 = 0 := (mul_eq_zero.mp
          (by linear_combination h00 : (2 * a) * k₁.val 0 0 = 0)).resolve_left (mul_ne_zero h2 ha)
        have hk11 : k₁.val 1 1 = 0 := (mul_eq_zero.mp
          (by linear_combination h11 : (2 : K) * k₁.val 1 1 = 0)).resolve_left h2
        have hdet := Matrix.GeneralLinearGroup.det_ne_zero k₁
        rw [Matrix.det_fin_two, hk00, hk11, zero_mul, zero_sub, neg_ne_zero] at hdet
        have hk01 := left_ne_zero_of_mul hdet; have hk10 := right_ne_zero_of_mul hdet
        have ha_neg1 : a = -1 := add_eq_zero_iff_eq_neg.mp ((mul_eq_zero.mp
          (by linear_combination h01 : (a + 1) * k₁.val 0 1 = 0)).resolve_right hk01)
        subst ha_neg1
        obtain ⟨s, hs_sq⟩ := IsAlgClosed.exists_pow_nat_eq (k₁.val 0 1 / k₁.val 1 0) zero_lt_two
        have hs0 : s ≠ 0 := fun hz ↦ div_ne_zero hk01 hk10 (by rw [← hs_sq, hz]; ring)
        let D := diagGL s⁻¹ (inv_ne_zero hs0)
        have hD_k : D * k₁ * D⁻¹ = Matrix.GeneralLinearGroup.scalar (Fin 2)
            (Units.mk0 (s * k₁.val 1 0) (mul_ne_zero hs0 hk10)) * swapGL := by
          refine gl_conj_eq D k₁ _ ?_
          rw [gl_mul_eq (Matrix.GeneralLinearGroup.scalar _ _) swapGL,
            diagGL_val, swapGL_val, scalar_mul_of, mat2_mul]
          conv_lhs => rw [mat2_eta k₁.val, hk00, hk11, mat2_mul]
          have hsq : k₁.val 0 1 = s ^ 2 * k₁.val 1 0 := by rw [hs_sq, div_mul_cancel₀ _ hk10]
          refine mat2_eq (by dsimp; ring) (by dsimp; rw [hsq]; field_simp; ring)
            (by dsimp; field_simp; ring) (by dsimp; ring)
        have hD_g : D * (u * g * u⁻¹) * D⁻¹ = Matrix.GeneralLinearGroup.scalar (Fin 2) c₁ *
            diagGL (-1 : K) (neg_ne_zero.mpr one_ne_zero) := by
          calc D * (u * g * u⁻¹) * D⁻¹
              = D * (Matrix.GeneralLinearGroup.scalar (Fin 2) c₁ * diagGL (-1 : K) ha) * D⁻¹ := by
                  rw [hgu]
            _ = Matrix.GeneralLinearGroup.scalar (Fin 2) c₁ * D * diagGL (-1 : K) ha * D⁻¹ := by
                  rw [← mul_assoc D, ← scalar_mul_comm c₁ D]
            _ = Matrix.GeneralLinearGroup.scalar (Fin 2) c₁ * (D * diagGL (-1 : K) ha * D⁻¹) := by
                  simp only [mul_assoc]
            _ = _ := by
                  congr 1; refine gl_conj_eq D (diagGL (-1 : K) ha) _ ?_
                  rw [diagGL_val, diagGL_val, mat2_mul, mat2_mul]
                  refine mat2_eq ?_ ?_ ?_ ?_ <;> ring
        refine Or.inr (Or.inr (Or.inr
          ⟨((yauTwistConjEquiv (D * u) g k hcomm).trans (yauTwistLieCast
            (congrArg LieEquiv.toLieHom (by
              rw [show D * u * g * (D * u)⁻¹ = D * (u * g * u⁻¹) * D⁻¹ by group, hD_g,
                slFinTwoAd_scalar_mul]))
            (congrArg LieEquiv.toLieHom (by
              rw [show D * u * k * (D * u)⁻¹ = D * k₁ * D⁻¹ by simp [hk₁_def]; group, hD_k,
                slFinTwoAd_scalar_mul])))).trans (simple3DL4EquivYauTwist h2).symm⟩))
  · obtain ⟨k₁, hk₁_def⟩ : ∃ k₁, k₁ = u * k * u⁻¹ := ⟨_, rfl⟩
    have hk₁_comm : ∀ X, slFinTwoAd (unipotentGL 1) (slFinTwoAd k₁ X) =
        slFinTwoAd k₁ (slFinTwoAd (unipotentGL 1) X) := fun X ↦ by
      simpa [hk₁_def, hgu, slFinTwoAd_scalar_mul] using slFinTwoAd_conj_comm u g k hcomm X
    obtain ⟨d, hd | hd, hmul⟩ := gl_comm_scalar_pm_one h2 hk₁_comm
    · have hmat := unipotentGL_comm_mat k₁ d hmul
      have h00 : k₁.val 0 0 + k₁.val 1 0 = (d : K) * k₁.val 0 0 := by
        simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) K ↦ M 0 0) hmat
      have h01 : k₁.val 0 1 + k₁.val 1 1 = (d : K) * (k₁.val 0 0 + k₁.val 0 1) := by
        simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) K ↦ M 0 1) hmat
      rw [hd] at h00 h01
      have hk10 : k₁.val 1 0 = 0 := by linear_combination h00
      have hk11 : k₁.val 1 1 = k₁.val 0 0 := by linear_combination h01
      have hdet := Matrix.GeneralLinearGroup.det_ne_zero k₁
      rw [Matrix.det_fin_two, hk10, mul_zero, sub_zero] at hdet
      have hk00 := left_ne_zero_of_mul hdet; let a := k₁.val 0 1 / k₁.val 0 0
      have hk₁_eq : k₁ = Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 (k₁.val 0 0) hk00) *
          unipotentGL a := Units.ext <| by
        rw [gl_mul_eq (Matrix.GeneralLinearGroup.scalar _ _), unipotentGL_val, scalar_mul_of]
        conv_lhs => rw [mat2_eta k₁.val, hk10, hk11]
        refine mat2_eq (by dsimp; ring) (by dsimp only [Units.val_mk0, a]; field_simp)
          (by dsimp; ring) (by dsimp; ring)
      refine Or.inr (Or.inr (Or.inl ⟨a,
        ⟨((yauTwistConjEquiv u g k hcomm).trans (yauTwistLieCast
          (congrArg LieEquiv.toLieHom (by rw [hgu, slFinTwoAd_scalar_mul]))
          (congrArg LieEquiv.toLieHom (by
            rw [← hk₁_def, hk₁_eq, slFinTwoAd_scalar_mul])))).trans
          (simple3DL3EquivYauTwist h2 a).symm⟩⟩))
    · exfalso
      have hmat := unipotentGL_comm_mat k₁ d hmul
      have h10 : k₁.val 1 0 = (d : K) * k₁.val 1 0 := by
        simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) K ↦ M 1 0) hmat
      have h00 : k₁.val 0 0 + k₁.val 1 0 = (d : K) * k₁.val 0 0 := by
        simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) K ↦ M 0 0) hmat
      rw [hd] at h10 h00
      have hk10 : k₁.val 1 0 = 0 := (mul_eq_zero.mp
        (by linear_combination h10 : (2 : K) * k₁.val 1 0 = 0)).resolve_left h2
      have hk00 : k₁.val 0 0 = 0 := (mul_eq_zero.mp
        (by linear_combination h00 - hk10 : (2 : K) * k₁.val 0 0 = 0)).resolve_left h2
      exact Matrix.GeneralLinearGroup.det_ne_zero k₁ (by rw [Matrix.det_fin_two, hk00, hk10]; simp)

private noncomputable def untwistYauEquiv {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    (B : BiHomAlgebra K L) [B.IsRegular] [B.IsBiHomLieAlgebra] [Invertible (2 : K)] :
    let _ := toLieRing B
    let _ := toLieAlgebra B
    BiHomAlgebraEquiv B
      (yauTwistLie (leftTwistLieEquiv B).toLieHom (rightTwistLieEquiv B).toLieHom
        (fun x ↦ UntwistedLie.ext (B.comm_twist x.val))) :=
  let _ := toLieRing B
  let _ := toLieAlgebra B
  { toLinearEquiv := (UntwistedLie.linearEquiv B).symm
    map_leftTwist' := fun _ ↦ rfl
    map_rightTwist' := fun _ ↦ rfl
    map_mul' := fun x y ↦ UntwistedLie.ext (B.untwistBracket_leftTwist_rightTwist x y).symm }

private def yauTwistTransferEquiv {K L₁ L₂ : Type*} [Field K] [LieRing L₁] [LieAlgebra K L₁]
    [LieRing L₂] [LieAlgebra K L₂] (e : L₁ ≃ₗ⁅K⁆ L₂) (α₁ β₁ : L₁ ≃ₗ⁅K⁆ L₁)
    (hcomm : ∀ x : L₁, α₁ (β₁ x) = β₁ (α₁ x)) :
    BiHomAlgebraEquiv (yauTwistLie α₁.toLieHom β₁.toLieHom hcomm)
      (yauTwistLie ((e.symm.trans α₁).trans e).toLieHom
        ((e.symm.trans β₁).trans e).toLieHom (fun x ↦ by simp [hcomm])) where
  toLinearEquiv := e.toLinearEquiv
  map_leftTwist' _ := by simp
  map_rightTwist' _ := by simp
  map_mul' x y := by
    change e ⁅α₁ x, β₁ y⁆ = ⁅e (α₁ (e.symm (e x))), e (β₁ (e.symm (e y)))⁆
    simp [LieEquiv.map_lie]

/-- Every regular simple `3`-dimensional multiplicative BiHom-Lie algebra over an algebraically
closed field of characteristic zero is isomorphic to one of `simple3DL1 a b` (`a ≠ 0, b ≠ 0`),
`simple3DL2`, `simple3DL3 a`, or `simple3DL4`. -/
theorem exists_bihomAlgebraEquiv_simple3D {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [AddCommGroup L] [Module K L] (B : BiHomAlgebra K L) [B.IsRegular] [B.IsBiHomLieAlgebra]
    [B.IsSimple] (hdim : Module.finrank K L = 3) :
    (∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧ Nonempty (BiHomAlgebraEquiv B (simple3DL1 a b))) ∨
    Nonempty (BiHomAlgebraEquiv B simple3DL2) ∨
    (∃ a : K, Nonempty (BiHomAlgebraEquiv B (simple3DL3 a))) ∨
    Nonempty (BiHomAlgebraEquiv B simple3DL4) := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero; let _ : Invertible (2 : K) := invertibleOfNonzero h2
  let _ := toLieRing B; let _ := toLieAlgebra B
  obtain ⟨e⟩ := LieAlgebra.nonempty_lieEquiv_slFinTwo
    ((UntwistedLie.linearEquiv B).finrank_eq.trans hdim) (IsSimple.liePerfect_toLieAlgebra B)
  let φ₁ : sl (Fin 2) K ≃ₗ⁅K⁆ sl (Fin 2) K := (e.symm.trans (leftTwistLieEquiv B)).trans e
  let φ₂ : sl (Fin 2) K ≃ₗ⁅K⁆ sl (Fin 2) K := (e.symm.trans (rightTwistLieEquiv B)).trans e
  obtain ⟨g, hg⟩ := slFinTwo_lieEquiv_eq_ad h2 φ₁
  obtain ⟨k, hk⟩ := slFinTwo_lieEquiv_eq_ad h2 φ₂
  have hcomm : ∀ X : sl (Fin 2) K, slFinTwoAd g (slFinTwoAd k X) =
      slFinTwoAd k (slFinTwoAd g X) := fun X ↦ by
    rw [← hg, ← hk]; apply e.symm.injective; apply UntwistedLie.ext
    simp [φ₁, φ₂, B.comm_twist]
  let e₀ : BiHomAlgebraEquiv B
      (yauTwistLie (slFinTwoAd g).toLieHom (slFinTwoAd k).toLieHom hcomm) :=
    ((untwistYauEquiv B).trans (yauTwistTransferEquiv e (leftTwistLieEquiv B)
      (rightTwistLieEquiv B) (fun x ↦ UntwistedLie.ext (B.comm_twist x.val)))).trans
      (yauTwistLieCast (congrArg LieEquiv.toLieHom hg) (congrArg LieEquiv.toLieHom hk))
  rcases exists_yauTwist_equiv_simple3D h2 g k hcomm with
    ⟨a, b, ha, hb, ⟨e₁⟩⟩ | ⟨⟨e₂⟩⟩ | ⟨a, ⟨e₃⟩⟩ | ⟨⟨e₄⟩⟩
  · exact Or.inl ⟨a, b, ha, hb, ⟨e₀.trans e₁⟩⟩
  · exact Or.inr (Or.inl ⟨e₀.trans e₂⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨a, ⟨e₀.trans e₃⟩⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨e₀.trans e₄⟩))

end Classification

/-! ### 4. Fixed-Point Submodules, Pairwise Separation, and Nijenhuis Classification -/

section InvariantsAndNijenhuis

/-- When `a = 1` and `b = 1`, the joint fixed-point subspace of `simple3DL1 a b` is `⊤`. -/
theorem fixedSubmodule_simple3DL1_eq_top {K : Type*} [Field K] {a b : K} (ha : a = 1)
    (hb : b = 1) : (simple3DL1 a b).fixedSubmodule = ⊤ := by
  ext x; simp only [Submodule.mem_top, iff_true, mem_fixedSubmodule_iff,
    simple3DL1_leftTwist, simple3DL1_rightTwist, ha, hb, one_mul, inv_one]
  exact ⟨vec3_ext rfl rfl rfl, vec3_ext rfl rfl rfl⟩

private lemma field_fix_pair {K : Type*} [Field K] {c : K} (hc : c ≠ 1) {u v : K}
    (hu : c * u = u) (hv : c⁻¹ * v = v) : u = 0 ∧ v = 0 := by
  refine ⟨(mul_eq_zero.mp (by linear_combination hu : (c - 1) * u = 0)).resolve_left
    (sub_ne_zero.mpr hc), ?_⟩
  by_cases hc0 : c = 0
  · simpa [hc0] using hv.symm
  · exact (mul_eq_zero.mp (by linear_combination hv : (c⁻¹ - 1) * v = 0)).resolve_left
      (sub_ne_zero.mpr fun h ↦ hc (by rw [← inv_inv c, h, inv_one]))

/-- When `a ≠ 1` or `b ≠ 1`, the joint fixed-point subspace of `simple3DL1 a b` is the
`1`-dimensional span of `![1, 0, 0]`. -/
theorem fixedSubmodule_simple3DL1_eq_span {K : Type*} [Field K] {a b : K} (hab : a ≠ 1 ∨ b ≠ 1) :
    (simple3DL1 a b).fixedSubmodule = Submodule.span K ({![1, 0, 0]} : Set (Fin 3 → K)) := by
  ext x; rw [mem_fixedSubmodule_iff, Submodule.mem_span_singleton]
  refine ⟨fun ⟨hL, hR⟩ ↦ ?_, fun ⟨c, hc⟩ ↦ by subst hc; simp⟩
  have hx12 : x 1 = 0 ∧ x 2 = 0 := by
    rcases hab with ha | hb
    · exact field_fix_pair ha (by simpa using congrFun hL 1) (by simpa using congrFun hL 2)
    · exact field_fix_pair hb (by simpa using congrFun hR 1) (by simpa using congrFun hR 2)
  exact ⟨x 0, vec3_ext (by simp) (by simp [hx12.1]) (by simp [hx12.2])⟩

/-- The joint fixed-point subspace of `simple3DL2` is the span of `![1, 0, 0]`. -/
theorem fixedSubmodule_simple3DL2 {K : Type*} [CommRing K] :
    (simple3DL2 (K := K)).fixedSubmodule = Submodule.span K ({![1, 0, 0]} : Set (Fin 3 → K)) := by
  ext x; rw [mem_fixedSubmodule_iff, Submodule.mem_span_singleton]
  refine ⟨fun ⟨_, hR⟩ ↦ ⟨x 0, vec3_ext (by simp) ?_ ?_⟩, fun ⟨c, hc⟩ ↦ by subst hc; simp⟩
  · have hR0 : x 0 + x 1 = x 0 := by simpa using congrFun hR 0
    simp [show x 1 = 0 by linear_combination hR0]
  · have hR1 : x 1 + x 2 = x 1 := by simpa using congrFun hR 1
    simp [show x 2 = 0 by linear_combination hR1]

/-- The joint fixed-point subspace of `simple3DL3 a` is the span of `![1, 0, 0]`. -/
theorem fixedSubmodule_simple3DL3 {K : Type*} [Field K] (a : K) :
    (simple3DL3 a).fixedSubmodule = Submodule.span K ({![1, 0, 0]} : Set (Fin 3 → K)) := by
  ext x; rw [mem_fixedSubmodule_iff, Submodule.mem_span_singleton]
  refine ⟨fun ⟨hL, _⟩ ↦ ⟨x 0, vec3_ext (by simp) ?_ ?_⟩, fun ⟨c, hc⟩ ↦ by subst hc; simp⟩
  · have hL0 : x 0 + x 1 = x 0 := by simpa using congrFun hL 0
    simp [show x 1 = 0 by linear_combination hL0]
  · have hL1 : x 1 + x 2 = x 1 := by simpa using congrFun hL 1
    simp [show x 2 = 0 by linear_combination hL1]

/-- When `(2 : K) ≠ 0`, the joint fixed-point subspace of `simple3DL4` is `⊥`. -/
theorem fixedSubmodule_simple3DL4 {K : Type*} [CommRing K] (h2 : (2 : K) ≠ 0)
    [NoZeroDivisors K] : (simple3DL4 (K := K)).fixedSubmodule = ⊥ := by
  ext x; rw [mem_fixedSubmodule_iff, Submodule.mem_bot]
  refine ⟨fun ⟨hL, hR⟩ ↦ vec3_ext
    ((mul_eq_zero.mp (by
      have h0 : -x 0 = x 0 := by simpa using congrFun hR 0
      linear_combination -h0 : (2 : K) * x 0 = 0)).resolve_left h2)
    ((mul_eq_zero.mp (by
      have h1 : -x 1 = x 1 := by simpa using congrFun hL 1
      linear_combination -h1 : (2 : K) * x 1 = 0)).resolve_left h2)
    ((mul_eq_zero.mp (by
      have h2' : -x 2 = x 2 := by simpa using congrFun hL 2
      linear_combination -h2' : (2 : K) * x 2 = 0)).resolve_left h2),
    fun h ↦ by subst h; simp⟩

private lemma not_equiv_simple3DL4 {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (B : BiHomAlgebra K (Fin 3 → K)) (hmem : ![1, 0, 0] ∈ B.fixedSubmodule) :
    IsEmpty (BiHomAlgebraEquiv B (simple3DL4 (K := K))) := ⟨fun e ↦
  (e.fixedSubmodule_ne_bot fun hbot ↦ one_ne_zero (congrFun
    ((Submodule.mem_bot K).mp (hbot ▸ hmem) : (![1, 0, 0] : Fin 3 → K) = 0) 0))
    (fixedSubmodule_simple3DL4 h2)⟩

private lemma equiv_ker_sq_sub_id_left' {K L₁ L₂ : Type*} [CommRing K]
    [AddCommGroup L₁] [Module K L₁] [AddCommGroup L₂] [Module K L₂]
    {B₁ : BiHomAlgebra K L₁} {B₂ : BiHomAlgebra K L₂} (e : BiHomAlgebraEquiv B₁ B₂)
    (h : ∀ x : L₁, B₁.leftTwist (B₁.leftTwist x - x) = B₁.leftTwist x - x → B₁.leftTwist x = x)
    (y : L₂) (hy : B₂.leftTwist (B₂.leftTwist y - y) = B₂.leftTwist y - y) :
    B₂.leftTwist y = y := by
  apply e.symm.toLinearEquiv.injective
  change e.symm (B₂.leftTwist y) = e.symm y
  rw [e.symm.map_leftTwist]; apply h
  apply e.toLinearEquiv.injective
  change e (B₁.leftTwist (B₁.leftTwist (e.symm y) - e.symm y)) =
    e (B₁.leftTwist (e.symm y) - e.symm y)
  have hsub : ∀ x y : L₁, e (x - y) = e x - e y := e.toLinearEquiv.map_sub
  rw [e.map_leftTwist, hsub, e.map_leftTwist, e.apply_symm_apply, hy]

private lemma equiv_ker_sq_sub_id_right {K L₁ L₂ : Type*} [CommRing K]
    [AddCommGroup L₁] [Module K L₁] [AddCommGroup L₂] [Module K L₂]
    {B₁ : BiHomAlgebra K L₁} {B₂ : BiHomAlgebra K L₂} (e : BiHomAlgebraEquiv B₁ B₂)
    (h : ∀ x : L₁, B₁.rightTwist (B₁.rightTwist x - x) = B₁.rightTwist x - x →
      B₁.rightTwist x = x)
    (y : L₂) (hy : B₂.rightTwist (B₂.rightTwist y - y) = B₂.rightTwist y - y) :
    B₂.rightTwist y = y := by
  apply e.symm.toLinearEquiv.injective
  change e.symm (B₂.rightTwist y) = e.symm y
  rw [e.symm.map_rightTwist]; apply h
  apply e.toLinearEquiv.injective
  change e (B₁.rightTwist (B₁.rightTwist (e.symm y) - e.symm y)) =
    e (B₁.rightTwist (e.symm y) - e.symm y)
  have hsub : ∀ x y : L₁, e (x - y) = e x - e y := e.toLinearEquiv.map_sub
  rw [e.map_rightTwist, hsub, e.map_rightTwist, e.apply_symm_apply, hy]

private lemma field_sq_sub_id {K : Type*} [Field K] (c u : K)
    (h : c * (c * u - u) = c * u - u) : c * u = u := by
  rcases mul_eq_zero.mp (by linear_combination h : (c - 1) * (c * u - u) = 0) with h1 | h2
  · rw [sub_eq_zero.mp h1, one_mul]
  · exact sub_eq_zero.mp h2

/-- No algebra `simple3DL1 a b` is isomorphic to `simple3DL2`. -/
theorem not_isomorphic_simple3DL1_simple3DL2 {K : Type*} [Field K] (a b : K) :
    IsEmpty (BiHomAlgebraEquiv (simple3DL1 a b) (simple3DL2 (K := K))) := ⟨fun e ↦ by
  have hfix := equiv_ker_sq_sub_id_right e (fun x hx ↦ by
    simp only [simple3DL1_rightTwist, Pi.sub_apply] at hx ⊢
    exact vec3_ext rfl (field_sq_sub_id b (x 1) (congrFun hx 1))
      (field_sq_sub_id b⁻¹ (x 2) (congrFun hx 2))) ![0, 1, 0] (by simp)
  simpa using congrFun hfix 0⟩

/-- No algebra `simple3DL1 a b` is isomorphic to `simple3DL3 a'`. -/
theorem not_isomorphic_simple3DL1_simple3DL3 {K : Type*} [Field K] (a b a' : K) :
    IsEmpty (BiHomAlgebraEquiv (simple3DL1 a b) (simple3DL3 a')) := ⟨fun e ↦ by
  have hfix := equiv_ker_sq_sub_id_left' e (fun x hx ↦ by
    simp only [simple3DL1_leftTwist, Pi.sub_apply] at hx ⊢
    exact vec3_ext rfl (field_sq_sub_id a (x 1) (congrFun hx 1))
      (field_sq_sub_id a⁻¹ (x 2) (congrFun hx 2))) ![0, 1, 0] (by simp)
  simpa using congrFun hfix 0⟩

/-- When `(2 : K) ≠ 0`, no algebra `simple3DL1 a b` is isomorphic to `simple3DL4`. -/
theorem not_isomorphic_simple3DL1_simple3DL4 {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (a b : K) : IsEmpty (BiHomAlgebraEquiv (simple3DL1 a b) (simple3DL4 (K := K))) :=
  not_equiv_simple3DL4 h2 _ (by rw [mem_fixedSubmodule_iff]; simp)

/-- No algebra `simple3DL2` is isomorphic to `simple3DL3 a`. -/
theorem not_isomorphic_simple3DL2_simple3DL3 {K : Type*} [Field K] (a : K) :
    IsEmpty (BiHomAlgebraEquiv (simple3DL2 (K := K)) (simple3DL3 a)) := ⟨fun e ↦ by
  have hfix : (simple3DL3 a).leftTwist ![0, 1, 0] = ![0, 1, 0] :=
    e.symm.toLinearEquiv.injective (by
      change e.symm ((simple3DL3 a).leftTwist ![0, 1, 0]) = e.symm ![0, 1, 0]
      rw [e.symm.map_leftTwist]; rfl)
  simpa using congrFun hfix 0⟩

/-- When `(2 : K) ≠ 0`, `simple3DL2` is not isomorphic to `simple3DL4`. -/
theorem not_isomorphic_simple3DL2_simple3DL4 {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    IsEmpty (BiHomAlgebraEquiv (simple3DL2 (K := K)) (simple3DL4 (K := K))) :=
  not_equiv_simple3DL4 h2 _ (by rw [mem_fixedSubmodule_iff]; simp)

/-- When `(2 : K) ≠ 0`, no algebra `simple3DL3 a` is isomorphic to `simple3DL4`. -/
theorem not_isomorphic_simple3DL3_simple3DL4 {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (a : K) :
    IsEmpty (BiHomAlgebraEquiv (simple3DL3 a) (simple3DL4 (K := K))) :=
  not_equiv_simple3DL4 h2 _ (by rw [mem_fixedSubmodule_iff]; simp)

/-- Explicit isomorphism `simple3DL1 a b ≃ simple3DL1 a⁻¹ b⁻¹` for nonzero `a, b`. -/
def simple3DL1EquivInv {K : Type*} [Field K] {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    BiHomAlgebraEquiv (simple3DL1 a b) (simple3DL1 a⁻¹ b⁻¹) where
  toLinearEquiv :=
    { toFun := fun x ↦ ![-x 0, x 2, x 1]
      invFun := fun y ↦ ![-y 0, y 2, y 1]
      left_inv := by intro _; exact vec3_ext (neg_neg _) rfl rfl
      right_inv := by intro _; exact vec3_ext (neg_neg _) rfl rfl
      map_add' := by intro _ _; exact vec3_ext (by dsimp; ring) rfl rfl
      map_smul' := by intro _ _; exact vec3_ext (by dsimp; ring) rfl rfl }
  map_leftTwist' x := by dsimp; rw [simple3DL1_leftTwist, simple3DL1_leftTwist, inv_inv]; rfl
  map_rightTwist' x := by dsimp; rw [simple3DL1_rightTwist, simple3DL1_rightTwist, inv_inv]; rfl
  map_mul' x y := by
    rw [simple3DL1_mul, simple3DL1_mul]; dsimp; rw [inv_inv, inv_inv]
    exact vec3_ext (by dsimp; field_simp; ring) (by dsimp; field_simp; ring)
      (by dsimp; field_simp; ring)

/-- Two algebras `simple3DL1 a b` and `simple3DL1 a' b'` with nonzero parameters are isomorphic
iff `(a, b) = (a', b')` or `(a, b) = (a'⁻¹, b'⁻¹)`. -/
theorem simple3DL1_equiv_iff {K : Type*} [Field K] {a b a' b' : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (ha' : a' ≠ 0) (hb' : b' ≠ 0) :
    Nonempty (BiHomAlgebraEquiv (simple3DL1 a b) (simple3DL1 a' b')) ↔
      (a = a' ∧ b = b') ∨ (a = a'⁻¹ ∧ b = b'⁻¹) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨e⟩
    have hsmul : ∀ (c : K) (x : Fin 3 → K), e (c • x) = c • e x := e.toLinearEquiv.map_smul
    have hinj : Function.Injective e := e.toLinearEquiv.injective
    let e₁ : Fin 3 → K := ![0, 1, 0]; let v : Fin 3 → K := e e₁
    have hv : v ≠ 0 := fun h ↦
      one_ne_zero (congrFun (hinj (h.trans e.toLinearEquiv.map_zero.symm)) 1)
    have hvL : (simple3DL1 a' b').leftTwist v = a • v := by
      rw [← e.map_leftTwist, show (simple3DL1 a b).leftTwist e₁ = a • e₁ by
        rw [simple3DL1_leftTwist]; refine vec3_ext ?_ ?_ ?_ <;> simp [e₁], hsmul]
    have hvR : (simple3DL1 a' b').rightTwist v = b • v := by
      rw [← e.map_rightTwist, show (simple3DL1 a b).rightTwist e₁ = b • e₁ by
        rw [simple3DL1_rightTwist]; refine vec3_ext ?_ ?_ ?_ <;> simp [e₁], hsmul]
    by_cases hv1 : v 1 ≠ 0
    · exact Or.inl ⟨(mul_right_cancel₀ hv1 (by simpa using congrFun hvL 1)).symm,
        (mul_right_cancel₀ hv1 (by simpa using congrFun hvR 1)).symm⟩
    · by_cases hv2 : v 2 ≠ 0
      · exact Or.inr ⟨(mul_right_cancel₀ hv2 (by simpa using congrFun hvL 2)).symm,
          (mul_right_cancel₀ hv2 (by simpa using congrFun hvR 2)).symm⟩
      · have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (vec3_ext h0 (not_not.mp hv1) (not_not.mp hv2))
        have ha1 : a = 1 := (mul_right_cancel₀ hv0 (by simpa using congrFun hvL 0)).symm
        have hb1 : b = 1 := (mul_right_cancel₀ hv0 (by simpa using congrFun hvR 0)).symm
        subst ha1 hb1
        have hL' : (simple3DL1 a' b').leftTwist ![0, 1, 0] = ![0, 1, 0] := by
          have h1 : (simple3DL1 (1 : K) 1).leftTwist (e.symm ![0, 1, 0]) = e.symm ![0, 1, 0] := by
            rw [simple3DL1_leftTwist, one_mul, inv_one, one_mul]; exact vec3_ext rfl rfl rfl
          calc (simple3DL1 a' b').leftTwist ![0, 1, 0]
              = (simple3DL1 a' b').leftTwist (e (e.symm ![0, 1, 0])) := by rw [e.apply_symm_apply]
            _ = e ((simple3DL1 (1 : K) 1).leftTwist (e.symm ![0, 1, 0])) :=
                  (e.map_leftTwist _).symm
            _ = ![0, 1, 0] := by rw [h1, e.apply_symm_apply]
        have hR' : (simple3DL1 a' b').rightTwist ![0, 1, 0] = ![0, 1, 0] := by
          have h1 : (simple3DL1 (1 : K) 1).rightTwist (e.symm ![0, 1, 0]) =
              e.symm ![0, 1, 0] := by
            rw [simple3DL1_rightTwist, one_mul, inv_one, one_mul]; exact vec3_ext rfl rfl rfl
          calc (simple3DL1 a' b').rightTwist ![0, 1, 0]
              = (simple3DL1 a' b').rightTwist (e (e.symm ![0, 1, 0])) := by rw [e.apply_symm_apply]
            _ = e ((simple3DL1 (1 : K) 1).rightTwist (e.symm ![0, 1, 0])) :=
                  (e.map_rightTwist _).symm
            _ = ![0, 1, 0] := by rw [h1, e.apply_symm_apply]
        have ha' : a' = 1 := by
          have := congrFun hL' 1
          simpa [simple3DL1_leftTwist] using this
        have hb' : b' = 1 := by
          have := congrFun hR' 1
          simpa [simple3DL1_rightTwist] using this
        exact Or.inl ⟨ha'.symm, hb'.symm⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨BiHomAlgebraEquiv.refl _⟩
    · exact ⟨(simple3DL1EquivInv ha' hb').symm⟩

/-- Two algebras `simple3DL3 a` and `simple3DL3 a'` are isomorphic iff `a = a'`. -/
theorem simple3DL3_equiv_iff {K : Type*} [Field K] (a a' : K) :
    Nonempty (BiHomAlgebraEquiv (simple3DL3 a) (simple3DL3 a')) ↔ a = a' := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun h ↦ h ▸ ⟨BiHomAlgebraEquiv.refl _⟩⟩
  have hsmul : ∀ (c : K) (x : Fin 3 → K), e (c • x) = c • e x := e.toLinearEquiv.map_smul
  have hsub : ∀ x y : Fin 3 → K, e (x - y) = e x - e y := e.toLinearEquiv.map_sub
  let v : Fin 3 → K := e ![0, 1, 0]
  have hL : (simple3DL3 a').leftTwist v - v = e ![1, 0, 0] := by
    rw [← e.map_leftTwist, ← hsub]; congr 1
    rw [simple3DL3_leftTwist]; refine vec3_ext ?_ ?_ ?_ <;> simp
  have hR : (simple3DL3 a').rightTwist v - v = a • e ![1, 0, 0] := by
    rw [← e.map_rightTwist, ← hsub, ← hsmul]; congr 1
    rw [simple3DL3_rightTwist]; refine vec3_ext ?_ ?_ ?_ <;> simp
  have hrel : (simple3DL3 a').rightTwist v - v = a • ((simple3DL3 a').leftTwist v - v) := by
    rw [hL, hR]
  have hvne : (simple3DL3 a').leftTwist v - v ≠ 0 := by
    rw [hL]; intro h0
    exact one_ne_zero
      (congrFun (e.toLinearEquiv.injective (h0.trans e.toLinearEquiv.map_zero.symm)) 0)
  have hv12 : v 1 ≠ 0 ∨ v 2 ≠ 0 := by
    by_contra h0; push Not at h0; exact hvne (vec3_ext (by simp [h0.1]) (by simp [h0.2]) (by simp))
  by_cases hv2 : v 2 = 0
  · have hv1 : v 1 ≠ 0 := hv12.resolve_right (not_not.mpr hv2)
    have h0 := congrFun hrel 0
    simp only [simple3DL3_rightTwist, simple3DL3_leftTwist, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, hv2, mul_zero, add_zero] at h0
    exact mul_right_cancel₀ hv1 (by linear_combination -h0)
  · have h1 := congrFun hrel 1
    simp only [simple3DL3_rightTwist, simple3DL3_leftTwist, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    exact mul_right_cancel₀ hv2 (by linear_combination -h1)

private lemma nijenhuis_eigen_triple {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    {B : BiHomAlgebra K L} {N : L →ₗ[K] L} (hN : B.IsNijenhuis N) {x y z : L}
    {cx cy cz k : K} (hx : N x = cx • x) (hy : N y = cy • y) (hz : N z = cz • z)
    (hb : B.mul x y = k • z) (hk : k ≠ 0) (hz0 : z ≠ 0) : cz = cx ∨ cz = cy := by
  have heq := hN.nijenhuis_eq x y
  simp only [hx, hy, hb, hz, map_smul, LinearMap.smul_apply, smul_smul] at heq
  rw [← add_smul, ← sub_smul, map_smul, hz, smul_smul] at heq
  have hs0 : ((cz - cx) * (cz - cy) * k) • z = 0 := by
    rw [show (cz - cx) * (cz - cy) * k = cy * (cx * k) - (cx * k + cy * k - k * cz) * cz by ring,
      sub_smul, heq, sub_self]
  rcases mul_eq_zero.mp ((mul_eq_zero.mp ((smul_eq_zero.mp hs0).resolve_right hz0)).resolve_right
    hk) with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (sub_eq_zero.mp h)

/-- Over a field with `(2 : K) ≠ 0`, a linear endomorphism `N` of `Fin 3 → K` is a Nijenhuis
operator on `simple3DL4` iff `N` is a scalar multiple of the identity. -/
theorem simple3DL4_isNijenhuis_iff {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (N : (Fin 3 → K) →ₗ[K] (Fin 3 → K)) :
    (simple3DL4 (K := K)).IsNijenhuis N ↔ ∃ c : K, N = c • LinearMap.id := by
  refine ⟨fun hN ↦ ?_, fun ⟨c, hc⟩ ↦ hc ▸ (isNijenhuis_id (simple3DL4 (K := K))).smul c⟩
  let e₀ : Fin 3 → K := ![1, 0, 0]
  let e₁ : Fin 3 → K := ![0, 1, 0]
  let e₂ : Fin 3 → K := ![0, 0, 1]
  have hNe₀ : N e₀ = (N e₀ 0) • e₀ := by
    have hL := hN.map_leftTwist e₀
    rw [show (simple3DL4 (K := K)).leftTwist e₀ = e₀ by
      rw [simple3DL4_leftTwist]; refine vec3_ext rfl ?_ ?_ <;> simp [e₀],
      simple3DL4_leftTwist] at hL
    have h1 : N e₀ 1 = -(N e₀ 1) := by simpa using congrFun hL 1
    have h2' : N e₀ 2 = -(N e₀ 2) := by simpa using congrFun hL 2
    exact vec3_ext (by simp [e₀])
      (by
        simpa [e₀] using
          (mul_eq_zero.mp (by linear_combination h1 : (2 : K) * N e₀ 1 = 0)).resolve_left h2)
      (by
        simpa [e₀] using
          (mul_eq_zero.mp (by linear_combination h2' : (2 : K) * N e₀ 2 = 0)).resolve_left h2)
  have hNe₁ : N e₁ = (N e₁ 1) • e₁ := by
    have hR := hN.map_rightTwist e₁
    rw [show (simple3DL4 (K := K)).rightTwist e₁ = e₁ by
      rw [simple3DL4_rightTwist]; refine vec3_ext ?_ rfl ?_ <;> simp [e₁],
      simple3DL4_rightTwist] at hR
    have h0 : N e₁ 0 = -(N e₁ 0) := by simpa using congrFun hR 0
    have h2' : N e₁ 2 = -(N e₁ 2) := by simpa using congrFun hR 2
    exact vec3_ext
      (by
        simpa [e₁] using
          (mul_eq_zero.mp (by linear_combination h0 : (2 : K) * N e₁ 0 = 0)).resolve_left h2)
      (by simp [e₁])
      (by
        simpa [e₁] using
          (mul_eq_zero.mp (by linear_combination h2' : (2 : K) * N e₁ 2 = 0)).resolve_left h2)
  have hNe₂ : N e₂ = (N e₂ 2) • e₂ := by
    have hL := hN.map_leftTwist e₂; have hR := hN.map_rightTwist e₂
    rw [show (simple3DL4 (K := K)).leftTwist e₂ = -e₂ by
      rw [simple3DL4_leftTwist]; refine vec3_ext ?_ ?_ ?_ <;> simp [e₂],
      map_neg, simple3DL4_leftTwist] at hL
    rw [show (simple3DL4 (K := K)).rightTwist e₂ = -e₂ by
      rw [simple3DL4_rightTwist]; refine vec3_ext ?_ ?_ ?_ <;> simp [e₂],
      map_neg, simple3DL4_rightTwist] at hR
    have h0 : -(N e₂ 0) = N e₂ 0 := by simpa using congrFun hL 0
    have h1 : -(N e₂ 1) = N e₂ 1 := by simpa using congrFun hR 1
    exact vec3_ext
      (by
        simpa [e₂] using
          (mul_eq_zero.mp (by linear_combination -h0 : (2 : K) * N e₂ 0 = 0)).resolve_left h2)
      (by
        simpa [e₂] using
          (mul_eq_zero.mp (by linear_combination -h1 : (2 : K) * N e₂ 1 = 0)).resolve_left h2)
      (by simp [e₂])
  have he0 : e₀ ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  have he1 : e₁ ≠ 0 := fun h ↦ one_ne_zero (congrFun h 1)
  have he2 : e₂ ≠ 0 := fun h ↦ one_ne_zero (congrFun h 2)
  have h2n : (-2 : K) ≠ 0 := neg_ne_zero.mpr h2
  have h201 := nijenhuis_eigen_triple hN hNe₀ hNe₁ hNe₂
    (by rw [simple3DL4_mul]; refine vec3_ext ?_ ?_ ?_ <;> simp [e₀, e₁, e₂]) h2 he2
  have h012 := nijenhuis_eigen_triple hN hNe₁ hNe₂ hNe₀
    (by rw [simple3DL4_mul]; refine vec3_ext ?_ ?_ ?_ <;> simp [e₀, e₁, e₂]) h2n he0
  have h102 := nijenhuis_eigen_triple hN hNe₀ hNe₂ hNe₁
    (by rw [simple3DL4_mul]; refine vec3_ext ?_ ?_ ?_ <;> simp [e₀, e₁, e₂]) h2n he1
  have hceq : N e₀ 0 = N e₁ 1 ∧ N e₀ 0 = N e₂ 2 := by
    rcases h201 with h20 | h21
    · rcases h012 with h | h
      · exact ⟨h, h20.symm⟩
      · rcases h102 with h' | h'
        · exact ⟨h'.symm, h⟩
        · exact ⟨(h'.trans h20).symm, h⟩
    · rcases h012 with h | h
      · exact ⟨h, h.trans h21.symm⟩
      · exact ⟨h.trans h21, h⟩
  refine ⟨N e₀ 0, LinearMap.ext fun x ↦ ?_⟩
  have hx : x = x 0 • e₀ + x 1 • e₁ + x 2 • e₂ := by
    refine vec3_ext ?_ ?_ ?_ <;> simp [e₀, e₁, e₂]
  conv_lhs => rw [hx, map_add, map_add, map_smul, map_smul, map_smul, hNe₀, hNe₁, hNe₂,
    ← hceq.1, ← hceq.2]
  refine vec3_ext ?_ ?_ ?_ <;> simp [e₀, e₁, e₂, mul_comm]

end InvariantsAndNijenhuis

end PaperLib.BiHomAlgebra
