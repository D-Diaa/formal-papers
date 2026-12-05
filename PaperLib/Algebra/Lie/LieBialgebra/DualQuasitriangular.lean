module

public import PaperLib.Algebra.Lie.LieBialgebra.Basic

/-!
# Classical Co-Yang–Baxter Equation and Dual Quasitriangular Lie Bialgebras

This module develops dual quasitriangular Lie coalgebras and Lie bialgebras over commutative rings
and fields:

1. **Classical co-Yang–Baxter equation, Majid's bracket, and weak symplectic `2`-cocycles**:
   `PaperLib.LieCoalgebra.bilinFormEquivTensorDual`, `PaperLib.LieCoalgebra.coCYBEFormFor`,
   `PaperLib.LieCoalgebra.coCYBEForm`, `PaperLib.LieCoalgebra.SatisfiesCoCYBEFor`,
   `PaperLib.LieCoalgebra.SatisfiesCoCYBE`, `PaperLib.LieCoalgebra.dualQuasitriangularBracketFor`,
   `PaperLib.LieCoalgebra.dualQuasitriangularBracket`, and
   `PaperLib.LieAlgebra.IsWeakSymplecticCocycle`.
2. **Unconditional `1`-cocycle law, Majid's characterization, and `DualQuasitriangular`**:
   skew-symmetry and alternativity (`PaperLib.LieCoalgebra.dualQuasitriangularBracket_swap`,
   `PaperLib.LieCoalgebra.dualQuasitriangularBracket_self`), left/right pairing characterizations
   (`PaperLib.LieCoalgebra.apply_dualQuasitriangularBracket_left`,
   `PaperLib.LieCoalgebra.apply_dualQuasitriangularBracket_right`,
   `PaperLib.LieCoalgebra.satisfiesCoCYBE_iff_apply_left`,
   `PaperLib.LieCoalgebra.satisfiesCoCYBE_iff_apply_right`),
   unconditional `1`-cocycle coderivation
   (`PaperLib.LieCoalgebra.cobracket_dualQuasitriangularBracket`),
   Jacobi/Leibniz and weak symplectic `2`-cocycle theorems
   (`PaperLib.LieCoalgebra.dualQuasitriangularBracket_jacobi`,
   `PaperLib.LieCoalgebra.dualQuasitriangularBracket_leibniz`,
   `PaperLib.LieCoalgebra.weak_symplectic_of_satisfiesCoCYBE`), direct `LieBialgebra` constructors
   (`PaperLib.LieCoalgebra.lieRingOfCoCYBE`, `PaperLib.LieCoalgebra.lieAlgebraOfCoCYBE`,
   `PaperLib.LieCoalgebra.lieBialgebraOfCoCYBE`), and `PaperLib.LieCoalgebra.DualQuasitriangular`.
3. **Finite-dimensional quasitriangular / dual-quasitriangular correspondence**:
   `PaperLib.LieAlgebra.rMatrixBilinForm`, `PaperLib.LieAlgebra.rMatrixBilinFormEquiv`, bracket
   duality with `LieAlgebra.rMatrixCobracket`, and equivalence between `LieAlgebra.SatisfiesCYBE`
   and `PaperLib.LieCoalgebra.SatisfiesCoCYBEFor (PaperLib.LieAlgebra.dualCobracket K L)`.
4. **Domain-authentic `[Nontrivial R]` positive and negative witnesses**:
   `PaperLib.LieCoalgebra.AffineLineDual.symplecticForm` and
   `PaperLib.LieCoalgebra.heisenbergAltForm`.

## Main declarations

* `PaperLib.LieCoalgebra.bilinFormEquivTensorDual`, `PaperLib.LieCoalgebra.coCYBEFormFor`,
  `PaperLib.LieCoalgebra.coCYBEForm`, `PaperLib.LieCoalgebra.SatisfiesCoCYBEFor`,
  `PaperLib.LieCoalgebra.SatisfiesCoCYBE`, `PaperLib.LieCoalgebra.dualQuasitriangularBracketFor`,
  `PaperLib.LieCoalgebra.dualQuasitriangularBracket`,
  `PaperLib.LieAlgebra.IsWeakSymplecticCocycle`.
* `PaperLib.LieCoalgebra.dualQuasitriangularBracket_swap`,
  `PaperLib.LieCoalgebra.dualQuasitriangularBracket_self`,
  `PaperLib.LieCoalgebra.apply_dualQuasitriangularBracket_left`,
  `PaperLib.LieCoalgebra.apply_dualQuasitriangularBracket_right`,
  `PaperLib.LieCoalgebra.satisfiesCoCYBE_iff_apply_left`,
  `PaperLib.LieCoalgebra.satisfiesCoCYBE_iff_apply_right`,
  `PaperLib.LieCoalgebra.cobracket_dualQuasitriangularBracket`,
  `PaperLib.LieCoalgebra.dualQuasitriangularBracket_jacobi`,
  `PaperLib.LieCoalgebra.dualQuasitriangularBracket_leibniz`,
  `PaperLib.LieCoalgebra.weak_symplectic_of_satisfiesCoCYBE`,
  `PaperLib.LieCoalgebra.lieRingOfCoCYBE`, `PaperLib.LieCoalgebra.lieAlgebraOfCoCYBE`,
  `PaperLib.LieCoalgebra.lieBialgebraOfCoCYBE`, `PaperLib.LieCoalgebra.DualQuasitriangular`.
* `PaperLib.LieAlgebra.rMatrixBilinForm`, `PaperLib.LieAlgebra.rMatrixBilinFormEquiv`,
  `PaperLib.LieAlgebra.dualQuasitriangularBracketFor_dualCobracket_rMatrixBilinForm_apply`,
  `PaperLib.LieAlgebra.coCYBEFormFor_dualCobracket_rMatrixBilinForm`,
  `PaperLib.LieAlgebra.satisfiesCoCYBEFor_dualCobracket_rMatrixBilinForm_iff`,
  `PaperLib.LieAlgebra.satisfiesCoCYBEFor_dualCobracket_iff`.
* `PaperLib.LieCoalgebra.AffineLineDual.symplecticForm`,
  `PaperLib.LieCoalgebra.AffineLineDual.exists_nontrivial_dualQuasitriangular`,
  `PaperLib.LieCoalgebra.heisenbergAltForm`,
  `PaperLib.LieCoalgebra.not_satisfiesCoCYBE_heisenbergAltForm`.
-/

public section

namespace PaperLib

universe u v w

open scoped TensorProduct

/-! ### 1. Classical Co-Yang–Baxter Equation, Majid's Bracket, and Weak Symplectic Cocycles -/

namespace LieCoalgebra

open _root_.LieCoalgebra

section Semiring

variable (R : Type u) (C : Type v) [CommSemiring R] [AddCommMonoid C] [Module R C]

/-- Canonical `R`-linear equivalence identifying `LinearMap.BilinForm R C` with
`Module.Dual R (C ⊗[R] C)` via `ω̃ (x ⊗ₜ y) = ω x y`. -/
def bilinFormEquivTensorDual : LinearMap.BilinForm R C ≃ₗ[R] Module.Dual R (C ⊗[R] C) :=
  TensorProduct.lift.equiv (RingHom.id R) C C R

variable {R C}

/-- Definitional unfolding of `LieCoalgebra.bilinFormEquivTensorDual`. -/
theorem bilinFormEquivTensorDual_def :
    bilinFormEquivTensorDual R C = TensorProduct.lift.equiv (RingHom.id R) C C R := by rfl

@[simp, grind =] theorem bilinFormEquivTensorDual_tmul
    (ω : LinearMap.BilinForm R C) (x y : C) :
    bilinFormEquivTensorDual R C ω (x ⊗ₜ[R] y) = ω x y := by rfl

@[simp, grind =] theorem bilinFormEquivTensorDual_symm_apply
    (φ : Module.Dual R (C ⊗[R] C)) (x y : C) :
    (bilinFormEquivTensorDual R C).symm φ x y = φ (x ⊗ₜ[R] y) := by rfl

/-- Precomposing `bilinFormEquivTensorDual R C ω` with `TensorProduct.comm R C C` flips `ω`. -/
theorem bilinFormEquivTensorDual_comm (ω : LinearMap.BilinForm R C) (t : C ⊗[R] C) :
    bilinFormEquivTensorDual R C ω (TensorProduct.comm R C C t) =
      bilinFormEquivTensorDual R C ω.flip t := by
  have h : bilinFormEquivTensorDual R C ω ∘ₗ (TensorProduct.comm R C C).toLinearMap =
      bilinFormEquivTensorDual R C ω.flip := TensorProduct.ext' fun _ _ ↦ rfl
  exact congr($h t)

/-- Classical co-Yang–Baxter trilinear expression of `ω` with respect to `δ : C →ₗ[R] C ⊗[R] C`:
`ω(x_{(1)}, y) ω(x_{(2)}, z) + ω(x, z_{(1)}) ω(y, z_{(2)}) + ω(x, y_{(1)}) ω(y_{(2)}, z)`. -/
def coCYBEFormFor (δ : C →ₗ[R] C ⊗[R] C) (ω : LinearMap.BilinForm R C) (x y z : C) : R :=
  LinearMap.mul' R R (TensorProduct.map (ω.flip y) (ω.flip z) (δ x)) +
    LinearMap.mul' R R (TensorProduct.map (ω x) (ω y) (δ z)) +
    LinearMap.mul' R R (TensorProduct.map (ω x) (ω.flip z) (δ y))

/-- Classical co-Yang–Baxter trilinear expression of `ω` on a `LieCoalgebraStruct R C`. -/
def coCYBEForm [LieCoalgebraStruct R C] (ω : LinearMap.BilinForm R C) (x y z : C) : R :=
  coCYBEFormFor (cobracket (R := R)) ω x y z

/-- Definitional unfolding of `LieCoalgebra.coCYBEFormFor`. -/
theorem coCYBEFormFor_def (δ : C →ₗ[R] C ⊗[R] C) (ω : LinearMap.BilinForm R C) (x y z : C) :
    coCYBEFormFor δ ω x y z =
      LinearMap.mul' R R (TensorProduct.map (ω.flip y) (ω.flip z) (δ x)) +
        LinearMap.mul' R R (TensorProduct.map (ω x) (ω y) (δ z)) +
        LinearMap.mul' R R (TensorProduct.map (ω x) (ω.flip z) (δ y)) := by rfl

/-- Definitional unfolding of `LieCoalgebra.coCYBEForm`. -/
theorem coCYBEForm_def [LieCoalgebraStruct R C] (ω : LinearMap.BilinForm R C) (x y z : C) :
    coCYBEForm ω x y z = coCYBEFormFor (cobracket (R := R)) ω x y z := by rfl

/-- Pure-tensor evaluation of `LieCoalgebra.coCYBEForm`. -/
theorem coCYBEForm_of_cobracket_eq_tmul [LieCoalgebraStruct R C] (ω : LinearMap.BilinForm R C)
    {x y z x₁ x₂ y₁ y₂ z₁ z₂ : C} (hx : cobracket (R := R) x = x₁ ⊗ₜ[R] x₂)
    (hy : cobracket (R := R) y = y₁ ⊗ₜ[R] y₂) (hz : cobracket (R := R) z = z₁ ⊗ₜ[R] z₂) :
    coCYBEForm ω x y z = ω x₁ y * ω x₂ z + ω x z₁ * ω y z₂ + ω x y₁ * ω y₂ z := by
  rw [coCYBEForm_def, coCYBEFormFor_def, hx, hy, hz]; rfl

@[simp, grind =] theorem coCYBEFormFor_zero_left (ω : LinearMap.BilinForm R C) (x y z : C) :
    coCYBEFormFor (0 : C →ₗ[R] C ⊗[R] C) ω x y z = 0 := by simp [coCYBEFormFor_def]

@[simp, grind =] theorem coCYBEFormFor_zero_right (δ : C →ₗ[R] C ⊗[R] C) (x y z : C) :
    coCYBEFormFor δ (0 : LinearMap.BilinForm R C) x y z = 0 := by simp [coCYBEFormFor_def]

@[simp, grind =] theorem coCYBEForm_zero [LieCoalgebraStruct R C] (x y z : C) :
    coCYBEForm (0 : LinearMap.BilinForm R C) x y z = 0 := by
  rw [coCYBEForm_def, coCYBEFormFor_zero_right]

/-- Quadratic homogeneity of `LieCoalgebra.coCYBEFormFor` under scalar multiplication of `ω`. -/
theorem coCYBEFormFor_smul (δ : C →ₗ[R] C ⊗[R] C) (c : R) (ω : LinearMap.BilinForm R C)
    (x y z : C) :
    coCYBEFormFor δ (c • ω) x y z = (c * c) * coCYBEFormFor δ ω x y z := by
  have hmul : ∀ (f g : Module.Dual R C) (t : C ⊗[R] C),
      LinearMap.mul' R R (TensorProduct.map (c • f) (c • g) t) =
        (c * c) * LinearMap.mul' R R (TensorProduct.map f g t) := fun f g t ↦ by
    rw [TensorProduct.map_smul_left, TensorProduct.map_smul_right, LinearMap.smul_apply,
      LinearMap.smul_apply, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_assoc]
  have hf : ∀ u : C, (c • ω).flip u = c • ω.flip u := fun _ ↦ rfl
  have ha : ∀ u : C, (c • ω) u = c • ω u := fun _ ↦ rfl
  rw [coCYBEFormFor_def, coCYBEFormFor_def, hf, hf, ha, ha, hmul, hmul, hmul, mul_add, mul_add]

/-- Quadratic homogeneity of `LieCoalgebra.coCYBEForm` under scalar multiplication of `ω`. -/
theorem coCYBEForm_smul [LieCoalgebraStruct R C] (c : R) (ω : LinearMap.BilinForm R C)
    (x y z : C) :
    coCYBEForm (c • ω) x y z = (c * c) * coCYBEForm ω x y z :=
  coCYBEFormFor_smul (cobracket (R := R)) c ω x y z

/-- Functoriality of `LieCoalgebra.coCYBEForm` along `φ : C →ₗ⁅R⁆ᶜ D`. -/
theorem coCYBEForm_comp_lieCoalgHom {D : Type w} [AddCommMonoid D] [Module R D]
    [LieCoalgebraStruct R C] [LieCoalgebraStruct R D] (φ : C →ₗ⁅R⁆ᶜ D)
    (ω : LinearMap.BilinForm R D) (x y z : C) :
    coCYBEForm (ω.comp (φ : C →ₗ[R] D) (φ : C →ₗ[R] D)) x y z =
      coCYBEForm ω (φ x) (φ y) (φ z) := by
  have hf : ∀ u : C,
      (ω.comp (φ : C →ₗ[R] D) (φ : C →ₗ[R] D)).flip u = (ω.flip (φ u)) ∘ₗ (φ : C →ₗ[R] D) :=
    fun _ ↦ rfl
  have ha : ∀ u : C,
      (ω.comp (φ : C →ₗ[R] D) (φ : C →ₗ[R] D)) u = (ω (φ u)) ∘ₗ (φ : C →ₗ[R] D) := fun _ ↦ rfl
  simp only [coCYBEForm_def, coCYBEFormFor_def, hf, ha, φ.map_cobracket, TensorProduct.map_map]

/-- Classical co-Yang–Baxter predicate with respect to `δ : C →ₗ[R] C ⊗[R] C`. -/
def SatisfiesCoCYBEFor (δ : C →ₗ[R] C ⊗[R] C) (ω : LinearMap.BilinForm R C) : Prop :=
  ∀ x y z : C, coCYBEFormFor δ ω x y z = 0

/-- Classical co-Yang–Baxter predicate on a `LieCoalgebraStruct R C`. -/
def SatisfiesCoCYBE [LieCoalgebraStruct R C] (ω : LinearMap.BilinForm R C) : Prop :=
  SatisfiesCoCYBEFor (cobracket (R := R)) ω

/-- Definitional unfolding of `LieCoalgebra.SatisfiesCoCYBEFor`. -/
theorem satisfiesCoCYBEFor_def (δ : C →ₗ[R] C ⊗[R] C) (ω : LinearMap.BilinForm R C) :
    SatisfiesCoCYBEFor δ ω = (∀ x y z : C, coCYBEFormFor δ ω x y z = 0) := by rfl

/-- Definitional unfolding of `LieCoalgebra.SatisfiesCoCYBE`. -/
theorem satisfiesCoCYBE_def [LieCoalgebraStruct R C] (ω : LinearMap.BilinForm R C) :
    SatisfiesCoCYBE (C := C) ω = SatisfiesCoCYBEFor (cobracket (R := R)) ω := by rfl

@[grind =] theorem satisfiesCoCYBEFor_iff {δ : C →ₗ[R] C ⊗[R] C}
    {ω : LinearMap.BilinForm R C} :
    SatisfiesCoCYBEFor δ ω ↔ ∀ x y z : C, coCYBEFormFor δ ω x y z = 0 := Iff.rfl

@[grind =] theorem satisfiesCoCYBE_iff [LieCoalgebraStruct R C]
    {ω : LinearMap.BilinForm R C} :
    SatisfiesCoCYBE ω ↔ ∀ x y z : C, coCYBEForm ω x y z = 0 := Iff.rfl

/-- The zero bilinear form satisfies `SatisfiesCoCYBEFor δ`. -/
theorem satisfiesCoCYBEFor_zero (δ : C →ₗ[R] C ⊗[R] C) :
    SatisfiesCoCYBEFor δ (0 : LinearMap.BilinForm R C) := fun _ _ _ ↦ by simp

/-- The zero bilinear form satisfies `SatisfiesCoCYBE`. -/
theorem satisfiesCoCYBE_zero [LieCoalgebraStruct R C] :
    SatisfiesCoCYBE (0 : LinearMap.BilinForm R C) := fun _ _ _ ↦ by simp

/-- Scalar multiples preserve `LieCoalgebra.SatisfiesCoCYBEFor`. -/
theorem SatisfiesCoCYBEFor.smul {δ : C →ₗ[R] C ⊗[R] C} {ω : LinearMap.BilinForm R C}
    (h : SatisfiesCoCYBEFor δ ω) (c : R) : SatisfiesCoCYBEFor δ (c • ω) := fun x y z ↦ by
  rw [coCYBEFormFor_smul, h x y z, mul_zero]

/-- Scalar multiples preserve `LieCoalgebra.SatisfiesCoCYBE`. -/
theorem SatisfiesCoCYBE.smul [LieCoalgebraStruct R C] {ω : LinearMap.BilinForm R C}
    (h : SatisfiesCoCYBE ω) (c : R) : SatisfiesCoCYBE (c • ω) := SatisfiesCoCYBEFor.smul h c

/-- On an abelian Lie coalgebra, every bilinear form satisfies `SatisfiesCoCYBE`. -/
theorem satisfiesCoCYBE_of_isAbelian [LieCoalgebraStruct R C] [IsAbelian R C]
    (ω : LinearMap.BilinForm R C) : SatisfiesCoCYBE ω := fun _ _ _ ↦ by
  simp [coCYBEFormFor_def, IsAbelian.cobracket_eq_zero]

/-- Pulling back a solution of `SatisfiesCoCYBE` along `φ : C →ₗ⁅R⁆ᶜ D` preserves it. -/
theorem SatisfiesCoCYBE.comp_lieCoalgHom {D : Type w} [AddCommMonoid D] [Module R D]
    [LieCoalgebraStruct R C] [LieCoalgebraStruct R D] (φ : C →ₗ⁅R⁆ᶜ D)
    {ω : LinearMap.BilinForm R D} (h : SatisfiesCoCYBE ω) :
    SatisfiesCoCYBE (ω.comp (φ : C →ₗ[R] D) (φ : C →ₗ[R] D)) := by
  rw [satisfiesCoCYBE_iff]; intro x y z; rw [coCYBEForm_comp_lieCoalgHom]; exact h (φ x) (φ y) (φ z)

/-- **Majid's dual quasitriangular bracket** `(id ⊗ ω(-, y))(δ x) + (id ⊗ ω(x, -))(δ y)` for
`δ : C →ₗ[R] C ⊗[R] C` and `ω : LinearMap.BilinForm R C`. -/
def dualQuasitriangularBracketFor (δ : C →ₗ[R] C ⊗[R] C) (ω : LinearMap.BilinForm R C) :
    C →ₗ[R] C →ₗ[R] C where
  toFun x :=
    { toFun := fun y ↦
        TensorProduct.rid R C (TensorProduct.map LinearMap.id (ω.flip y) (δ x)) +
          TensorProduct.rid R C (TensorProduct.map LinearMap.id (ω x) (δ y))
      map_add' := fun _ _ ↦ by
        simp only [map_add, TensorProduct.map_add_right, LinearMap.add_apply]; abel
      map_smul' := fun _ _ ↦ by
        simp only [map_smul, TensorProduct.map_smul_right, LinearMap.smul_apply,
          RingHom.id_apply, smul_add] }
  map_add' _ _ := LinearMap.ext fun _ ↦ by
    simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, map_add,
      TensorProduct.map_add_right]; abel
  map_smul' _ _ := LinearMap.ext fun _ ↦ by
    simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, map_smul,
      TensorProduct.map_smul_right, RingHom.id_apply, smul_add]

/-- **Majid's dual quasitriangular bracket** `[x, y]_ω = x_{(1)} ω(x_{(2)}, y) + y_{(1)} ω(x,
y_{(2)})` on a `LieCoalgebraStruct R C`. -/
def dualQuasitriangularBracket [LieCoalgebraStruct R C] (ω : LinearMap.BilinForm R C) :
    C →ₗ[R] C →ₗ[R] C :=
  dualQuasitriangularBracketFor (cobracket (R := R)) ω

/-- Definitional unfolding of `LieCoalgebra.dualQuasitriangularBracketFor`. -/
theorem dualQuasitriangularBracketFor_def (δ : C →ₗ[R] C ⊗[R] C) (ω : LinearMap.BilinForm R C)
    (x y : C) :
    dualQuasitriangularBracketFor δ ω x y =
      TensorProduct.rid R C (TensorProduct.map LinearMap.id (ω.flip y) (δ x)) +
        TensorProduct.rid R C (TensorProduct.map LinearMap.id (ω x) (δ y)) := by rfl

@[simp, grind =] theorem dualQuasitriangularBracketFor_apply (δ : C →ₗ[R] C ⊗[R] C)
    (ω : LinearMap.BilinForm R C) (x y : C) :
    dualQuasitriangularBracketFor δ ω x y =
      TensorProduct.rid R C (TensorProduct.map LinearMap.id (ω.flip y) (δ x)) +
        TensorProduct.rid R C (TensorProduct.map LinearMap.id (ω x) (δ y)) := by rfl

/-- Definitional unfolding of `LieCoalgebra.dualQuasitriangularBracket`. -/
theorem dualQuasitriangularBracket_def [LieCoalgebraStruct R C] (ω : LinearMap.BilinForm R C) :
    dualQuasitriangularBracket (C := C) ω =
      dualQuasitriangularBracketFor (cobracket (R := R)) ω := by rfl

@[simp, grind =] theorem dualQuasitriangularBracket_apply [LieCoalgebraStruct R C]
    (ω : LinearMap.BilinForm R C) (x y : C) :
    dualQuasitriangularBracket ω x y =
      TensorProduct.rid R C (TensorProduct.map LinearMap.id (ω.flip y) (cobracket x)) +
        TensorProduct.rid R C (TensorProduct.map LinearMap.id (ω x) (cobracket y)) := by rfl

/-- Pure-tensor evaluation of `dualQuasitriangularBracket` on `cobracket x = a ⊗ₜ b` and
`cobracket y = c ⊗ₜ d`. -/
theorem dualQuasitriangularBracket_apply_of_cobracket_eq_tmul [LieCoalgebraStruct R C]
    (ω : LinearMap.BilinForm R C) {x y a b c d : C}
    (hx : cobracket (R := R) x = a ⊗ₜ[R] b) (hy : cobracket (R := R) y = c ⊗ₜ[R] d) :
    dualQuasitriangularBracket ω x y = ω b y • a + ω x d • c := by
  rw [dualQuasitriangularBracket_apply, hx, hy]; rfl

/-- Vanishing of `dualQuasitriangularBracket` at `ω = 0`. -/
theorem dualQuasitriangularBracket_zero [LieCoalgebraStruct R C] :
    dualQuasitriangularBracket (0 : LinearMap.BilinForm R C) = 0 := by ext; simp

/-- Additivity of `dualQuasitriangularBracketFor` in `ω`. -/
theorem dualQuasitriangularBracketFor_add (δ : C →ₗ[R] C ⊗[R] C)
    (ω₁ ω₂ : LinearMap.BilinForm R C) :
    dualQuasitriangularBracketFor δ (ω₁ + ω₂) =
      dualQuasitriangularBracketFor δ ω₁ + dualQuasitriangularBracketFor δ ω₂ := by
  ext x y; have ha : (ω₁ + ω₂) x = ω₁ x + ω₂ x := rfl
  simp only [dualQuasitriangularBracketFor_apply, LinearMap.add_apply, ha,
    TensorProduct.map_add_right, map_add]; abel

/-- Additivity of `dualQuasitriangularBracket` in `ω`. -/
theorem dualQuasitriangularBracket_add [LieCoalgebraStruct R C]
    (ω₁ ω₂ : LinearMap.BilinForm R C) :
    dualQuasitriangularBracket (ω₁ + ω₂) =
      dualQuasitriangularBracket ω₁ + dualQuasitriangularBracket ω₂ :=
  dualQuasitriangularBracketFor_add (cobracket (R := R)) ω₁ ω₂

/-- Scalar linearity of `dualQuasitriangularBracketFor` in `ω`. -/
theorem dualQuasitriangularBracketFor_smul (δ : C →ₗ[R] C ⊗[R] C) (c : R)
    (ω : LinearMap.BilinForm R C) :
    dualQuasitriangularBracketFor δ (c • ω) = c • dualQuasitriangularBracketFor δ ω := by
  ext x y; have ha : (c • ω) x = c • ω x := rfl
  simp [dualQuasitriangularBracketFor_apply, ha, TensorProduct.map_smul_right, smul_add]

/-- Scalar linearity of `dualQuasitriangularBracket` in `ω`. -/
theorem dualQuasitriangularBracket_smul [LieCoalgebraStruct R C] (c : R)
    (ω : LinearMap.BilinForm R C) :
    dualQuasitriangularBracket (c • ω) = c • dualQuasitriangularBracket ω :=
  dualQuasitriangularBracketFor_smul (cobracket (R := R)) c ω

/-- Any `φ : C →ₗ⁅R⁆ᶜ D` intertwines `dualQuasitriangularBracket` for `ω.comp φ φ` and `ω`. -/
theorem map_dualQuasitriangularBracket_comp {D : Type w} [AddCommMonoid D] [Module R D]
    [LieCoalgebraStruct R C] [LieCoalgebraStruct R D] (φ : C →ₗ⁅R⁆ᶜ D)
    (ω : LinearMap.BilinForm R D) (x y : C) :
    φ (dualQuasitriangularBracket (ω.comp (φ : C →ₗ[R] D) (φ : C →ₗ[R] D)) x y) =
      dualQuasitriangularBracket ω (φ x) (φ y) := by
  have hrid : ∀ (g : Module.Dual R D) (t : C ⊗[R] C),
      φ (TensorProduct.rid R C (TensorProduct.map LinearMap.id (g ∘ₗ (φ : C →ₗ[R] D)) t)) =
        TensorProduct.rid R D (TensorProduct.map LinearMap.id g
          (TensorProduct.map (φ : C →ₗ[R] D) (φ : C →ₗ[R] D) t)) := fun g t ↦ by
    have heq : (φ : C →ₗ[R] D) ∘ₗ (TensorProduct.rid R C).toLinearMap ∘ₗ
        TensorProduct.map LinearMap.id (g ∘ₗ (φ : C →ₗ[R] D)) =
      (TensorProduct.rid R D).toLinearMap ∘ₗ TensorProduct.map LinearMap.id g ∘ₗ
        TensorProduct.map (φ : C →ₗ[R] D) (φ : C →ₗ[R] D) := TensorProduct.ext' fun _ _ ↦ by simp
    exact congr($heq t)
  have hf : (ω.comp (φ : C →ₗ[R] D) (φ : C →ₗ[R] D)).flip y = (ω.flip (φ y)) ∘ₗ (φ : C →ₗ[R] D) :=
    rfl
  have ha : (ω.comp (φ : C →ₗ[R] D) (φ : C →ₗ[R] D)) x = (ω (φ x)) ∘ₗ (φ : C →ₗ[R] D) := rfl
  rw [dualQuasitriangularBracket_apply, map_add, hf, ha, hrid, hrid,
    dualQuasitriangularBracket_apply, φ.map_cobracket, φ.map_cobracket]

end Semiring

section Ring

variable {R : Type u} {C : Type v} [CommRing R] [AddCommGroup C] [Module R C]

@[simp, grind =] theorem coCYBEFormFor_neg (δ : C →ₗ[R] C ⊗[R] C) (ω : LinearMap.BilinForm R C)
    (x y z : C) : coCYBEFormFor δ (-ω) x y z = coCYBEFormFor δ ω x y z := by
  have h := coCYBEFormFor_smul δ (-1 : R) ω x y z
  rwa [neg_one_smul R ω, neg_mul_neg, one_mul, one_mul] at h

@[simp, grind =] theorem coCYBEForm_neg [LieCoalgebraStruct R C] (ω : LinearMap.BilinForm R C)
    (x y z : C) : coCYBEForm (-ω) x y z = coCYBEForm ω x y z :=
  coCYBEFormFor_neg (cobracket (R := R)) ω x y z

/-- Negating `ω` preserves `LieCoalgebra.SatisfiesCoCYBEFor`. -/
theorem SatisfiesCoCYBEFor.neg {δ : C →ₗ[R] C ⊗[R] C} {ω : LinearMap.BilinForm R C}
    (h : SatisfiesCoCYBEFor δ ω) : SatisfiesCoCYBEFor δ (-ω) := fun x y z ↦ by
  rw [coCYBEFormFor_neg, h x y z]

/-- Negating `ω` preserves `LieCoalgebra.SatisfiesCoCYBE`. -/
theorem SatisfiesCoCYBE.neg [LieCoalgebraStruct R C] {ω : LinearMap.BilinForm R C}
    (h : SatisfiesCoCYBE ω) : SatisfiesCoCYBE (-ω) := SatisfiesCoCYBEFor.neg h

/-- Negation invariance of `LieCoalgebra.SatisfiesCoCYBE`. -/
theorem satisfiesCoCYBE_neg_iff [LieCoalgebraStruct R C] (ω : LinearMap.BilinForm R C) :
    SatisfiesCoCYBE (-ω) ↔ SatisfiesCoCYBE ω :=
  ⟨fun h ↦ neg_neg ω ▸ h.neg, SatisfiesCoCYBE.neg⟩

/-- Negation linearity of `dualQuasitriangularBracket` in `ω`. -/
theorem dualQuasitriangularBracket_neg [LieCoalgebraStruct R C] (ω : LinearMap.BilinForm R C) :
    dualQuasitriangularBracket (-ω) = -dualQuasitriangularBracket ω := by
  have h := dualQuasitriangularBracket_smul (-1 : R) ω
  rwa [neg_one_smul R ω, neg_one_smul R (dualQuasitriangularBracket ω)] at h

end Ring

end LieCoalgebra

namespace LieAlgebra

open _root_.LieAlgebra

section WeakSymplecticCocycle

variable {R : Type u} {L : Type v} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- An `R`-bilinear form `ω` on an `R`-Lie algebra `L` is a *weak symplectic `2`-cocycle* if
`ω.IsAlt` and `ω ⁅x, y⁆ z + ω ⁅y, z⁆ x + ω ⁅z, x⁆ y = 0` for all `x, y, z : L`. -/
def IsWeakSymplecticCocycle (ω : LinearMap.BilinForm R L) : Prop :=
  ω.IsAlt ∧ ∀ x y z : L, ω ⁅x, y⁆ z + ω ⁅y, z⁆ x + ω ⁅z, x⁆ y = 0

/-- Definitional unfolding of `PaperLib.LieAlgebra.IsWeakSymplecticCocycle`. -/
theorem isWeakSymplecticCocycle_def (ω : LinearMap.BilinForm R L) :
    IsWeakSymplecticCocycle ω =
      (ω.IsAlt ∧ ∀ x y z : L, ω ⁅x, y⁆ z + ω ⁅y, z⁆ x + ω ⁅z, x⁆ y = 0) := by rfl

@[grind =] theorem isWeakSymplecticCocycle_iff {ω : LinearMap.BilinForm R L} :
    IsWeakSymplecticCocycle ω ↔
      ω.IsAlt ∧ ∀ x y z : L, ω ⁅x, y⁆ z + ω ⁅y, z⁆ x + ω ⁅z, x⁆ y = 0 := Iff.rfl

/-- An `IsWeakSymplecticCocycle` bilinear form is alternating. -/
theorem IsWeakSymplecticCocycle.isAlt {ω : LinearMap.BilinForm R L}
    (h : IsWeakSymplecticCocycle ω) : ω.IsAlt := h.1

/-- Cyclic `2`-cocycle identity of a weak symplectic `2`-cocycle. -/
theorem IsWeakSymplecticCocycle.cyclic_add {ω : LinearMap.BilinForm R L}
    (h : IsWeakSymplecticCocycle ω) (x y z : L) :
    ω ⁅x, y⁆ z + ω ⁅y, z⁆ x + ω ⁅z, x⁆ y = 0 := h.2 x y z

/-- The zero bilinear form is a weak symplectic `2`-cocycle. -/
theorem isWeakSymplecticCocycle_zero : IsWeakSymplecticCocycle (0 : LinearMap.BilinForm R L) :=
  ⟨LinearMap.BilinForm.isAlt_zero, fun _ _ _ ↦ by simp⟩

/-- Closure of `PaperLib.LieAlgebra.IsWeakSymplecticCocycle` under addition. -/
theorem IsWeakSymplecticCocycle.add {ω₁ ω₂ : LinearMap.BilinForm R L}
    (h₁ : IsWeakSymplecticCocycle ω₁) (h₂ : IsWeakSymplecticCocycle ω₂) :
    IsWeakSymplecticCocycle (ω₁ + ω₂) := by
  refine ⟨h₁.1.add h₂.1, fun x y z ↦ ?_⟩
  have hs : (ω₁ + ω₂) ⁅x, y⁆ z + (ω₁ + ω₂) ⁅y, z⁆ x + (ω₁ + ω₂) ⁅z, x⁆ y =
      (ω₁ ⁅x, y⁆ z + ω₁ ⁅y, z⁆ x + ω₁ ⁅z, x⁆ y) +
        (ω₂ ⁅x, y⁆ z + ω₂ ⁅y, z⁆ x + ω₂ ⁅z, x⁆ y) := by simp only [LinearMap.add_apply]; abel
  rw [hs, h₁.2 x y z, h₂.2 x y z, add_zero]

/-- Closure of `PaperLib.LieAlgebra.IsWeakSymplecticCocycle` under negation. -/
theorem IsWeakSymplecticCocycle.neg {ω : LinearMap.BilinForm R L}
    (h : IsWeakSymplecticCocycle ω) : IsWeakSymplecticCocycle (-ω) :=
  ⟨h.1.neg, fun x y z ↦ by simp only [LinearMap.neg_apply, ← neg_add, h.2 x y z, neg_zero]⟩

/-- Closure of `PaperLib.LieAlgebra.IsWeakSymplecticCocycle` under scalar multiplication. -/
theorem IsWeakSymplecticCocycle.smul {ω : LinearMap.BilinForm R L}
    (h : IsWeakSymplecticCocycle ω) (c : R) : IsWeakSymplecticCocycle (c • ω) :=
  ⟨h.1.smul c, fun x y z ↦ by
    simp only [LinearMap.smul_apply, smul_eq_mul, ← mul_add, h.2 x y z, mul_zero]⟩

end WeakSymplecticCocycle

end LieAlgebra

/-! ### 2. Unconditional `1`-Cocycle Law, Majid's Characterization, and `DualQuasitriangular` -/

namespace LieCoalgebra

open _root_.LieCoalgebra

section ContractionHelpers

variable {R : Type u} {C : Type v} [CommRing R] [AddCommGroup C] [Module R C]

private def contractRight (f : Module.Dual R C) : C ⊗[R] C →ₗ[R] C :=
  (TensorProduct.rid R C).toLinearMap ∘ₗ TensorProduct.map LinearMap.id f

@[simp] private lemma contractRight_tmul (f : Module.Dual R C) (a b : C) :
    contractRight f (a ⊗ₜ[R] b) = f b • a := rfl

private lemma contractRight_zero (t : C ⊗[R] C) :
    contractRight (0 : Module.Dual R C) t = 0 := by
  simp [contractRight, TensorProduct.map_zero_right]

private lemma contractRight_add (f g : Module.Dual R C) (t : C ⊗[R] C) :
    contractRight (f + g) t = contractRight f t + contractRight g t := by
  simp [contractRight, TensorProduct.map_add_right]

private lemma contractRight_neg (f : Module.Dual R C) (t : C ⊗[R] C) :
    contractRight (-f) t = -contractRight f t := by
  have hf : -f = (-1 : R) • f := (neg_one_smul R f).symm
  rw [hf, contractRight, LinearMap.comp_apply, TensorProduct.map_smul_right, LinearMap.smul_apply,
    map_smul, neg_one_smul]; rfl

private lemma apply_contractRight (g f : Module.Dual R C) (t : C ⊗[R] C) :
    g (contractRight f t) = LinearMap.mul' R R (TensorProduct.map g f t) := by
  have h : g ∘ₗ contractRight f = LinearMap.mul' R R ∘ₗ TensorProduct.map g f :=
    TensorProduct.ext' fun _ _ ↦ by simp [contractRight, mul_comm]
  exact congr($h t)

private lemma mul_map_comm (f g : Module.Dual R C) (t : C ⊗[R] C) :
    LinearMap.mul' R R (TensorProduct.map f g (TensorProduct.comm R C C t)) =
      LinearMap.mul' R R (TensorProduct.map g f t) := by
  have h : LinearMap.mul' R R ∘ₗ TensorProduct.map f g ∘ₗ (TensorProduct.comm R C C).toLinearMap =
      LinearMap.mul' R R ∘ₗ TensorProduct.map g f := TensorProduct.ext' fun _ _ ↦ by simp [mul_comm]
  exact congr($h t)

private lemma mul_map_neg_left (f g : Module.Dual R C) (t : C ⊗[R] C) :
    LinearMap.mul' R R (TensorProduct.map (-f) g t) =
      -LinearMap.mul' R R (TensorProduct.map f g t) := by
  have hf : -f = (-1 : R) • f := (neg_one_smul R f).symm
  rw [hf, TensorProduct.map_smul_left, LinearMap.smul_apply, map_smul, neg_one_smul]

private lemma mul_map_neg_right (f g : Module.Dual R C) (t : C ⊗[R] C) :
    LinearMap.mul' R R (TensorProduct.map f (-g) t) =
      -LinearMap.mul' R R (TensorProduct.map f g t) := by
  have hg : -g = (-1 : R) • g := (neg_one_smul R g).symm
  rw [hg, TensorProduct.map_smul_right, LinearMap.smul_apply, map_smul, neg_one_smul]

private lemma flip_eq_neg_of_skew {ω : LinearMap.BilinForm R C}
    (hskew : ∀ u v : C, ω u v = -ω v u) (y : C) : ω.flip y = -ω y := LinearMap.ext fun u ↦ hskew u y

private lemma skew_of_isAlt {ω : LinearMap.BilinForm R C} (hAlt : ω.IsAlt) (u v : C) :
    ω u v = -ω v u := (hAlt.neg_eq v u).symm

private lemma add_rTensor_apply (f g : C →ₗ[R] C) (w : C ⊗[R] C) :
    (f + g).rTensor C w = f.rTensor C w + g.rTensor C w := by
  induction w using TensorProduct.inductionOn with
  | tmul => simp
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]; abel

private lemma neg_rTensor_apply (f : C →ₗ[R] C) (w : C ⊗[R] C) :
    (-f).rTensor C w = -f.rTensor C w := by
  induction w using TensorProduct.inductionOn with
  | tmul => simp
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]; abel

private lemma add_lTensor_apply (f g : C →ₗ[R] C) (w : C ⊗[R] C) :
    (f + g).lTensor C w = f.lTensor C w + g.lTensor C w := by
  induction w using TensorProduct.inductionOn with
  | tmul => simp
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]; abel

private lemma neg_lTensor_apply (f : C →ₗ[R] C) (w : C ⊗[R] C) :
    (-f).lTensor C w = -f.lTensor C w := by
  induction w using TensorProduct.inductionOn with
  | tmul => simp
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]; abel

private def leftSlotEnd (ω : LinearMap.BilinForm R C) : C ⊗[R] C →ₗ[R] (C →ₗ[R] C) :=
  TensorProduct.lift <| LinearMap.mk₂ R
    (fun a b ↦
      { toFun := fun u ↦ ω b u • a
        map_add' := fun _ _ ↦ by rw [map_add, add_smul]
        map_smul' := fun _ _ ↦ by rw [map_smul, RingHom.id_apply, smul_eq_mul, mul_smul] })
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ smul_add _ _ _)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ smul_comm _ _ _)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by dsimp; rw [map_add, LinearMap.add_apply, add_smul])
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
      dsimp; rw [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_smul])

private lemma leftSlotEnd_tmul (ω : LinearMap.BilinForm R C) (a b u : C) :
    leftSlotEnd ω (a ⊗ₜ[R] b) u = ω b u • a := rfl

private lemma leftSlotEnd_apply (ω : LinearMap.BilinForm R C) (s : C ⊗[R] C) (u : C) :
    leftSlotEnd ω s u = contractRight (ω.flip u) s := by
  induction s using TensorProduct.inductionOn with
  | tmul => rfl
  | add _ _ hs₁ hs₂ => simp [map_add, hs₁, hs₂]

private lemma leftSlotEnd_lTensor_comm {ω : LinearMap.BilinForm R C}
    (hskew : ∀ u v : C, ω u v = -ω v u) (s t : C ⊗[R] C) :
    (leftSlotEnd ω (TensorProduct.comm R C C t)).lTensor C s = -(leftSlotEnd ω s).rTensor C t := by
  induction s using TensorProduct.inductionOn with
  | tmul a b =>
    induction t using TensorProduct.inductionOn with
    | tmul c d =>
      rw [TensorProduct.comm_tmul, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul,
        leftSlotEnd_tmul, leftSlotEnd_tmul, hskew c b, neg_smul, TensorProduct.tmul_neg,
        TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    | add _ _ ht₁ ht₂ => simp only [map_add, add_lTensor_apply, ht₁, ht₂]; abel
  | add _ _ hs₁ hs₂ => simp only [map_add, add_rTensor_apply, hs₁, hs₂]; abel

/-- Skew-symmetry of `dualQuasitriangularBracket` for any skew-symmetric bilinear form `ω`. -/
theorem dualQuasitriangularBracket_swap [LieCoalgebraStruct R C] {ω : LinearMap.BilinForm R C}
    (hskew : ∀ x y : C, ω x y = -ω y x) (x y : C) :
    dualQuasitriangularBracket ω x y = -dualQuasitriangularBracket ω y x := by
  change contractRight (ω.flip y) (cobracket x) + contractRight (ω x) (cobracket y) =
    -(contractRight (ω.flip x) (cobracket y) + contractRight (ω y) (cobracket x))
  rw [flip_eq_neg_of_skew hskew y, flip_eq_neg_of_skew hskew x, contractRight_neg,
    contractRight_neg]; abel

/-- Diagonal vanishing `[x, x]_ω = 0` of `dualQuasitriangularBracket` for any alternating `ω`. -/
theorem dualQuasitriangularBracket_self [LieCoalgebraStruct R C] {ω : LinearMap.BilinForm R C}
    (hAlt : ω.IsAlt) (x : C) : dualQuasitriangularBracket ω x x = 0 := by
  change contractRight (ω.flip x) (cobracket x) + contractRight (ω x) (cobracket x) = 0
  rw [← contractRight_add, flip_eq_neg_of_skew (skew_of_isAlt hAlt) x, neg_add_cancel,
    contractRight_zero]

/-- Right pairing identity `ω x [y, z]_ω = ω(x, y_{(1)}) ω(y_{(2)}, z) + ω(x, z_{(1)}) ω(y,
z_{(2)})`. -/
theorem apply_dualQuasitriangularBracket_right [LieCoalgebraStruct R C]
    (ω : LinearMap.BilinForm R C) (x y z : C) :
    ω x (dualQuasitriangularBracket ω y z) =
      LinearMap.mul' R R (TensorProduct.map (ω x) (ω.flip z) (cobracket y)) +
        LinearMap.mul' R R (TensorProduct.map (ω x) (ω y) (cobracket z)) := by
  change (ω x) (contractRight (ω.flip z) (cobracket y) + contractRight (ω y) (cobracket z)) = _
  rw [map_add, apply_contractRight, apply_contractRight]

/-- **Majid's Right Pairing Characterization**: `SatisfiesCoCYBE ω` holds if and only if
`ω x [y, z]_ω = -ω(x_{(1)}, y) ω(x_{(2)}, z)` for all `x, y, z : C`. -/
theorem satisfiesCoCYBE_iff_apply_right [LieCoalgebraStruct R C] (ω : LinearMap.BilinForm R C) :
    SatisfiesCoCYBE ω ↔
      ∀ x y z : C,
        ω x (dualQuasitriangularBracket ω y z) =
          -LinearMap.mul' R R (TensorProduct.map (ω.flip y) (ω.flip z) (cobracket x)) := by
  rw [satisfiesCoCYBE_iff]; refine forall₃_congr fun x y z ↦ ?_
  rw [coCYBEForm_def, coCYBEFormFor_def, apply_dualQuasitriangularBracket_right]
  set A := LinearMap.mul' R R (TensorProduct.map (ω.flip y) (ω.flip z) (cobracket x))
  set B := LinearMap.mul' R R (TensorProduct.map (ω x) (ω y) (cobracket z))
  set D := LinearMap.mul' R R (TensorProduct.map (ω x) (ω.flip z) (cobracket y))
  exact ⟨fun h ↦ eq_of_sub_eq_zero ((by abel : D + B - -A = A + B + D).trans h),
    fun h ↦ (by abel : A + B + D = A + (D + B)).trans (by rw [h]; abel)⟩

end ContractionHelpers

section LieCoalgebraLaws

variable {R : Type u} {C : Type v} [CommRing R] [AddCommGroup C] [Module R C] [LieCoalgebra R C]

private lemma mul_map_cobracket_swap (f g : Module.Dual R C) (x : C) :
    LinearMap.mul' R R (TensorProduct.map f g (cobracket x)) =
      -LinearMap.mul' R R (TensorProduct.map g f (cobracket x)) := by
  rw [← mul_map_comm g f (cobracket x), comm_cobracket, map_neg, map_neg]

/-- Left pairing identity `ω [x, y]_ω z = -ω(x_{(1)}, y) ω(x_{(2)}, z) - ω(x, y_{(1)}) ω(y_{(2)},
z)` on any `LieCoalgebra R C`. -/
theorem apply_dualQuasitriangularBracket_left (ω : LinearMap.BilinForm R C) (x y z : C) :
    ω (dualQuasitriangularBracket ω x y) z =
      -LinearMap.mul' R R (TensorProduct.map (ω.flip y) (ω.flip z) (cobracket x)) -
        LinearMap.mul' R R (TensorProduct.map (ω x) (ω.flip z) (cobracket y)) := by
  change (ω.flip z) (contractRight (ω.flip y) (cobracket x) + contractRight (ω x) (cobracket y)) = _
  rw [map_add, apply_contractRight, apply_contractRight,
    mul_map_cobracket_swap (ω.flip z) (ω.flip y) x,
    mul_map_cobracket_swap (ω.flip z) (ω x) y, sub_eq_add_neg]

/-- **Majid's Left Pairing Characterization**: `SatisfiesCoCYBE ω` holds if and only if
`ω [x, y]_ω z = ω(x, z_{(1)}) ω(y, z_{(2)})` for all `x, y, z : C`. -/
theorem satisfiesCoCYBE_iff_apply_left (ω : LinearMap.BilinForm R C) :
    SatisfiesCoCYBE ω ↔
      ∀ x y z : C,
        ω (dualQuasitriangularBracket ω x y) z =
          LinearMap.mul' R R (TensorProduct.map (ω x) (ω y) (cobracket z)) := by
  rw [satisfiesCoCYBE_iff]; refine forall₃_congr fun x y z ↦ ?_
  rw [coCYBEForm_def, coCYBEFormFor_def, apply_dualQuasitriangularBracket_left]
  set A := LinearMap.mul' R R (TensorProduct.map (ω.flip y) (ω.flip z) (cobracket x))
  set B := LinearMap.mul' R R (TensorProduct.map (ω x) (ω y) (cobracket z))
  set D := LinearMap.mul' R R (TensorProduct.map (ω x) (ω.flip z) (cobracket y))
  exact ⟨fun h ↦ eq_of_sub_eq_zero ((by abel : -A - D - B = -(A + B + D)).trans (by rw [h]; simp)),
    fun h ↦ (by abel : A + B + D = A + D + B).trans (by rw [← h]; abel)⟩

/-- `SatisfiesCoCYBE ω` holds if and only if `x ↦ ω x` intertwines `dualQuasitriangularBracket ω`
with `LieCoalgebra.dualBracket R C`. -/
theorem satisfiesCoCYBE_iff_dualBracket_left (ω : LinearMap.BilinForm R C) :
    SatisfiesCoCYBE ω ↔
      ∀ x y : C, ω (dualQuasitriangularBracket ω x y) = dualBracket R C (ω x) (ω y) := by
  simp_rw [satisfiesCoCYBE_iff_apply_left, LinearMap.ext_iff, dualBracket_apply]

private def contract3Right (f : Module.Dual R C) : (C ⊗[R] C) ⊗[R] C →ₗ[R] C ⊗[R] C :=
  (TensorProduct.rid R (C ⊗[R] C)).toLinearMap ∘ₗ TensorProduct.map LinearMap.id f

private lemma contract3Right_rTensor_cobracket (f : Module.Dual R C) (w : C ⊗[R] C) :
    contract3Right f ((cobracket (R := R)).rTensor C w) = cobracket (contractRight f w) := by
  have heq : contract3Right f ∘ₗ (cobracket (R := R)).rTensor C = cobracket ∘ₗ contractRight f :=
    TensorProduct.ext' fun _ _ ↦ by simp [contract3Right, contractRight]
  exact congr($heq w)

private lemma contract3Right_assoc_symm_lTensor_cobracket (f : Module.Dual R C) (w : C ⊗[R] C) :
    contract3Right f ((TensorProduct.assoc R C C C).symm ((cobracket (R := R)).lTensor C w)) =
      (contractRight f ∘ₗ cobracket).lTensor C w := by
  have haux : ∀ (u : C) (v : C ⊗[R] C),
      contract3Right f ((TensorProduct.assoc R C C C).symm (u ⊗ₜ[R] v)) =
        u ⊗ₜ[R] contractRight f v := fun u v ↦ by
    induction v using TensorProduct.inductionOn with
    | tmul => simp [contract3Right, contractRight, TensorProduct.tmul_smul]
    | add _ _ h₁ h₂ => simp [TensorProduct.tmul_add, map_add, h₁, h₂]
  induction w using TensorProduct.inductionOn with
  | tmul u₁ u₂ => rw [LinearMap.lTensor_tmul, haux, LinearMap.lTensor_tmul, LinearMap.comp_apply]
  | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]

private lemma contract3Right_cyclicPerm_sq_rTensor_cobracket (f : Module.Dual R C) (w : C ⊗[R] C) :
    contract3Right f (TensorProduct.cyclicPerm R C
        (TensorProduct.cyclicPerm R C ((cobracket (R := R)).rTensor C w))) =
      -(contractRight f ∘ₗ cobracket).rTensor C w := by
  let cLeft : C ⊗[R] C →ₗ[R] C := contractRight f ∘ₗ (TensorProduct.comm R C C).toLinearMap
  have hleft : cLeft ∘ₗ cobracket (R := R) = -(contractRight f ∘ₗ cobracket) :=
    LinearMap.ext fun u ↦ by
      change contractRight f (TensorProduct.comm R C C (cobracket u)) =
        -contractRight f (cobracket u)
      rw [comm_cobracket, map_neg]
  have haux : ∀ (v : C ⊗[R] C) (u₂ : C),
      contract3Right f (TensorProduct.cyclicPerm R C (TensorProduct.cyclicPerm R C (v ⊗ₜ[R] u₂))) =
        cLeft v ⊗ₜ[R] u₂ := fun v u₂ ↦ by
    induction v using TensorProduct.inductionOn with
    | tmul => simp [contract3Right, cLeft, contractRight, TensorProduct.smul_tmul']
    | add _ _ h₁ h₂ => simp [TensorProduct.add_tmul, map_add, h₁, h₂]
  induction w using TensorProduct.inductionOn with
  | tmul =>
    rw [LinearMap.rTensor_tmul, haux, ← LinearMap.comp_apply, hleft, LinearMap.neg_apply,
      TensorProduct.neg_tmul, LinearMap.rTensor_tmul]
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]; abel

private lemma cobracket_contractRight_cobracket (f : Module.Dual R C) (u : C) :
    cobracket (contractRight f (cobracket u)) =
      (contractRight f ∘ₗ cobracket).rTensor C (cobracket u) +
        (contractRight f ∘ₗ cobracket).lTensor C (cobracket u) := by
  have hperm1 : TensorProduct.cyclicPerm R C ((cobracket (R := R)).rTensor C (cobracket u)) =
      -(TensorProduct.assoc R C C C).symm ((cobracket (R := R)).lTensor C (cobracket u)) := by
    have hdu : cobracket (R := R) u = -TensorProduct.comm R C C (cobracket u) := by
      rw [comm_cobracket, neg_neg]
    conv_lhs => rw [hdu]
    rw [map_neg, map_neg, TensorProduct.cyclicPerm_rTensor_comm]
  have hj := congrArg (contract3Right f) (cojacobi_apply (R := R) u)
  rw [map_zero, map_add, map_add, contract3Right_cyclicPerm_sq_rTensor_cobracket,
    contract3Right_rTensor_cobracket, hperm1, map_neg,
    contract3Right_assoc_symm_lTensor_cobracket] at hj
  exact eq_of_sub_eq_zero ((by abel : cobracket (contractRight f (cobracket u)) -
    ((contractRight f ∘ₗ cobracket).rTensor C (cobracket u) +
      (contractRight f ∘ₗ cobracket).lTensor C (cobracket u)) = _).trans hj)

/-- **Unconditional `1`-Cocycle Theorem**: for every `LieCoalgebra R C` and every skew-symmetric
bilinear form `ω` (`∀ u v, ω u v = -ω v u`), Majid's bracket `dualQuasitriangularBracket ω`
satisfies the Lie bialgebra `1`-cocycle coderivation law unconditionally. -/
theorem cobracket_dualQuasitriangularBracket {ω : LinearMap.BilinForm R C}
    (hskew : ∀ u v : C, ω u v = -ω v u) (x y : C) :
    cobracket (dualQuasitriangularBracket ω x y) =
      (dualQuasitriangularBracket ω x).rTensor C (cobracket y) +
        (dualQuasitriangularBracket ω x).lTensor C (cobracket y) -
      (dualQuasitriangularBracket ω y).rTensor C (cobracket x) -
        (dualQuasitriangularBracket ω y).lTensor C (cobracket x) := by
  have hdecomp : ∀ z : C, dualQuasitriangularBracket ω z =
      leftSlotEnd ω (cobracket z) + (contractRight (ω z) ∘ₗ cobracket) := fun z ↦
    LinearMap.ext fun u ↦ by rw [LinearMap.add_apply, leftSlotEnd_apply, LinearMap.comp_apply]; rfl
  have hmix1 : (leftSlotEnd ω (cobracket y)).lTensor C (cobracket x) =
      (leftSlotEnd ω (cobracket x)).rTensor C (cobracket y) := by
    have h := leftSlotEnd_lTensor_comm hskew (cobracket x) (cobracket y)
    rw [comm_cobracket, map_neg, neg_lTensor_apply, neg_inj] at h; exact h
  have hmix2 : (leftSlotEnd ω (cobracket x)).lTensor C (cobracket y) =
      (leftSlotEnd ω (cobracket y)).rTensor C (cobracket x) := by
    have h := leftSlotEnd_lTensor_comm hskew (cobracket y) (cobracket x)
    rw [comm_cobracket, map_neg, neg_lTensor_apply, neg_inj] at h; exact h
  have hneg : contractRight (ω.flip y) ∘ₗ cobracket = -(contractRight (ω y) ∘ₗ cobracket) :=
    LinearMap.ext fun _ ↦ by
      rw [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.comp_apply,
        flip_eq_neg_of_skew hskew y, contractRight_neg]
  change cobracket (contractRight (ω.flip y) (cobracket x) + contractRight (ω x) (cobracket y)) = _
  rw [map_add, cobracket_contractRight_cobracket, cobracket_contractRight_cobracket, hneg,
    neg_rTensor_apply, neg_lTensor_apply, hdecomp x, hdecomp y, add_rTensor_apply,
    add_lTensor_apply, add_rTensor_apply, add_lTensor_apply, hmix1, hmix2]
  abel

private def contract23 (f g : Module.Dual R C) : (C ⊗[R] C) ⊗[R] C →ₗ[R] C :=
  contractRight g ∘ₗ (contractRight f).rTensor C

private lemma contract23_rTensor_cobracket (f g : Module.Dual R C) (w : C ⊗[R] C) :
    contract23 f g ((cobracket (R := R)).rTensor C w) =
      contractRight f (cobracket (contractRight g w)) := by
  have heq : contract23 f g ∘ₗ (cobracket (R := R)).rTensor C =
      contractRight f ∘ₗ cobracket ∘ₗ contractRight g :=
    TensorProduct.ext' fun _ _ ↦ by simp [contract23, contractRight]
  exact congr($heq w)

private lemma contract23_assoc_symm_lTensor_cobracket (f g : Module.Dual R C) (w : C ⊗[R] C) :
    contract23 f g ((TensorProduct.assoc R C C C).symm ((cobracket (R := R)).lTensor C w)) =
      contractRight (dualBracket R C f g) w := by
  have haux : ∀ (u : C) (v : C ⊗[R] C),
      contract23 f g ((TensorProduct.assoc R C C C).symm (u ⊗ₜ[R] v)) =
        LinearMap.mul' R R (TensorProduct.map f g v) • u := fun u v ↦ by
    induction v using TensorProduct.inductionOn with
    | tmul p q =>
      simp only [contract23, LinearMap.comp_apply]
      change g q • (f p • u) = (f p * g q) • u
      rw [smul_comm, mul_smul]
    | add _ _ h₁ h₂ => simp [TensorProduct.tmul_add, map_add, add_smul, h₁, h₂]
  induction w using TensorProduct.inductionOn with
  | tmul u₁ u₂ => rw [LinearMap.lTensor_tmul, haux, contractRight_tmul, dualBracket_apply]
  | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]

private lemma contract23_cyclicPerm_sq_rTensor_cobracket (f g : Module.Dual R C) (w : C ⊗[R] C) :
    contract23 f g (TensorProduct.cyclicPerm R C
        (TensorProduct.cyclicPerm R C ((cobracket (R := R)).rTensor C w))) =
      -contractRight g (cobracket (contractRight f w)) := by
  let cLeft : C ⊗[R] C →ₗ[R] C := contractRight g ∘ₗ (TensorProduct.comm R C C).toLinearMap
  have hleft : cLeft ∘ₗ cobracket (R := R) = -(contractRight g ∘ₗ cobracket) :=
    LinearMap.ext fun u ↦ by
      change contractRight g (TensorProduct.comm R C C (cobracket u)) =
        -contractRight g (cobracket u)
      rw [comm_cobracket, map_neg]
  have haux : ∀ (v : C ⊗[R] C) (u₂ : C),
      contract23 f g (TensorProduct.cyclicPerm R C (TensorProduct.cyclicPerm R C (v ⊗ₜ[R] u₂))) =
        f u₂ • cLeft v := fun v u₂ ↦ by
    induction v using TensorProduct.inductionOn with
    | tmul p q =>
      rw [TensorProduct.cyclicPerm_tmul, TensorProduct.cyclicPerm_tmul]
      change g p • (f u₂ • q) = f u₂ • (g p • q)
      exact smul_comm (g p) (f u₂) q
    | add _ _ h₁ h₂ => simp [TensorProduct.add_tmul, map_add, smul_add, h₁, h₂]
  induction w using TensorProduct.inductionOn with
  | tmul =>
    rw [LinearMap.rTensor_tmul, haux, ← LinearMap.comp_apply, hleft, LinearMap.neg_apply,
      LinearMap.comp_apply, smul_neg, ← map_smul, ← map_smul]; rfl
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]; abel

private lemma coadj_dualBracket_apply (f g : Module.Dual R C) (z : C) :
    contractRight (dualBracket R C f g) (cobracket z) =
      contractRight f (cobracket (contractRight g (cobracket z))) -
        contractRight g (cobracket (contractRight f (cobracket z))) := by
  have hperm1 : TensorProduct.cyclicPerm R C ((cobracket (R := R)).rTensor C (cobracket z)) =
      -(TensorProduct.assoc R C C C).symm ((cobracket (R := R)).lTensor C (cobracket z)) := by
    have hdz : cobracket (R := R) z = -TensorProduct.comm R C C (cobracket z) := by
      rw [comm_cobracket, neg_neg]
    conv_lhs => rw [hdz]
    rw [map_neg, map_neg, TensorProduct.cyclicPerm_rTensor_comm]
  have hj := congrArg (contract23 f g) (cojacobi_apply (R := R) z)
  rw [map_zero, map_add, map_add, contract23_cyclicPerm_sq_rTensor_cobracket,
    contract23_rTensor_cobracket, hperm1, map_neg,
    contract23_assoc_symm_lTensor_cobracket] at hj
  exact eq_of_sub_eq_zero ((by abel : contractRight (dualBracket R C f g) (cobracket z) -
    (contractRight f (cobracket (contractRight g (cobracket z))) -
      contractRight g (cobracket (contractRight f (cobracket z)))) =
    -(contractRight f (cobracket (contractRight g (cobracket z))) +
      -contractRight (dualBracket R C f g) (cobracket z) +
      -contractRight g (cobracket (contractRight f (cobracket z))))).trans (by rw [hj, neg_zero]))

/-- Cyclic Jacobi identity for `dualQuasitriangularBracket ω` under skew-symmetry and
`SatisfiesCoCYBE ω`. -/
theorem dualQuasitriangularBracket_jacobi_of_skew {ω : LinearMap.BilinForm R C}
    (hskew : ∀ u v : C, ω u v = -ω v u) (hco : SatisfiesCoCYBE ω) (x y z : C) :
    dualQuasitriangularBracket ω (dualQuasitriangularBracket ω x y) z +
      dualQuasitriangularBracket ω (dualQuasitriangularBracket ω y z) x +
      dualQuasitriangularBracket ω (dualQuasitriangularBracket ω z x) y = 0 := by
  let D : Module.Dual R C → C →ₗ[R] C := fun f ↦ contractRight f ∘ₗ cobracket
  have hbr : ∀ u v : C, dualQuasitriangularBracket ω u v = D (ω u) v - D (ω v) u := fun u v ↦ by
    change contractRight (ω.flip v) (cobracket u) + contractRight (ω u) (cobracket v) =
      contractRight (ω u) (cobracket v) - contractRight (ω v) (cobracket u)
    rw [flip_eq_neg_of_skew hskew v, contractRight_neg]; abel
  have hhom := (satisfiesCoCYBE_iff_dualBracket_left ω).mp hco
  have hrep : ∀ (f g : Module.Dual R C) (w : C),
      D (dualBracket R C f g) w = D f (D g w) - D g (D f w) := coadj_dualBracket_apply
  have hexp : ∀ a b c : C, dualQuasitriangularBracket ω (dualQuasitriangularBracket ω a b) c =
      D (ω a) (D (ω b) c) - D (ω b) (D (ω a) c) - D (ω c) (D (ω a) b) + D (ω c) (D (ω b) a) :=
    fun a b c ↦ by
      rw [hbr (dualQuasitriangularBracket ω a b) c, hhom a b, hrep, hbr a b, map_sub]; abel
  rw [hexp x y z, hexp y z x, hexp z x y]; abel

/-- **Majid's Jacobi Theorem**: for any alternating solution `ω` of `SatisfiesCoCYBE`,
`dualQuasitriangularBracket ω` satisfies the cyclic Jacobi identity. -/
theorem dualQuasitriangularBracket_jacobi {ω : LinearMap.BilinForm R C}
    (hAlt : ω.IsAlt) (hco : SatisfiesCoCYBE ω) (x y z : C) :
    dualQuasitriangularBracket ω (dualQuasitriangularBracket ω x y) z +
      dualQuasitriangularBracket ω (dualQuasitriangularBracket ω y z) x +
      dualQuasitriangularBracket ω (dualQuasitriangularBracket ω z x) y = 0 :=
  dualQuasitriangularBracket_jacobi_of_skew (skew_of_isAlt hAlt) hco x y z

/-- Leibniz derivation form `[x, [y, z]_ω]_ω = [[x, y]_ω, z]_ω + [y, [x, z]_ω]_ω` under
skew-symmetry and `SatisfiesCoCYBE ω`. -/
theorem dualQuasitriangularBracket_leibniz_of_skew {ω : LinearMap.BilinForm R C}
    (hskew : ∀ u v : C, ω u v = -ω v u) (hco : SatisfiesCoCYBE ω) (x y z : C) :
    dualQuasitriangularBracket ω x (dualQuasitriangularBracket ω y z) =
      dualQuasitriangularBracket ω (dualQuasitriangularBracket ω x y) z +
        dualQuasitriangularBracket ω y (dualQuasitriangularBracket ω x z) := by
  have hj := dualQuasitriangularBracket_jacobi_of_skew hskew hco x y z
  have h1 : dualQuasitriangularBracket ω (dualQuasitriangularBracket ω y z) x =
      -dualQuasitriangularBracket ω x (dualQuasitriangularBracket ω y z) :=
    dualQuasitriangularBracket_swap hskew _ _
  have h2 : dualQuasitriangularBracket ω (dualQuasitriangularBracket ω z x) y =
      dualQuasitriangularBracket ω y (dualQuasitriangularBracket ω x z) := by
    rw [dualQuasitriangularBracket_swap hskew _ y, dualQuasitriangularBracket_swap hskew z x,
      map_neg, neg_neg]
  rw [h1, h2] at hj
  exact eq_of_sub_eq_zero ((by abel : dualQuasitriangularBracket ω x _ - _ =
    -(dualQuasitriangularBracket ω (dualQuasitriangularBracket ω x y) z +
      -dualQuasitriangularBracket ω x (dualQuasitriangularBracket ω y z) +
      dualQuasitriangularBracket ω y (dualQuasitriangularBracket ω x z))).trans
    (by rw [hj, neg_zero]))

/-- Leibniz derivation form `[x, [y, z]_ω]_ω = [[x, y]_ω, z]_ω + [y, [x, z]_ω]_ω` for an
alternating solution `ω` of `SatisfiesCoCYBE`. -/
theorem dualQuasitriangularBracket_leibniz {ω : LinearMap.BilinForm R C}
    (hAlt : ω.IsAlt) (hco : SatisfiesCoCYBE ω) (x y z : C) :
    dualQuasitriangularBracket ω x (dualQuasitriangularBracket ω y z) =
      dualQuasitriangularBracket ω (dualQuasitriangularBracket ω x y) z +
        dualQuasitriangularBracket ω y (dualQuasitriangularBracket ω x z) :=
  dualQuasitriangularBracket_leibniz_of_skew (skew_of_isAlt hAlt) hco x y z

/-- **Weak Symplectic `2`-Cocycle Theorem**: every skew-symmetric solution `ω` of `SatisfiesCoCYBE`
satisfies `ω [x, y]_ω z + ω [y, z]_ω x + ω [z, x]_ω y = 0`. -/
theorem weak_symplectic_of_satisfiesCoCYBE {ω : LinearMap.BilinForm R C}
    (hskew : ∀ u v : C, ω u v = -ω v u) (hco : SatisfiesCoCYBE ω) (x y z : C) :
    ω (dualQuasitriangularBracket ω x y) z +
      ω (dualQuasitriangularBracket ω y z) x +
      ω (dualQuasitriangularBracket ω z x) y = 0 := by
  have hleft := (satisfiesCoCYBE_iff_apply_left ω).mp hco
  have ht2 : LinearMap.mul' R R (TensorProduct.map (ω y) (ω z) (cobracket x)) =
      LinearMap.mul' R R (TensorProduct.map (ω.flip y) (ω.flip z) (cobracket x)) := by
    rw [flip_eq_neg_of_skew hskew y, flip_eq_neg_of_skew hskew z, mul_map_neg_left,
      mul_map_neg_right, neg_neg]
  have ht3 : LinearMap.mul' R R (TensorProduct.map (ω z) (ω x) (cobracket y)) =
      LinearMap.mul' R R (TensorProduct.map (ω x) (ω.flip z) (cobracket y)) := by
    rw [mul_map_cobracket_swap (ω z) (ω x) y, flip_eq_neg_of_skew hskew z, mul_map_neg_right]
  rw [hleft x y z, hleft y z x, hleft z x y, ht2, ht3]
  have hc : coCYBEFormFor (cobracket (R := R)) ω x y z = 0 := hco x y z
  rw [coCYBEFormFor_def] at hc
  exact (by abel : _ = _) |>.trans hc

/-- Direct `LieRing` constructor on `C` equipped with `dualQuasitriangularBracket ω`. -/
@[expose, instance_reducible]
def lieRingOfCoCYBE {ω : LinearMap.BilinForm R C}
    (hAlt : ω.IsAlt) (hco : SatisfiesCoCYBE ω) : LieRing C where
  toAddCommGroup := inferInstance
  bracket x y := dualQuasitriangularBracket ω x y
  add_lie x y z := by rw [map_add (dualQuasitriangularBracket ω) x y, LinearMap.add_apply]
  lie_add x y z := map_add (dualQuasitriangularBracket ω x) y z
  lie_self := dualQuasitriangularBracket_self hAlt
  leibniz_lie := dualQuasitriangularBracket_leibniz hAlt hco

/-- Direct `LieAlgebra R` constructor on `C` associated to `lieRingOfCoCYBE hAlt hco`. -/
@[expose, instance_reducible]
def lieAlgebraOfCoCYBE {ω : LinearMap.BilinForm R C}
    (hAlt : ω.IsAlt) (hco : SatisfiesCoCYBE ω) :
    @LieAlgebra R C _ (lieRingOfCoCYBE hAlt hco) :=
  let _ : LieRing C := lieRingOfCoCYBE hAlt hco
  { lie_smul := fun r x y ↦ map_smul (dualQuasitriangularBracket ω x) r y }

/-- Direct `LieBialgebra R` witness on `C` for an alternating solution `ω` of `SatisfiesCoCYBE`. -/
theorem lieBialgebraOfCoCYBE {ω : LinearMap.BilinForm R C}
    (hAlt : ω.IsAlt) (hco : SatisfiesCoCYBE ω) :
    @LieBialgebra R C _ (lieRingOfCoCYBE hAlt hco) (lieAlgebraOfCoCYBE hAlt hco) inferInstance :=
  let _ : LieRing C := lieRingOfCoCYBE hAlt hco
  let _ : LieAlgebra R C := lieAlgebraOfCoCYBE hAlt hco
  { cobracket_lie := fun x y ↦ by
      rw [LieBialgebra.lie_tensor_eq_rTensor_add_lTensor,
        LieBialgebra.lie_tensor_eq_rTensor_add_lTensor, sub_add_eq_sub_sub]
      exact cobracket_dualQuasitriangularBracket (skew_of_isAlt hAlt) x y }

/-- `ω` is a weak symplectic `2`-cocycle with respect to `lieAlgebraOfCoCYBE hAlt hco`. -/
theorem isWeakSymplecticCocycle_of_satisfiesCoCYBE {ω : LinearMap.BilinForm R C}
    (hAlt : ω.IsAlt) (hco : SatisfiesCoCYBE ω) :
    @LieAlgebra.IsWeakSymplecticCocycle R C _ (lieRingOfCoCYBE hAlt hco)
      (lieAlgebraOfCoCYBE hAlt hco) ω :=
  ⟨hAlt, weak_symplectic_of_satisfiesCoCYBE (skew_of_isAlt hAlt) hco⟩

end LieCoalgebraLaws

/-! ### 2B. Type Wrapper `DualQuasitriangular C` -/

/-- Type wrapper around `C` equipping a Lie coalgebra `C` with Majid's dual quasitriangular Lie
bracket `[·, ·]_ω` without colliding with any pre-existing `LieRing` structure on `C`. -/
@[ext] structure DualQuasitriangular (C : Type v) where
  /-- Underlying element of `C`. -/
  val : C

namespace DualQuasitriangular

section ModuleAndCoalgebra

variable {R : Type u} {C : Type v} [CommRing R] [AddCommGroup C] [Module R C]

instance : Zero (DualQuasitriangular C) := ⟨⟨0⟩⟩

instance : Add (DualQuasitriangular C) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

instance : Neg (DualQuasitriangular C) := ⟨fun x ↦ ⟨-x.val⟩⟩

instance : Sub (DualQuasitriangular C) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

instance : SMul ℕ (DualQuasitriangular C) := ⟨fun n x ↦ ⟨n • x.val⟩⟩

instance : SMul ℤ (DualQuasitriangular C) := ⟨fun z x ↦ ⟨z • x.val⟩⟩

instance : SMul R (DualQuasitriangular C) := ⟨fun r x ↦ ⟨r • x.val⟩⟩

instance : Inhabited (DualQuasitriangular C) := ⟨0⟩

/-- Coordinatewise `AddCommGroup` structure on `DualQuasitriangular C`. -/
instance instAddCommGroup : AddCommGroup (DualQuasitriangular C) :=
  Function.Injective.addCommGroup val (fun _ _ ↦ DualQuasitriangular.ext) rfl
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Coordinatewise `Module R` structure on `DualQuasitriangular C`. -/
instance instModule : Module R (DualQuasitriangular C) :=
  Function.Injective.module R ⟨⟨val, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ ↦ DualQuasitriangular.ext) fun _ _ ↦ rfl

/-- `DualQuasitriangular C` inherits nontriviality from `C`. -/
instance instNontrivial [Nontrivial C] : Nontrivial (DualQuasitriangular C) :=
  let ⟨x, y, hxy⟩ := exists_pair_ne C
  ⟨⟨x⟩, ⟨y⟩, fun h ↦ hxy (congrArg val h)⟩

@[simp, grind =] theorem val_zero : (0 : DualQuasitriangular C).val = 0 := by rfl

@[simp, grind =] theorem val_add (x y : DualQuasitriangular C) :
    (x + y).val = x.val + y.val := by rfl

@[simp, grind =] theorem val_neg (x : DualQuasitriangular C) : (-x).val = -x.val := by rfl

@[simp, grind =] theorem val_sub (x y : DualQuasitriangular C) :
    (x - y).val = x.val - y.val := by rfl

@[simp, grind =] theorem val_smul (r : R) (x : DualQuasitriangular C) :
    (r • x).val = r • x.val := by rfl

variable (R C) in
/-- Canonical `R`-linear equivalence `DualQuasitriangular C ≃ₗ[R] C`. -/
def toLinearEquiv : DualQuasitriangular C ≃ₗ[R] C :=
  { toFun := val, invFun := fun x ↦ ⟨x⟩, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[simp, grind =] theorem toLinearEquiv_apply (x : DualQuasitriangular C) :
    toLinearEquiv R C x = x.val := by rfl

@[simp, grind =] theorem toLinearEquiv_symm_apply (x : C) :
    (toLinearEquiv R C).symm x = ⟨x⟩ := by rfl

/-- Transported `LieCoalgebraStruct` on `DualQuasitriangular C`. -/
instance instLieCoalgebraStruct [LieCoalgebraStruct R C] :
    LieCoalgebraStruct R (DualQuasitriangular C) where
  cobracket :=
    TensorProduct.map (toLinearEquiv R C).symm.toLinearMap
      (toLinearEquiv R C).symm.toLinearMap ∘ₗ cobracket ∘ₗ (toLinearEquiv R C).toLinearMap

@[simp, grind =] theorem cobracket_apply [LieCoalgebraStruct R C] (x : DualQuasitriangular C) :
    cobracket (R := R) x =
      TensorProduct.map (toLinearEquiv R C).symm.toLinearMap
        (toLinearEquiv R C).symm.toLinearMap (cobracket x.val) := by rfl

/-- Transported `LieCoalgebra` instance on `DualQuasitriangular C`. -/
instance instLieCoalgebra [LieCoalgebra R C] : LieCoalgebra R (DualQuasitriangular C) :=
  LieCoalgebra.ofLinearEquiv (toLinearEquiv R C).symm

/-- `DualQuasitriangular C` inherits `LieCoalgebra.IsAlternating` from `C`. -/
instance instIsAlternating [LieCoalgebraStruct R C] [IsAlternating R C] :
    IsAlternating R (DualQuasitriangular C) where
  mul_map_self_cobracket f x := by
    rw [cobracket_apply, TensorProduct.map_map]
    exact mul_map_self_cobracket_eq_zero (f ∘ₗ (toLinearEquiv R C).symm.toLinearMap) x.val

variable (R C) in
/-- Canonical Lie coalgebra isomorphism `DualQuasitriangular C ≃ₗ⁅R⁆ᶜ C`. -/
def toLieCoalgEquiv [LieCoalgebraStruct R C] : DualQuasitriangular C ≃ₗ⁅R⁆ᶜ C :=
  LieCoalgEquiv.ofLinearEquiv (toLinearEquiv R C) fun x ↦ by
    rw [cobracket_apply, TensorProduct.map_map, (toLinearEquiv R C).comp_symm,
      TensorProduct.map_id, LinearMap.id_apply, toLinearEquiv_apply]

@[simp, grind =] theorem toLieCoalgEquiv_apply [LieCoalgebraStruct R C]
    (x : DualQuasitriangular C) : toLieCoalgEquiv R C x = x.val :=
  LieCoalgEquiv.ofLinearEquiv_apply _ _ x

@[simp, grind =] theorem toLieCoalgEquiv_symm_apply [LieCoalgebraStruct R C] (x : C) :
    (toLieCoalgEquiv R C).symm x = ⟨x⟩ :=
  LieCoalgEquiv.ofLinearEquiv_symm_apply _ _ x

/-- Transport a bilinear form `ω` on `C` to `DualQuasitriangular C`. -/
def bilinForm (ω : LinearMap.BilinForm R C) : LinearMap.BilinForm R (DualQuasitriangular C) :=
  ω.comp (toLinearEquiv R C).toLinearMap (toLinearEquiv R C).toLinearMap

/-- Definitional unfolding of `DualQuasitriangular.bilinForm`. -/
theorem bilinForm_def (ω : LinearMap.BilinForm R C) :
    bilinForm ω = ω.comp (toLinearEquiv R C).toLinearMap (toLinearEquiv R C).toLinearMap := by rfl

@[simp, grind =] theorem bilinForm_apply (ω : LinearMap.BilinForm R C)
    (x y : DualQuasitriangular C) : bilinForm ω x y = ω x.val y.val := by rfl

end ModuleAndCoalgebra

section LieBialgebra

variable {R : Type u} {C : Type v} [CommRing R] [AddCommGroup C] [Module R C] [LieCoalgebra R C]

/-- `LieRing` structure on `DualQuasitriangular C` induced by an alternating solution `ω` of
`SatisfiesCoCYBE`. -/
@[expose, instance_reducible]
def lieRing {ω : LinearMap.BilinForm R C} (hAlt : ω.IsAlt) (hco : SatisfiesCoCYBE ω) :
    LieRing (DualQuasitriangular C) where
  __ := instAddCommGroup
  bracket x y := ⟨dualQuasitriangularBracket ω x.val y.val⟩
  add_lie x y z := DualQuasitriangular.ext <| by
    rw [val_add, map_add (dualQuasitriangularBracket ω) x.val y.val, LinearMap.add_apply, val_add]
  lie_add x y z :=
    DualQuasitriangular.ext (map_add (dualQuasitriangularBracket ω x.val) y.val z.val)
  lie_self x := DualQuasitriangular.ext (dualQuasitriangularBracket_self hAlt x.val)
  leibniz_lie x y z :=
    DualQuasitriangular.ext (dualQuasitriangularBracket_leibniz hAlt hco x.val y.val z.val)

/-- `LieAlgebra R` structure on `DualQuasitriangular C` induced by `ω`. -/
@[expose, instance_reducible]
def lieAlgebra {ω : LinearMap.BilinForm R C} (hAlt : ω.IsAlt) (hco : SatisfiesCoCYBE ω) :
    @LieAlgebra R (DualQuasitriangular C) _ (lieRing hAlt hco) :=
  let _ : LieRing (DualQuasitriangular C) := lieRing hAlt hco
  { lie_smul := fun r x y ↦
      DualQuasitriangular.ext (map_smul (dualQuasitriangularBracket ω x.val) r y.val) }

/-- **Dual Quasitriangular `LieBialgebra`** witness on `DualQuasitriangular C`. -/
theorem lieBialgebra {ω : LinearMap.BilinForm R C} (hAlt : ω.IsAlt) (hco : SatisfiesCoCYBE ω) :
    @LieBialgebra R (DualQuasitriangular C) _ (lieRing hAlt hco) (lieAlgebra hAlt hco)
      inferInstance :=
  let _ : LieRing (DualQuasitriangular C) := lieRing hAlt hco
  let _ : LieAlgebra R (DualQuasitriangular C) := lieAlgebra hAlt hco
  { cobracket_lie := fun x y ↦ by
      let ι : C →ₗ[R] DualQuasitriangular C := (toLinearEquiv R C).symm.toLinearMap
      have hval : ⁅x, y⁆.val = dualQuasitriangularBracket ω x.val y.val := rfl
      have had_r : ∀ (z : DualQuasitriangular C) (t : C ⊗[R] C),
          (LieAlgebra.ad R (DualQuasitriangular C) z).rTensor (DualQuasitriangular C)
              (TensorProduct.map ι ι t) =
            TensorProduct.map ι ι ((dualQuasitriangularBracket ω z.val).rTensor C t) := fun z t ↦ by
        have heq : (LieAlgebra.ad R (DualQuasitriangular C) z).rTensor (DualQuasitriangular C) ∘ₗ
            TensorProduct.map ι ι =
          TensorProduct.map ι ι ∘ₗ (dualQuasitriangularBracket ω z.val).rTensor C :=
          TensorProduct.ext' fun _ _ ↦ rfl
        exact congr($heq t)
      have had_l : ∀ (z : DualQuasitriangular C) (t : C ⊗[R] C),
          (LieAlgebra.ad R (DualQuasitriangular C) z).lTensor (DualQuasitriangular C)
              (TensorProduct.map ι ι t) =
            TensorProduct.map ι ι ((dualQuasitriangularBracket ω z.val).lTensor C t) := fun z t ↦ by
        have heq : (LieAlgebra.ad R (DualQuasitriangular C) z).lTensor (DualQuasitriangular C) ∘ₗ
            TensorProduct.map ι ι =
          TensorProduct.map ι ι ∘ₗ (dualQuasitriangularBracket ω z.val).lTensor C :=
          TensorProduct.ext' fun _ _ ↦ rfl
        exact congr($heq t)
      rw [LieBialgebra.lie_tensor_eq_rTensor_add_lTensor,
        LieBialgebra.lie_tensor_eq_rTensor_add_lTensor, cobracket_apply, cobracket_apply,
        cobracket_apply, hval, cobracket_dualQuasitriangularBracket (skew_of_isAlt hAlt),
        had_r, had_l, had_r, had_l, map_sub, map_sub, map_add]
      abel }

/-- `bilinForm ω` is a weak symplectic `2`-cocycle on `DualQuasitriangular C`. -/
theorem isWeakSymplecticCocycle {ω : LinearMap.BilinForm R C}
    (hAlt : ω.IsAlt) (hco : SatisfiesCoCYBE ω) :
    @LieAlgebra.IsWeakSymplecticCocycle R (DualQuasitriangular C) _
      (lieRing hAlt hco) (lieAlgebra hAlt hco) (bilinForm ω) :=
  ⟨fun x ↦ hAlt x.val, fun x y z ↦
    weak_symplectic_of_satisfiesCoCYBE (skew_of_isAlt hAlt) hco x.val y.val z.val⟩

end LieBialgebra

end DualQuasitriangular

end LieCoalgebra

/-! ### 3. Finite-Dimensional Quasitriangular / Dual-Quasitriangular Correspondence -/

namespace LieAlgebra

open _root_.LieAlgebra

section RMatrixBilinForm

variable {R : Type u} {L : Type v} [CommRing R] [AddCommGroup L] [Module R L]

/-- Evaluation bilinear form `ω_r(α, β) = pairDualEval α β r` on `Module.Dual R L` attached to
`r : L ⊗[R] L`. -/
def rMatrixBilinForm (r : L ⊗[R] L) : LinearMap.BilinForm R (Module.Dual R L) :=
  (Module.Dual.eval R L).comp (rMatrixSharp r)

/-- Definitional unfolding of `LieAlgebra.rMatrixBilinForm`. -/
theorem rMatrixBilinForm_def (r : L ⊗[R] L) :
    rMatrixBilinForm r = (Module.Dual.eval R L).comp (rMatrixSharp r) := by rfl

@[simp, grind =] theorem rMatrixBilinForm_apply (r : L ⊗[R] L) (α β : Module.Dual R L) :
    rMatrixBilinForm r α β = pairDualEval α β r := apply_rMatrixSharp r α β

@[simp, grind =] theorem rMatrixBilinForm_zero : rMatrixBilinForm (0 : L ⊗[R] L) = 0 := by
  ext; simp

@[simp, grind =] theorem rMatrixBilinForm_add (r s : L ⊗[R] L) :
    rMatrixBilinForm (r + s) = rMatrixBilinForm r + rMatrixBilinForm s := by ext; simp

@[simp, grind =] theorem rMatrixBilinForm_smul (c : R) (r : L ⊗[R] L) :
    rMatrixBilinForm (c • r) = c • rMatrixBilinForm r := by ext; simp

@[simp, grind =] theorem rMatrixBilinForm_neg (r : L ⊗[R] L) :
    rMatrixBilinForm (-r) = -rMatrixBilinForm r := by ext; simp

private lemma rMatrixBilinForm_tmul_left (a b : L) (α : Module.Dual R L) :
    rMatrixBilinForm (a ⊗ₜ[R] b) α = α a • Module.Dual.eval R L b := by ext; simp

private lemma rMatrixBilinForm_tmul_flip (a b : L) (β : Module.Dual R L) :
    (rMatrixBilinForm (a ⊗ₜ[R] b)).flip β = β b • Module.Dual.eval R L a := by
  ext; simp [mul_comm]

/-- Skew-symmetry of `rMatrixBilinForm r` when `IsSkewSymmRMatrix r`. -/
theorem IsSkewSymmRMatrix.rMatrixBilinForm_swap {r : L ⊗[R] L} (hr : IsSkewSymmRMatrix r)
    (α β : Module.Dual R L) : rMatrixBilinForm r α β = -rMatrixBilinForm r β α := by
  rw [rMatrixBilinForm_apply, rMatrixBilinForm_apply, hr.pairDualEval_swap]

/-- Every antisymmetrized tensor `t - rTensorSwap R L t` induces an alternating bilinear form. -/
theorem isAlt_rMatrixBilinForm_of_sub_rTensorSwap (t : L ⊗[R] L) :
    (rMatrixBilinForm (t - rTensorSwap R L t)).IsAlt := fun α ↦ by
  rw [rMatrixBilinForm_apply, map_sub, pairDualEval_rTensorSwap, sub_self]

/-- Over `[NoZeroSMulDivisors ℕ R]`, every skew-symmetric `2`-tensor induces an alternating
bilinear form. -/
theorem IsSkewSymmRMatrix.isAlt_rMatrixBilinForm [NoZeroSMulDivisors ℕ R] {r : L ⊗[R] L}
    (hr : IsSkewSymmRMatrix r) : (rMatrixBilinForm r).IsAlt := fun α ↦ by
  have h2 : (2 : ℕ) • rMatrixBilinForm r α α = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr (IsSkewSymmRMatrix.rMatrixBilinForm_swap hr α α)
  exact (eq_zero_or_eq_zero_of_smul_eq_zero h2).resolve_left (by decide)

end RMatrixBilinForm

section FiniteDimensionalCorrespondence

variable (K : Type u) (L : Type v) [Field K] [AddCommGroup L] [Module K L] [FiniteDimensional K L]

/-- Canonical `K`-linear isomorphism `(L ⊗[K] L) ≃ₗ[K] LinearMap.BilinForm K (Module.Dual K L)`
sending `r` to `rMatrixBilinForm r`. -/
noncomputable def rMatrixBilinFormEquiv :
    (L ⊗[K] L) ≃ₗ[K] LinearMap.BilinForm K (Module.Dual K L) :=
  TensorProduct.congr (Module.evalEquiv K L) (Module.evalEquiv K L) ≪≫ₗ
    TensorProduct.dualDistribEquiv K (Module.Dual K L) (Module.Dual K L) ≪≫ₗ
    (LieCoalgebra.bilinFormEquivTensorDual K (Module.Dual K L)).symm

variable {K L}

/-- Definitional unfolding of `LieAlgebra.rMatrixBilinFormEquiv`. -/
theorem rMatrixBilinFormEquiv_def :
    rMatrixBilinFormEquiv K L =
      TensorProduct.congr (Module.evalEquiv K L) (Module.evalEquiv K L) ≪≫ₗ
        TensorProduct.dualDistribEquiv K (Module.Dual K L) (Module.Dual K L) ≪≫ₗ
        (LieCoalgebra.bilinFormEquivTensorDual K (Module.Dual K L)).symm := by rfl

@[simp, grind =] theorem rMatrixBilinFormEquiv_apply (r : L ⊗[K] L) :
    rMatrixBilinFormEquiv K L r = rMatrixBilinForm r := by
  induction r using TensorProduct.inductionOn with
  | tmul => ext; simp [rMatrixBilinFormEquiv_def, mul_comm]
  | add _ _ hr₁ hr₂ => rw [map_add, rMatrixBilinForm_add, hr₁, hr₂]

@[simp] theorem rMatrixBilinForm_rMatrixBilinFormEquiv_symm
    (ω : LinearMap.BilinForm K (Module.Dual K L)) :
    rMatrixBilinForm ((rMatrixBilinFormEquiv K L).symm ω) = ω := by
  rw [← rMatrixBilinFormEquiv_apply, LinearEquiv.apply_symm_apply]

end FiniteDimensionalCorrespondence

section FiniteDimensionalLieCorrespondence

variable {K : Type u} {L : Type v} [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]

private lemma eval_rid_map_dualCobracket (x y : L) (α : Module.Dual K L) :
    TensorProduct.rid K (Module.Dual K L)
        (TensorProduct.map LinearMap.id (Module.Dual.eval K L y) (dualCobracket K L α)) x =
      α ⁅x, y⁆ := by
  change Module.Dual.eval K L x _ = α ⁅x, y⁆
  have h : (Module.Dual.eval K L x) ∘ₗ (TensorProduct.rid K (Module.Dual K L)).toLinearMap ∘ₗ
      TensorProduct.map LinearMap.id (Module.Dual.eval K L y) =
    LinearMap.mul' K K ∘ₗ TensorProduct.map (Module.Dual.eval K L x) (Module.Dual.eval K L y) :=
    TensorProduct.ext' fun _ _ ↦ by simp [mul_comm]
  exact (congr($h (dualCobracket K L α))).trans (mul_map_eval_dualCobracket α x y)

/-- **Dual Quasitriangular / Coboundary Bracket Correspondence**: `[α, β]_{ω_r}(x) =
⟨α ⊗ β, δ_r(x)⟩` on `(Module.Dual K L, dualCobracket K L)`. -/
theorem dualQuasitriangularBracketFor_dualCobracket_rMatrixBilinForm_apply
    (r : L ⊗[K] L) (α β : Module.Dual K L) (x : L) :
    LieCoalgebra.dualQuasitriangularBracketFor (dualCobracket K L) (rMatrixBilinForm r) α β x =
      pairDualEval α β (rMatrixCobracket r x) := by
  induction r using TensorProduct.inductionOn with
  | tmul a b =>
    rw [LieCoalgebra.dualQuasitriangularBracketFor_apply, rMatrixBilinForm_tmul_flip,
      rMatrixBilinForm_tmul_left, TensorProduct.map_smul_right, TensorProduct.map_smul_right,
      LinearMap.smul_apply, LinearMap.smul_apply, map_smul, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.smul_apply, eval_rid_map_dualCobracket,
      eval_rid_map_dualCobracket, rMatrixCobracket_tmul, map_add, pairDualEval_tmul,
      pairDualEval_tmul, smul_eq_mul, smul_eq_mul]; ring
  | add r₁ r₂ hr₁ hr₂ =>
    have hc : rMatrixCobracket (r₁ + r₂) x = rMatrixCobracket r₁ x + rMatrixCobracket r₂ x := by
      simp [lie_add]
    rw [rMatrixBilinForm_add, LieCoalgebra.dualQuasitriangularBracketFor_add,
      LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply, hc, map_add, hr₁, hr₂]

private lemma mul_map_dualCobracket_bilin
    (F G : (L ⊗[K] L) →ₗ[K] Module.Dual K (Module.Dual K L))
    (ξ α β γ : Module.Dual K L)
    (B : (L ⊗[K] L) →ₗ[K] (L ⊗[K] L) →ₗ[K] (L ⊗[K] (L ⊗[K] L)))
    (htmul : ∀ a b c d : L,
      LinearMap.mul' K K (TensorProduct.map (F (a ⊗ₜ[K] b)) (G (c ⊗ₜ[K] d))
          (dualCobracket K L ξ)) = tripleDualEval α β γ (B (a ⊗ₜ[K] b) (c ⊗ₜ[K] d)))
    (u v : L ⊗[K] L) :
    LinearMap.mul' K K (TensorProduct.map (F u) (G v) (dualCobracket K L ξ)) =
      tripleDualEval α β γ (B u v) := by
  induction u using TensorProduct.inductionOn with
  | tmul a b =>
    induction v using TensorProduct.inductionOn with
    | tmul c d => exact htmul a b c d
    | add _ _ hv₁ hv₂ =>
      rw [map_add, TensorProduct.map_add_right, LinearMap.add_apply, map_add, map_add, map_add,
        hv₁, hv₂]
  | add _ _ hu₁ hu₂ =>
    rw [map_add, TensorProduct.map_add_left, LinearMap.add_apply, map_add, map_add,
      LinearMap.add_apply, map_add, hu₁, hu₂]

/-- **Co-CYBE / CYBE Pairing Identity**: `coCYBEFormFor (dualCobracket K L) (rMatrixBilinForm r)
α β γ = tripleDualEval α β γ (cybeTensor r)`. -/
theorem coCYBEFormFor_dualCobracket_rMatrixBilinForm
    (r : L ⊗[K] L) (α β γ : Module.Dual K L) :
    LieCoalgebra.coCYBEFormFor (dualCobracket K L) (rMatrixBilinForm r) α β γ =
      tripleDualEval α β γ (cybeTensor r) := by
  let LSlot (ξ : Module.Dual K L) : (L ⊗[K] L) →ₗ[K] Module.Dual K (Module.Dual K L) :=
    { toFun := fun u ↦ rMatrixBilinForm u ξ
      map_add' := fun _ _ ↦ by rw [rMatrixBilinForm_add, LinearMap.add_apply]
      map_smul' := fun _ _ ↦ by rw [rMatrixBilinForm_smul, LinearMap.smul_apply]; rfl }
  let RSlot (ξ : Module.Dual K L) : (L ⊗[K] L) →ₗ[K] Module.Dual K (Module.Dual K L) :=
    { toFun := fun u ↦ (rMatrixBilinForm u).flip ξ
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
  have h1 := mul_map_dualCobracket_bilin (RSlot β) (RSlot γ) α α β γ cybeBracket1213
    (fun a b c d ↦ by
      change LinearMap.mul' K K (TensorProduct.map ((rMatrixBilinForm (a ⊗ₜ[K] b)).flip β)
        ((rMatrixBilinForm (c ⊗ₜ[K] d)).flip γ) (dualCobracket K L α)) = _
      rw [rMatrixBilinForm_tmul_flip, rMatrixBilinForm_tmul_flip, TensorProduct.map_smul_left,
        TensorProduct.map_smul_right, LinearMap.smul_apply, LinearMap.smul_apply, map_smul,
        map_smul, mul_map_eval_dualCobracket, cybeBracket1213_tmul, tripleDualEval_tmul,
        smul_eq_mul, smul_eq_mul]; ring) r r
  have h2 := mul_map_dualCobracket_bilin (LSlot α) (LSlot β) γ α β γ cybeBracket1323
    (fun a b c d ↦ by
      change LinearMap.mul' K K (TensorProduct.map (rMatrixBilinForm (a ⊗ₜ[K] b) α)
        (rMatrixBilinForm (c ⊗ₜ[K] d) β) (dualCobracket K L γ)) = _
      rw [rMatrixBilinForm_tmul_left, rMatrixBilinForm_tmul_left, TensorProduct.map_smul_left,
        TensorProduct.map_smul_right, LinearMap.smul_apply, LinearMap.smul_apply, map_smul,
        map_smul, mul_map_eval_dualCobracket, cybeBracket1323_tmul, tripleDualEval_tmul,
        smul_eq_mul, smul_eq_mul]) r r
  have h3 := mul_map_dualCobracket_bilin (LSlot α) (RSlot γ) β α β γ cybeBracket1223
    (fun a b c d ↦ by
      change LinearMap.mul' K K (TensorProduct.map (rMatrixBilinForm (a ⊗ₜ[K] b) α)
        ((rMatrixBilinForm (c ⊗ₜ[K] d)).flip γ) (dualCobracket K L β)) = _
      rw [rMatrixBilinForm_tmul_left, rMatrixBilinForm_tmul_flip, TensorProduct.map_smul_left,
        TensorProduct.map_smul_right, LinearMap.smul_apply, LinearMap.smul_apply, map_smul,
        map_smul, mul_map_eval_dualCobracket, cybeBracket1223_tmul, tripleDualEval_tmul,
        smul_eq_mul, smul_eq_mul]; ring) r r
  change LinearMap.mul' K K (TensorProduct.map (RSlot β r) (RSlot γ r) (dualCobracket K L α)) +
      LinearMap.mul' K K (TensorProduct.map (LSlot α r) (LSlot β r) (dualCobracket K L γ)) +
      LinearMap.mul' K K (TensorProduct.map (LSlot α r) (RSlot γ r) (dualCobracket K L β)) = _
  rw [h1, h2, h3, tripleDualEval_cybeTensor]; abel

/-- **Finite-Dimensional Quasitriangular / Dual-Quasitriangular CYBE Equivalence**:
`rMatrixBilinForm r` solves `SatisfiesCoCYBEFor (dualCobracket K L)` if and only if
`SatisfiesCYBE r`. -/
theorem satisfiesCoCYBEFor_dualCobracket_rMatrixBilinForm_iff (r : L ⊗[K] L) :
    LieCoalgebra.SatisfiesCoCYBEFor (dualCobracket K L) (rMatrixBilinForm r) ↔
      SatisfiesCYBE r := by
  rw [LieCoalgebra.satisfiesCoCYBEFor_iff, satisfiesCYBE_iff]
  refine ⟨fun h ↦ ?_, fun h α β γ ↦ ?_⟩
  · let b := Module.Free.chooseBasis K L
    let b₃ := b.tensorProduct (b.tensorProduct b)
    apply b₃.repr.injective; rw [map_zero]; ext ⟨i, j, k⟩
    have hcoord : b₃.coord (i, j, k) = tripleDualEval (b.coord i) (b.coord j) (b.coord k) :=
      TensorProduct.ext_threefold' fun _ _ _ ↦ by simp [b₃]; ring
    exact (DFunLike.congr_fun hcoord (cybeTensor r)).trans
      ((coCYBEFormFor_dualCobracket_rMatrixBilinForm r (b.coord i) (b.coord j)
        (b.coord k)).symm.trans (h (b.coord i) (b.coord j) (b.coord k)))
  · rw [coCYBEFormFor_dualCobracket_rMatrixBilinForm, h, map_zero]

/-- Any bilinear form `ω` on `Module.Dual K L` solves `SatisfiesCoCYBEFor (dualCobracket K L)` if
and only if `(rMatrixBilinFormEquiv K L).symm ω` solves `SatisfiesCYBE`. -/
theorem satisfiesCoCYBEFor_dualCobracket_iff (ω : LinearMap.BilinForm K (Module.Dual K L)) :
    LieCoalgebra.SatisfiesCoCYBEFor (dualCobracket K L) ω ↔
      SatisfiesCYBE ((rMatrixBilinFormEquiv K L).symm ω) := by
  rw [← satisfiesCoCYBEFor_dualCobracket_rMatrixBilinForm_iff,
    rMatrixBilinForm_rMatrixBilinFormEquiv_symm]

end FiniteDimensionalLieCorrespondence

end LieAlgebra

/-! ### 4. Domain-Authentic `[Nontrivial R]` Positive and Negative Witnesses -/

namespace LieCoalgebra

open _root_.LieCoalgebra

namespace AffineLineDual

open _root_.LieCoalgebra.AffineLineDual

variable (R : Type u) [CommRing R]

/-- Standard symplectic alternating bilinear form `ω(x, y) = x.1 * y.2 - x.2 * y.1` on
`AffineLineDual R`. -/
def symplecticForm : LinearMap.BilinForm R (AffineLineDual R) :=
  LinearMap.mk₂ R (fun x y ↦ x.1 * y.2 - x.2 * y.1)
    (fun _ _ _ ↦ by dsimp; ring) (fun _ _ _ ↦ by dsimp; ring)
    (fun _ _ _ ↦ by dsimp; ring) (fun _ _ _ ↦ by dsimp; ring)

variable {R}

@[simp, grind =] theorem symplecticForm_apply (x y : AffineLineDual R) :
    symplecticForm R x y = x.1 * y.2 - x.2 * y.1 := by rfl

/-- `AffineLineDual.symplecticForm R` is alternating over every commutative ring `R`. -/
theorem isAlt_symplecticForm : (symplecticForm R).IsAlt := fun x ↦ by
  simp [symplecticForm_apply, mul_comm]

/-- Explicit formula `[x, y]_ω = (x.1 * y.2 - x.2 * y.1) • e₀` on `AffineLineDual R`. -/
theorem dualQuasitriangularBracket_symplecticForm_apply (x y : AffineLineDual R) :
    dualQuasitriangularBracket (symplecticForm R) x y = (x.1 * y.2 - x.2 * y.1) • e₀ R := by
  rw [dualQuasitriangularBracket_apply, cobracket_apply, cobracket_apply]; ext <;> simp <;> ring

/-- `AffineLineDual.symplecticForm R` solves `SatisfiesCoCYBE` over every commutative ring `R`. -/
theorem satisfiesCoCYBE_symplecticForm : SatisfiesCoCYBE (symplecticForm R) := by
  rw [satisfiesCoCYBE_iff_apply_left]; intro x y z
  rw [dualQuasitriangularBracket_symplecticForm_apply, cobracket_apply]
  simp only [map_smul, map_sub, TensorProduct.map_tmul, LinearMap.mul'_apply,
    LinearMap.smul_apply, symplecticForm_apply, fst_e₀, snd_e₀, fst_e₁, snd_e₁, smul_eq_mul]
  ring

variable (R) in
/-- Nontrivial dual quasitriangular `LieBialgebra` witness on
`DualQuasitriangular (AffineLineDual R)`. -/
theorem dualQuasitriangularLieBialgebra :
    @LieBialgebra R (DualQuasitriangular (AffineLineDual R)) _
      (DualQuasitriangular.lieRing isAlt_symplecticForm satisfiesCoCYBE_symplecticForm)
      (DualQuasitriangular.lieAlgebra isAlt_symplecticForm satisfiesCoCYBE_symplecticForm)
      inferInstance :=
  @DualQuasitriangular.lieBialgebra R (AffineLineDual R) _ _ _ _
    (symplecticForm R) isAlt_symplecticForm satisfiesCoCYBE_symplecticForm

/-- Over `[Nontrivial R]`, `symplecticForm R` yields a non-abelian dual quasitriangular Lie
bialgebra on `AffineLineDual R` with both nonzero cobracket and nonzero Lie bracket. -/
theorem exists_nontrivial_dualQuasitriangular [Nontrivial R] :
    ∃ ω : LinearMap.BilinForm R (AffineLineDual R),
      ω ≠ 0 ∧ ω.IsAlt ∧ SatisfiesCoCYBE ω ∧
      dualQuasitriangularBracket ω (e₀ R) (e₁ R) ≠ 0 ∧ cobracket (R := R) (e₁ R) ≠ 0 := by
  refine ⟨symplecticForm R, ?_, isAlt_symplecticForm, satisfiesCoCYBE_symplecticForm, ?_, ?_⟩
  · intro h0; have hval : symplecticForm R (e₀ R) (e₁ R) = 0 := by rw [h0]; rfl
    simp at hval
  · rw [dualQuasitriangularBracket_symplecticForm_apply]
    intro h0; have h1 := congrArg Prod.fst h0; simp at h1
  · intro h0
    have hval := congrArg (fun t ↦ LinearMap.mul' R R
      (TensorProduct.map (LinearMap.fst R R R) (LinearMap.snd R R R) t)) h0
    rw [cobracket_apply] at hval; simp at hval

end AffineLineDual

section HeisenbergNegativeWitness

variable (R : Type u) [CommRing R]

/-- `heisenbergLieCoalgebra R` satisfies `LieCoalgebra.IsAlternating` over every `CommRing R`. -/
theorem heisenbergLieCoalgebra_isAlternating :
    @IsAlternating R (Fin 3 → R) _ _ _ (heisenbergLieCoalgebra R).toLieCoalgebraStruct := by
  let _ : LieCoalgebra R (Fin 3 → R) := heisenbergLieCoalgebra R
  refine ⟨fun f x ↦ ?_⟩
  let e : Fin 3 → (Fin 3 → R) := fun i ↦ Pi.single i 1
  have hc : cobracket (R := R) x = x 2 • (e 0 ⊗ₜ[R] e 1 - e 1 ⊗ₜ[R] e 0) := rfl
  rw [hc, map_smul, map_smul, mul_map_self_tmul_sub_tmul, smul_zero]

/-- Alternating bilinear form `ω(x, y) = x 0 * y 1 - x 1 * y 0` on `Fin 3 → R`. -/
def heisenbergAltForm : LinearMap.BilinForm R (Fin 3 → R) :=
  LinearMap.mk₂ R (fun x y ↦ x 0 * y 1 - x 1 * y 0)
    (fun _ _ _ ↦ by dsimp; ring) (fun _ _ _ ↦ by dsimp; ring)
    (fun _ _ _ ↦ by dsimp; ring) (fun _ _ _ ↦ by dsimp; ring)

variable {R}

@[simp, grind =] theorem heisenbergAltForm_apply (x y : Fin 3 → R) :
    heisenbergAltForm R x y = x 0 * y 1 - x 1 * y 0 := by rfl

/-- `heisenbergAltForm R` is alternating over every commutative ring `R`. -/
theorem isAlt_heisenbergAltForm : (heisenbergAltForm R).IsAlt := fun x ↦ by
  simp [heisenbergAltForm_apply, mul_comm]

/-- Negative witness over `[Nontrivial R]`: on `heisenbergLieCoalgebra R`, the alternating form
`heisenbergAltForm R` violates `SatisfiesCoCYBE` at `(e₀, e₁, e₂)`. -/
theorem not_satisfiesCoCYBE_heisenbergAltForm [Nontrivial R] :
    ¬ @SatisfiesCoCYBE R (Fin 3 → R) _ _ _
        (heisenbergLieCoalgebra R).toLieCoalgebraStruct (heisenbergAltForm R) := by
  let _ : LieCoalgebra R (Fin 3 → R) := heisenbergLieCoalgebra R
  intro hco
  let e : Fin 3 → (Fin 3 → R) := fun i ↦ Pi.single i 1
  have hval : coCYBEFormFor (cobracket (R := R)) (heisenbergAltForm R) (e 0) (e 1) (e 2) = 0 :=
    hco (e 0) (e 1) (e 2)
  have hc0 : cobracket (R := R) (e 0) = 0 := by
    change (e 0 2) • (e 0 ⊗ₜ[R] e 1 - e 1 ⊗ₜ[R] e 0) = 0; simp [e]
  have hc1 : cobracket (R := R) (e 1) = 0 := by
    change (e 1 2) • (e 0 ⊗ₜ[R] e 1 - e 1 ⊗ₜ[R] e 0) = 0; simp [e]
  have hc2 : cobracket (R := R) (e 2) = e 0 ⊗ₜ[R] e 1 - e 1 ⊗ₜ[R] e 0 := by
    change (e 2 2) • (e 0 ⊗ₜ[R] e 1 - e 1 ⊗ₜ[R] e 0) = _; simp [e]
  rw [coCYBEFormFor_def, hc0, hc1, hc2] at hval; simp [e] at hval

end HeisenbergNegativeWitness

end LieCoalgebra

end PaperLib

end
