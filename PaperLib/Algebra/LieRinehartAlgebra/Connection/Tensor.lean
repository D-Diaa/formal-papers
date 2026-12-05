module

public import PaperLib.Algebra.LieRinehartAlgebra.Connection.Curvature
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Internal `Hom`, Dual, Endomorphism, and Tensor Product Connections and Bianchi Identity

Building on `PaperLib.Algebra.LieRinehartAlgebra.Connection.Curvature`, this module constructs
functorial connection operations on `Hom`, dual, endomorphism, and tensor product modules, proves
the Maurer–Cartan gauge-shift formula and the Bianchi identity, and provides `[Nontrivial R]`
flat vs. curved separation witnesses:

1. **Internal `Hom` and endomorphism connections**: `Connection.hom`, `Connection.curvatureEnd_hom`,
   `Connection.endConnection`, the Maurer–Cartan shift `Connection.curvatureEnd_vadd`, and the
   Bianchi identity `Connection.bianchi_identity`.
2. **Dual and tensor product connections**: `Connection.dual`, `Connection.curvatureEnd_dual`,
   `Connection.tensorProduct`, uniqueness `Connection.eq_tensorProduct_of_tmul`, and
   `Connection.curvatureEnd_tensorProduct`.
3. **`[Nontrivial R]` curved vs. flat separation witnesses**:
   `LieRinehartAlgebra.twistedMvPolyConnection` on `MvPolynomial (Fin 2) R`,
   `not_isFlat_twistedMvPolyConnection`, `exists_isFlat_and_exists_not_isFlat`, and
   `not_lieRinehartModule_zeroAction`.

## Main declarations

- `LieRinehartAlgebra.Connection.hom`, `LieRinehartAlgebra.Connection.dual`,
  `LieRinehartAlgebra.Connection.endConnection`, `LieRinehartAlgebra.Connection.curvatureEnd_vadd`,
  `LieRinehartAlgebra.Connection.bianchi_identity`, `LieRinehartAlgebra.Connection.tensorProduct`,
  `LieRinehartAlgebra.Connection.curvatureEnd_tensorProduct`
- `LieRinehartAlgebra.twistedMvPolyConnection`,
  `LieRinehartAlgebra.not_isFlat_twistedMvPolyConnection`,
  `LieRinehartAlgebra.exists_isFlat_and_exists_not_isFlat`,
  `LieRinehartAlgebra.not_lieRinehartModule_zeroAction`
-/

@[expose] public section

open scoped TensorProduct LieRinehartAlgebra

namespace LieRinehartAlgebra
namespace Connection

/-! ### Internal `Hom`, dual, endomorphism, and tensor product connections and Bianchi identity -/

section HomDualEndTensor

section HomAndEnd
variable {R A L M M₁ M₂ : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [LieRing L] [Module R L] [Module A L] [LieRingModule L A]
  [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
  [AddCommGroup M₁] [Module R M₁] [Module A M₁] [IsScalarTower R A M₁]
  [AddCommGroup M₂] [Module R M₂] [Module A M₂] [IsScalarTower R A M₂]

/-- Induced `(A, L)`-connection on `M₁ →ₗ[A] M₂`, defined by
`(conn₁.hom conn₂ x f) m₁ = conn₂ x (f m₁) - f (conn₁ x m₁)`. -/
def hom (conn₁ : Connection R A L M₁) (conn₂ : Connection R A L M₂) :
    Connection R A L (M₁ →ₗ[A] M₂) where
  toFun x :=
    { toFun := fun f ↦
        { toFun := fun m₁ ↦ conn₂ x (f m₁) - f (conn₁ x m₁)
          map_add' := fun _ _ ↦ by simp only [map_add]; abel
          map_smul' := fun _ _ ↦ by
            simp only [LinearMap.map_smul, leibniz, map_add, RingHom.id_apply, smul_sub]; abel }
      map_add' := fun f g ↦ LinearMap.ext fun m₁ ↦ by
        change conn₂ x ((f + g) m₁) - (f + g) (conn₁ x m₁) =
          (conn₂ x (f m₁) - f (conn₁ x m₁)) + (conn₂ x (g m₁) - g (conn₁ x m₁))
        simp only [LinearMap.add_apply, map_add]; abel
      map_smul' := fun r f ↦ LinearMap.ext fun m₁ ↦ by
        change conn₂ x ((r • f) m₁) - (r • f) (conn₁ x m₁) = r • (conn₂ x (f m₁) - f (conn₁ x m₁))
        simp only [LinearMap.smul_apply, map_smul, smul_sub] }
  map_add' x y := LinearMap.ext fun f ↦ LinearMap.ext fun m₁ ↦ by
    change conn₂ (x + y) (f m₁) - f (conn₁ (x + y) m₁) =
      (conn₂ x (f m₁) - f (conn₁ x m₁)) + (conn₂ y (f m₁) - f (conn₁ y m₁))
    rw [add_apply, add_apply, map_add]; abel
  map_smul' r x := LinearMap.ext fun f ↦ LinearMap.ext fun m₁ ↦ by
    change conn₂ (r • x) (f m₁) - f (conn₁ (r • x) m₁) = r • (conn₂ x (f m₁) - f (conn₁ x m₁))
    rw [smul_apply, smul_apply, LinearMap.map_smul_of_tower, smul_sub]
  map_smul_left' a x f := LinearMap.ext fun m₁ ↦ by
    change conn₂ (a • x) (f m₁) - f (conn₁ (a • x) m₁) = a • (conn₂ x (f m₁) - f (conn₁ x m₁))
    simp only [map_smul_left, LinearMap.map_smul, smul_sub]
  leibniz' x a f := LinearMap.ext fun m₁ ↦ by
    change conn₂ x ((a • f) m₁) - (a • f) (conn₁ x m₁) =
      ⁅x, a⁆ • f m₁ + a • (conn₂ x (f m₁) - f (conn₁ x m₁))
    simp only [LinearMap.smul_apply, leibniz, smul_sub]; abel

@[simp, grind =] theorem hom_apply (conn₁ : Connection R A L M₁) (conn₂ : Connection R A L M₂)
    (x : L) (f : M₁ →ₗ[A] M₂) (m₁ : M₁) :
    conn₁.hom conn₂ x f m₁ = conn₂ x (f m₁) - f (conn₁ x m₁) := rfl

/-- Curvature of `conn₁.hom conn₂` on `M₁ →ₗ[A] M₂`:
`R_{conn₁.hom conn₂}(x, y)(f) = R_{conn₂}(x, y) ∘ₗ f - f ∘ₗ R_{conn₁}(x, y)`. -/
theorem curvatureEnd_hom (conn₁ : Connection R A L M₁) (conn₂ : Connection R A L M₂)
    (x y : L) (f : M₁ →ₗ[A] M₂) :
    (conn₁.hom conn₂).curvatureEnd x y f =
      (conn₂.curvatureEnd x y) ∘ₗ f - f ∘ₗ (conn₁.curvatureEnd x y) := by
  ext m₁
  simp only [curvatureEnd_apply, hom_apply, map_sub, LinearMap.sub_apply, LinearMap.comp_apply]
  abel

/-- If `conn₁` and `conn₂` are flat, then `conn₁.hom conn₂` is flat. -/
theorem IsFlat.hom {conn₁ : Connection R A L M₁} {conn₂ : Connection R A L M₂}
    (h₁ : conn₁.IsFlat) (h₂ : conn₂.IsFlat) : (conn₁.hom conn₂).IsFlat := by
  intro x y; ext f m₁; rw [curvatureEnd_hom, h₁ x y, h₂ x y]; simp

/-- Induced endomorphism connection `conn.endConnection := conn.hom conn` on `Module.End A M`. -/
def endConnection (conn : Connection R A L M) : Connection R A L (Module.End A M) := conn.hom conn

/-- `conn.endConnection` is definitionally the internal `Hom` connection `conn.hom conn`. -/
theorem endConnection_def (conn : Connection R A L M) : conn.endConnection = conn.hom conn := rfl

@[simp, grind =] theorem endConnection_apply (conn : Connection R A L M) (x : L)
    (T : Module.End A M) (m : M) : conn.endConnection x T m = conn x (T m) - T (conn x m) := rfl

/-- Curvature of `conn.endConnection` acts by commutator with `R_∇(x, y)` in `Module.End A M`. -/
theorem curvatureEnd_endConnection (conn : Connection R A L M) (x y : L) (T : Module.End A M) :
    conn.endConnection.curvatureEnd x y T =
      (conn.curvatureEnd x y) ∘ₗ T - T ∘ₗ (conn.curvatureEnd x y) :=
  curvatureEnd_hom conn conn x y T

/-- If `conn` is flat, then `conn.endConnection` is flat. -/
theorem IsFlat.endConnection {conn : Connection R A L M} (hconn : conn.IsFlat) :
    conn.endConnection.IsFlat := hconn.hom hconn

/-- Maurer–Cartan gauge-shift formula for the curvature of `Φ +ᵥ conn`:
`R_{Φ +ᵥ conn}(x, y) = R_∇(x, y) + conn.endConnection x (Φ y) - conn.endConnection y (Φ x)
  - Φ ⁅x, y⁆ + (Φ x ∘ₗ Φ y - Φ y ∘ₗ Φ x)`. -/
theorem curvatureEnd_vadd [IsScalarTower R A L] (Φ : L →ₗ[A] Module.End A M)
    (conn : Connection R A L M) (x y : L) :
    (Φ +ᵥ conn).curvatureEnd x y =
      conn.curvatureEnd x y + conn.endConnection x (Φ y) - conn.endConnection y (Φ x) -
        Φ ⁅x, y⁆ + (Φ x ∘ₗ Φ y - Φ y ∘ₗ Φ x) := by
  ext m
  simp only [curvatureEnd_apply, vadd_apply, map_add, LinearMap.add_apply, LinearMap.sub_apply,
    endConnection_apply, LinearMap.comp_apply]
  abel

/-- **Bianchi identity** for an `(A, L)`-connection `conn`:
`∇^{\mathrm{End}}_x(R_∇(y, z)) + ∇^{\mathrm{End}}_y(R_∇(z, x)) + ∇^{\mathrm{End}}_z(R_∇(x, y))
  = R_∇(⁅x, y⁆, z) + R_∇(⁅y, z⁆, x) + R_∇(⁅z, x⁆, y)`. -/
theorem bianchi_identity (conn : Connection R A L M) (x y z : L) :
    conn.endConnection x (conn.curvatureEnd y z) + conn.endConnection y (conn.curvatureEnd z x) +
        conn.endConnection z (conn.curvatureEnd x y) =
      conn.curvatureEnd ⁅x, y⁆ z + conn.curvatureEnd ⁅y, z⁆ x + conn.curvatureEnd ⁅z, x⁆ y := by
  ext m; simp only [LinearMap.add_apply, endConnection_apply, curvatureEnd_apply, map_sub]
  have hjac : ⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆ = 0 := by
    rw [← lie_skew ⁅x, y⁆ z, ← lie_skew ⁅y, z⁆ x, ← lie_skew ⁅z, x⁆ y,
      ← neg_add, ← neg_add, lie_jacobi z x y, neg_zero]
  have hzero : conn ⁅⁅x, y⁆, z⁆ m + conn ⁅⁅y, z⁆, x⁆ m + conn ⁅⁅z, x⁆, y⁆ m = 0 := by
    rw [← add_apply, ← add_apply, hjac, apply_zero]
  rw [← sub_eq_zero]; refine Eq.trans ?_ hzero; abel
end HomAndEnd

section DualConnection
variable {R A L M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L] [LieRinehartAlgebra R A L]
  [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]

/-- Dual `(A, L)`-connection `conn.dual := conn.hom Connection.self` on `Module.Dual A M`. -/
def dual (conn : Connection R A L M) : Connection R A L (Module.Dual A M) := conn.hom self

/-- `conn.dual` is definitionally the internal `Hom` connection `conn.hom Connection.self`. -/
theorem dual_def (conn : Connection R A L M) : conn.dual = conn.hom self := rfl

@[simp, grind =] theorem dual_apply (conn : Connection R A L M) (x : L) (φ : Module.Dual A M)
    (m : M) : conn.dual x φ m = ⁅x, φ m⁆ - φ (conn x m) := rfl

/-- Curvature of the dual connection: `R_{conn.dual}(x, y)(φ) = -φ ∘ₗ R_∇(x, y)`. -/
theorem curvatureEnd_dual (conn : Connection R A L M) (x y : L) (φ : Module.Dual A M) :
    conn.dual.curvatureEnd x y φ = -φ.comp (conn.curvatureEnd x y) := by
  rw [dual_def, curvatureEnd_hom, isFlat_self x y, LinearMap.zero_comp, zero_sub]

/-- If `conn` is flat, then its dual connection `conn.dual` is flat. -/
theorem IsFlat.dual {conn : Connection R A L M} (hconn : conn.IsFlat) : conn.dual.IsFlat :=
  hconn.hom isFlat_self
end DualConnection

section TensorProductConnection
variable {R A L M₁ M₂ : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [LieRing L] [Module R L] [Module A L] [LieRingModule L A]
  [AddCommGroup M₁] [Module R M₁] [Module A M₁] [IsScalarTower R A M₁]
  [AddCommGroup M₂] [Module R M₂] [Module A M₂] [IsScalarTower R A M₂]

/-- Tensor product `(A, L)`-connection `conn₁.tensorProduct conn₂` on `M₁ ⊗[A] M₂`, uniquely
determined on pure tensors by `m₁ ⊗ₜ m₂ ↦ conn₁ x m₁ ⊗ₜ m₂ + m₁ ⊗ₜ conn₂ x m₂`. -/
def tensorProduct (conn₁ : Connection R A L M₁) (conn₂ : Connection R A L M₂) :
    Connection R A L (M₁ ⊗[A] M₂) where
  toFun x :=
    let F : M₁ ⊗[A] M₂ →+ M₁ ⊗[A] M₂ :=
      TensorProduct.liftAddHom
        (AddMonoidHom.mk' (fun m₁ ↦ AddMonoidHom.mk'
          (fun m₂ ↦ conn₁ x m₁ ⊗ₜ[A] m₂ + m₁ ⊗ₜ[A] conn₂ x m₂)
          (fun _ _ ↦ by simp only [map_add, TensorProduct.tmul_add]; abel))
          (fun _ _ ↦ by
            ext m₂; simp only [AddMonoidHom.mk'_apply, map_add, TensorProduct.add_tmul,
              AddMonoidHom.add_apply]; abel))
        fun _ _ _ ↦ by
          simp only [AddMonoidHom.mk'_apply, leibniz, TensorProduct.add_tmul,
            TensorProduct.tmul_add, TensorProduct.smul_tmul]; abel
    { toFun := F, map_add' := map_add F
      map_smul' := fun r u ↦ by
        induction u using TensorProduct.inductionOn with
        | tmul m₁ m₂ =>
          have hsmul : r • (m₁ ⊗ₜ[A] m₂) = (r • m₁) ⊗ₜ[A] m₂ := by
            rw [algebra_compatible_smul A r, TensorProduct.smul_tmul',
              ← algebra_compatible_smul A r]
          rw [hsmul]
          change conn₁ x (r • m₁) ⊗ₜ[A] m₂ + (r • m₁) ⊗ₜ[A] conn₂ x m₂ =
            r • (conn₁ x m₁ ⊗ₜ[A] m₂ + m₁ ⊗ₜ[A] conn₂ x m₂)
          rw [(conn₁ x).map_smul, smul_add]
          simp only [algebra_compatible_smul A r, TensorProduct.smul_tmul']
        | add _ _ ih₁ ih₂ => rw [smul_add, map_add F, map_add F, smul_add, ih₁, ih₂] }
  map_add' x y := LinearMap.ext fun u ↦
    TensorProduct.inductionOn u
      (fun m₁ m₂ ↦ by
        change (conn₁ (x + y) m₁) ⊗ₜ[A] m₂ + m₁ ⊗ₜ[A] (conn₂ (x + y) m₂) =
          ((conn₁ x m₁) ⊗ₜ[A] m₂ + m₁ ⊗ₜ[A] (conn₂ x m₂)) +
            ((conn₁ y m₁) ⊗ₜ[A] m₂ + m₁ ⊗ₜ[A] (conn₂ y m₂))
        simp only [add_apply, TensorProduct.add_tmul, TensorProduct.tmul_add]; abel)
      fun _ _ ih₁ ih₂ ↦ by rw [LinearMap.map_add, LinearMap.map_add, ih₁, ih₂]
  map_smul' r x := LinearMap.ext fun u ↦
    TensorProduct.inductionOn u
      (fun m₁ m₂ ↦ by
        change (conn₁ (r • x) m₁) ⊗ₜ[A] m₂ + m₁ ⊗ₜ[A] (conn₂ (r • x) m₂) =
          r • ((conn₁ x m₁) ⊗ₜ[A] m₂ + m₁ ⊗ₜ[A] (conn₂ x m₂))
        simp only [smul_apply, smul_add, algebra_compatible_smul A r,
          TensorProduct.smul_tmul', TensorProduct.tmul_smul])
      fun _ _ ih₁ ih₂ ↦ by rw [LinearMap.map_add, LinearMap.map_add, ih₁, ih₂]
  map_smul_left' a x u :=
    TensorProduct.inductionOn u
      (fun m₁ m₂ ↦ by
        change (conn₁ (a • x) m₁) ⊗ₜ[A] m₂ + m₁ ⊗ₜ[A] (conn₂ (a • x) m₂) =
          a • ((conn₁ x m₁) ⊗ₜ[A] m₂ + m₁ ⊗ₜ[A] (conn₂ x m₂))
        simp only [map_smul_left, smul_add, TensorProduct.smul_tmul', TensorProduct.tmul_smul])
      fun _ _ ih₁ ih₂ ↦ by rw [LinearMap.map_add, LinearMap.map_add, smul_add, ih₁, ih₂]
  leibniz' x a u :=
    TensorProduct.inductionOn u
      (fun m₁ m₂ ↦ by
        rw [TensorProduct.smul_tmul']
        change (conn₁ x (a • m₁)) ⊗ₜ[A] m₂ + (a • m₁) ⊗ₜ[A] (conn₂ x m₂) =
          ⁅x, a⁆ • (m₁ ⊗ₜ[A] m₂) + a • ((conn₁ x m₁) ⊗ₜ[A] m₂ + m₁ ⊗ₜ[A] (conn₂ x m₂))
        rw [leibniz, TensorProduct.add_tmul, smul_add, TensorProduct.smul_tmul',
          TensorProduct.smul_tmul', TensorProduct.smul_tmul', add_assoc])
      fun _ _ ih₁ ih₂ ↦ by
        rw [smul_add, LinearMap.map_add, smul_add, LinearMap.map_add, smul_add, ih₁, ih₂]; abel

@[simp, grind =] theorem tensorProduct_tmul (conn₁ : Connection R A L M₁)
    (conn₂ : Connection R A L M₂) (x : L) (m₁ : M₁) (m₂ : M₂) :
    (conn₁.tensorProduct conn₂) x (m₁ ⊗ₜ[A] m₂) =
      conn₁ x m₁ ⊗ₜ[A] m₂ + m₁ ⊗ₜ[A] conn₂ x m₂ := rfl

/-- Uniqueness of `conn₁.tensorProduct conn₂` from its Leibniz formula on pure tensors. -/
theorem eq_tensorProduct_of_tmul (conn₁ : Connection R A L M₁) (conn₂ : Connection R A L M₂)
    (conn : Connection R A L (M₁ ⊗[A] M₂))
    (h : ∀ (x : L) (m₁ : M₁) (m₂ : M₂),
      conn x (m₁ ⊗ₜ[A] m₂) = conn₁ x m₁ ⊗ₜ[A] m₂ + m₁ ⊗ₜ[A] conn₂ x m₂) :
    conn = conn₁.tensorProduct conn₂ := by
  ext x u; induction u using TensorProduct.inductionOn with
  | tmul m₁ m₂ => rw [h, tensorProduct_tmul]
  | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]

/-- Curvature of `conn₁.tensorProduct conn₂` on pure tensors:
`R_{conn₁.tensorProduct conn₂}(x, y)(m₁ ⊗ₜ m₂)
  = R_{conn₁}(x, y)(m₁) ⊗ₜ m₂ + m₁ ⊗ₜ R_{conn₂}(x, y)(m₂)`. -/
@[grind =] theorem curvatureEnd_tensorProduct_tmul (conn₁ : Connection R A L M₁)
    (conn₂ : Connection R A L M₂) (x y : L) (m₁ : M₁) (m₂ : M₂) :
    (conn₁.tensorProduct conn₂).curvatureEnd x y (m₁ ⊗ₜ[A] m₂) =
      (conn₁.curvatureEnd x y m₁) ⊗ₜ[A] m₂ + m₁ ⊗ₜ[A] (conn₂.curvatureEnd x y m₂) := by
  simp only [curvatureEnd_apply, tensorProduct_tmul, map_add,
    TensorProduct.sub_tmul, TensorProduct.tmul_sub]
  abel

/-- Operator form of the curvature of `conn₁.tensorProduct conn₂`:
`R_{conn₁.tensorProduct conn₂}(x, y) = R_{conn₁}(x, y) ⊗ id + id ⊗ R_{conn₂}(x, y)`. -/
theorem curvatureEnd_tensorProduct (conn₁ : Connection R A L M₁) (conn₂ : Connection R A L M₂)
    (x y : L) :
    (conn₁.tensorProduct conn₂).curvatureEnd x y =
      TensorProduct.map (conn₁.curvatureEnd x y) LinearMap.id +
        TensorProduct.map LinearMap.id (conn₂.curvatureEnd x y) :=
  TensorProduct.ext' fun m₁ m₂ ↦ by
    rw [LinearMap.add_apply, TensorProduct.map_tmul, TensorProduct.map_tmul,
      LinearMap.id_apply, LinearMap.id_apply, curvatureEnd_tensorProduct_tmul]

/-- If `conn₁` and `conn₂` are flat, then `conn₁.tensorProduct conn₂` is flat. -/
theorem IsFlat.tensorProduct {conn₁ : Connection R A L M₁} {conn₂ : Connection R A L M₂}
    (h₁ : conn₁.IsFlat) (h₂ : conn₂.IsFlat) : (conn₁.tensorProduct conn₂).IsFlat :=
  fun x y ↦ TensorProduct.ext' fun m₁ m₂ ↦ by
    rw [curvatureEnd_tensorProduct_tmul, h₁ x y, h₂ x y]; simp
end TensorProductConnection

end HomDualEndTensor
end Connection

/-! ### Concrete `[Nontrivial R]` separation witnesses on `MvPolynomial (Fin 2) R` -/

section Witnesses

/-- The `1`-form-twisted `(A, Der_R(A))`-connection on `A = MvPolynomial (Fin 2) R` sending
`(D, f)` to `D f + X 0 * D (X 1) * f`. -/
noncomputable def twistedMvPolyConnection (R : Type*) [CommRing R] :
    Connection R (MvPolynomial (Fin 2) R)
      (Derivation R (MvPolynomial (Fin 2) R) (MvPolynomial (Fin 2) R))
      (MvPolynomial (Fin 2) R) where
  toFun D :=
    { toFun := fun f ↦ D f + MvPolynomial.X 0 * D (MvPolynomial.X 1) * f
      map_add' := fun _ _ ↦ by simp only [map_add]; ring
      map_smul' := fun _ _ ↦ by
        simp only [Derivation.map_smul, RingHom.id_apply, smul_add, Algebra.mul_smul_comm] }
  map_add' D₁ D₂ := LinearMap.ext fun f ↦ by
    change (D₁ + D₂) f + MvPolynomial.X 0 * (D₁ + D₂) (MvPolynomial.X 1) * f =
      (D₁ f + MvPolynomial.X 0 * D₁ (MvPolynomial.X 1) * f) +
        (D₂ f + MvPolynomial.X 0 * D₂ (MvPolynomial.X 1) * f)
    simp only [_root_.add_apply]; ring
  map_smul' r D := LinearMap.ext fun f ↦ by
    change (r • D) f + MvPolynomial.X 0 * (r • D) (MvPolynomial.X 1) * f =
      r • (D f + MvPolynomial.X 0 * D (MvPolynomial.X 1) * f)
    simp only [_root_.smul_apply, smul_add, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
  map_smul_left' a D f := by
    change (a • D) f + MvPolynomial.X 0 * (a • D) (MvPolynomial.X 1) * f =
      a • (D f + MvPolynomial.X 0 * D (MvPolynomial.X 1) * f)
    simp only [_root_.smul_apply, smul_eq_mul]; ring
  leibniz' D a f := by
    change D (a * f) + MvPolynomial.X 0 * D (MvPolynomial.X 1) * (a * f) =
      D a * f + a * (D f + MvPolynomial.X 0 * D (MvPolynomial.X 1) * f)
    rw [D.leibniz, smul_eq_mul, smul_eq_mul]; ring

@[simp, grind =] theorem twistedMvPolyConnection_apply (R : Type*) [CommRing R]
    (D : Derivation R (MvPolynomial (Fin 2) R) (MvPolynomial (Fin 2) R))
    (f : MvPolynomial (Fin 2) R) :
    twistedMvPolyConnection R D f = D f + MvPolynomial.X 0 * D (MvPolynomial.X 1) * f := rfl

/-- Evaluating the curvature of `twistedMvPolyConnection R` at `(∂_{X_0}, ∂_{X_1})` and `1`
produces `1 : MvPolynomial (Fin 2) R`. -/
@[grind =] theorem twistedMvPolyConnection_curvatureEnd_pderiv (R : Type*) [CommRing R] :
    (twistedMvPolyConnection R).curvatureEnd
      (MvPolynomial.pderiv (0 : Fin 2)) (MvPolynomial.pderiv (1 : Fin 2)) 1 = 1 := by
  have hcomm : ⁅MvPolynomial.pderiv (R := R) (0 : Fin 2),
      MvPolynomial.pderiv (R := R) (1 : Fin 2)⁆ = 0 :=
    Derivation.ext fun p ↦ by
      rw [Derivation.commutator_apply, MvPolynomial.pderiv_comm, sub_self, _root_.zero_apply]
  have hne01 : (1 : Fin 2) ≠ 0 := by decide
  rw [Connection.curvatureEnd_apply, hcomm, Connection.apply_zero, sub_zero]
  simp only [twistedMvPolyConnection_apply, Derivation.map_one_eq_zero, map_zero, mul_one,
    zero_add, MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne hne01, mul_zero,
    zero_mul, add_zero, sub_zero]

/-- Over a nontrivial commutative ring `R`, `twistedMvPolyConnection R` is not flat. -/
theorem not_isFlat_twistedMvPolyConnection (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ (twistedMvPolyConnection R).IsFlat := fun hflat ↦ by
  have h1 : (twistedMvPolyConnection R).curvatureEnd
      (MvPolynomial.pderiv (0 : Fin 2)) (MvPolynomial.pderiv (1 : Fin 2)) 1 = 0 := by
    rw [hflat, LinearMap.zero_apply]
  rw [twistedMvPolyConnection_curvatureEnd_pderiv] at h1
  exact one_ne_zero h1

/-- Over a nontrivial commutative ring `R`, `MvPolynomial (Fin 2) R` has both a flat
`(A, Der_R(A))`-connection (`Connection.self`) and a non-flat `(A, Der_R(A))`-connection
(`twistedMvPolyConnection R`). -/
theorem exists_isFlat_and_exists_not_isFlat (R : Type*) [CommRing R] [Nontrivial R] :
    (∃ conn : Connection R (MvPolynomial (Fin 2) R)
        (Derivation R (MvPolynomial (Fin 2) R) (MvPolynomial (Fin 2) R))
        (MvPolynomial (Fin 2) R), conn.IsFlat) ∧
      (∃ conn' : Connection R (MvPolynomial (Fin 2) R)
        (Derivation R (MvPolynomial (Fin 2) R) (MvPolynomial (Fin 2) R))
        (MvPolynomial (Fin 2) R), ¬ conn'.IsFlat) :=
  ⟨⟨Connection.self, Connection.isFlat_self⟩,
   ⟨twistedMvPolyConnection R, not_isFlat_twistedMvPolyConnection R⟩⟩

/-- Over a nontrivial commutative ring `R`, equipping `ULift (MvPolynomial (Fin 2) R)` with the
trivial zero `LieRingModule` action of `Derivation R (MvPolynomial (Fin 2) R)
(MvPolynomial (Fin 2) R)` violates the `LieRinehartModule` anchor Leibniz rule, contrasting with
`LieRinehartModule.instSelf`. -/
theorem not_lieRinehartModule_zeroAction (R : Type*) [CommRing R] [Nontrivial R] :
    let A := MvPolynomial (Fin 2) R
    let L := Derivation R A A
    let zeroAct : LieRingModule L (ULift A) :=
      { bracket := fun _ _ ↦ ⟨0⟩
        add_lie := fun _ _ _ ↦ ULift.ext (zero_add 0).symm
        lie_add := fun _ _ _ ↦ ULift.ext (zero_add 0).symm
        leibniz_lie := fun _ _ _ ↦ ULift.ext (zero_add 0).symm }
    (LieRinehartModule A L A) ∧ ¬ (@LieRinehartModule A L (ULift A) _ _ _ _ _ _ zeroAct) := by
  intro A L zeroAct
  refine ⟨inferInstance, fun h ↦ ?_⟩
  have hleib := @LieRinehartModule.leibniz_smul A L (ULift A) _ _ _ _ _ _ zeroAct h
    (MvPolynomial.pderiv 0) (MvPolynomial.X 0) ⟨1⟩
  have hval := congrArg ULift.down hleib
  change (0 : A) = MvPolynomial.pderiv 0 (MvPolynomial.X 0) * 1 + MvPolynomial.X 0 * 0 at hval
  simp only [MvPolynomial.pderiv_X_self, mul_one, mul_zero, add_zero] at hval
  exact zero_ne_one hval
end Witnesses

end LieRinehartAlgebra
