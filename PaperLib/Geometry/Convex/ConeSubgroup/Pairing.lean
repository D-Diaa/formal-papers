module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Algebra.Monoid

/-!
# Continuous Perfect Pairings on Finite-Dimensional Real Vector Spaces

Continuous bilinear pairings `B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ` between finite-dimensional Hausdorff real
topological vector spaces inducing linear isomorphisms `V ≃ₗ[ℝ] (W →ₗ[ℝ] ℝ)` and
`W ≃ₗ[ℝ] (V →ₗ[ℝ] ℝ)`, canonical pairing instances (`evalPairing`, `mulPairing`, `dotPairing`),
and dual-basis Euclidean identifications `(Fin d → ℝ) ≃L[ℝ] V` and `(Fin d → ℝ) ≃L[ℝ] W`.

## Main declarations

- `PaperLib.ConeSubgroup.ContinuousPerfectPairing`: structure bundling joint continuity and
  left/right linear equivalences `toDualLeft : V ≃ₗ[ℝ] (W →ₗ[ℝ] ℝ)` and
  `toDualRight : W ≃ₗ[ℝ] (V →ₗ[ℝ] ℝ)`.
- `PaperLib.ConeSubgroup.ContinuousPerfectPairing.flip`: symmetric pairing `W →ₗ[ℝ] V →ₗ[ℝ] ℝ`.
- `PaperLib.ConeSubgroup.evalPairing`, `PaperLib.ConeSubgroup.continuousPerfectPairing_mul`,
  `PaperLib.ConeSubgroup.dotPairing`, `PaperLib.ConeSubgroup.continuousPerfectPairing_dotPairing`:
  canonical pairing definitions and proofs.
- `PaperLib.ConeSubgroup.ContinuousPerfectPairing.finrank_eq`,
  `PaperLib.ConeSubgroup.ContinuousPerfectPairing.exists_dualBasis_continuousLinearEquiv`: dimension
  equality and Euclidean coordinate homeomorphisms intertwining `B` with `dotProduct`.
-/

public section

namespace PaperLib.ConeSubgroup

section Basic

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]

/-- A continuous perfect pairing between real topological vector spaces: an `ℝ`-bilinear map
`B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ` that is jointly continuous and induces `ℝ`-linear isomorphisms
`V ≃ₗ[ℝ] Module.Dual ℝ W` and `W ≃ₗ[ℝ] Module.Dual ℝ V`. -/
structure ContinuousPerfectPairing (B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ) : Prop where
  /-- Joint continuity of `(v, φ) ↦ B v φ`. -/
  continuous_uncurry : Continuous (fun p : V × W ↦ B p.1 p.2)
  /-- `v ↦ B v` is an `ℝ`-linear isomorphism `V ≃ₗ[ℝ] Module.Dual ℝ W`. -/
  bijective_left : Function.Bijective B
  /-- `φ ↦ B.flip φ` is an `ℝ`-linear isomorphism `W ≃ₗ[ℝ] Module.Dual ℝ V`. -/
  bijective_right : Function.Bijective B.flip

namespace ContinuousPerfectPairing

variable {B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ}

/-- Left linear isomorphism `V ≃ₗ[ℝ] Module.Dual ℝ W` induced by `B`. -/
noncomputable def toDualLeft (hB : ContinuousPerfectPairing B) : V ≃ₗ[ℝ] Module.Dual ℝ W :=
  LinearEquiv.ofBijective B hB.bijective_left

/-- Right linear isomorphism `W ≃ₗ[ℝ] Module.Dual ℝ V` induced by `B`. -/
noncomputable def toDualRight (hB : ContinuousPerfectPairing B) : W ≃ₗ[ℝ] Module.Dual ℝ V :=
  LinearEquiv.ofBijective B.flip hB.bijective_right

@[simp]
theorem toDualLeft_apply (hB : ContinuousPerfectPairing B) (v : V) (φ : W) :
    hB.toDualLeft v φ = B v φ := by rfl

@[simp]
theorem toDualRight_apply (hB : ContinuousPerfectPairing B) (φ : W) (v : V) :
    hB.toDualRight φ v = B v φ := by rfl

/-- Left non-degeneracy: `B v φ = 0` for all `φ` implies `v = 0`. -/
theorem eq_zero_of_forall_right (hB : ContinuousPerfectPairing B) {v : V}
    (hv : ∀ φ : W, B v φ = 0) : v = 0 :=
  hB.bijective_left.1 (LinearMap.ext fun φ ↦ by simpa using hv φ)

/-- Right non-degeneracy: `B v φ = 0` for all `v` implies `φ = 0`. -/
theorem eq_zero_of_forall_left (hB : ContinuousPerfectPairing B) {φ : W}
    (hφ : ∀ v : V, B v φ = 0) : φ = 0 :=
  hB.bijective_right.1 (LinearMap.ext fun v ↦ by simpa using hφ v)

/-- Symmetry of continuous perfect pairings under `LinearMap.flip`. -/
theorem flip (hB : ContinuousPerfectPairing B) : ContinuousPerfectPairing B.flip where
  continuous_uncurry := hB.continuous_uncurry.comp continuous_swap
  bijective_left := hB.bijective_right
  bijective_right := by
    have hff : B.flip.flip = B := LinearMap.flip_flip B
    rw [hff]; exact hB.bijective_left

/-- Separate continuity in the left argument. -/
theorem continuous_left [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V]
    [FiniteDimensional ℝ V] (_hB : ContinuousPerfectPairing B) (φ : W) :
    Continuous (fun v : V ↦ B v φ) :=
  (B.flip φ).continuous_of_finiteDimensional

/-- Separate continuity in the right argument. -/
theorem continuous_right [IsTopologicalAddGroup W] [ContinuousSMul ℝ W] [T2Space W]
    [FiniteDimensional ℝ W] (_hB : ContinuousPerfectPairing B) (v : V) :
    Continuous (fun φ : W ↦ B v φ) :=
  (B v).continuous_of_finiteDimensional

/-- Equality of `ℝ`-dimensions `finrank ℝ W = finrank ℝ V`. -/
theorem finrank_eq (hB : ContinuousPerfectPairing B) :
    Module.finrank ℝ W = Module.finrank ℝ V := by
  have h1 := hB.toDualRight.finrank_eq
  rw [Subspace.dual_finrank_eq] at h1
  exact h1

/-- Any basis of `V` admits a dual basis of `W` giving linear homeomorphisms
`(Fin d → ℝ) ≃L[ℝ] V` and `(Fin d → ℝ) ≃L[ℝ] W` intertwined with `dotProduct`. -/
theorem exists_dualBasis_continuousLinearEquiv
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]
    [IsTopologicalAddGroup W] [ContinuousSMul ℝ W] [T2Space W]
    (hB : ContinuousPerfectPairing B) :
    ∃ (eV : (Fin (Module.finrank ℝ V) → ℝ) ≃L[ℝ] V)
      (eW : (Fin (Module.finrank ℝ V) → ℝ) ≃L[ℝ] W),
      ∀ (x y : Fin (Module.finrank ℝ V) → ℝ),
        B (eV x) (eW y) = ∑ i, x i * y i := by
  let bV : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V := Module.finBasis ℝ V
  let bDual : Module.Basis (Fin (Module.finrank ℝ V)) ℝ (Module.Dual ℝ V) := bV.dualBasis
  let bW : Module.Basis (Fin (Module.finrank ℝ V)) ℝ W := bDual.map hB.toDualRight.symm
  let eV : (Fin (Module.finrank ℝ V) → ℝ) ≃L[ℝ] V :=
    bV.equivFun.symm.toContinuousLinearEquiv
  let eW : (Fin (Module.finrank ℝ V) → ℝ) ≃L[ℝ] W :=
    bW.equivFun.symm.toContinuousLinearEquiv
  refine ⟨eV, eW, fun x y ↦ ?_⟩
  have heV : eV x = ∑ i, x i • bV i := by
    simp [eV, Module.Basis.equivFun_symm_apply]
  have heW : eW y = ∑ j, y j • bW j := by
    simp [eW, Module.Basis.equivFun_symm_apply]
  have hij : ∀ i j, B (bV i) (bW j) = if i = j then 1 else 0 := fun i j ↦ by
    have h1 : B (bV i) (bW j) = hB.toDualRight (bW j) (bV i) := rfl
    rw [h1]
    simp only [bW, Module.Basis.map_apply, LinearEquiv.apply_symm_apply, bDual,
      Module.Basis.dualBasis_apply_self]
  simp [heV, heW, hij, mul_comm]

end ContinuousPerfectPairing

end Basic

section CanonicalPairings

/-- The canonical evaluation pairing `(v, φ) ↦ φ v` on `V × (V →ₗ[ℝ] ℝ)`. -/
def evalPairing (V : Type*) [AddCommGroup V] [Module ℝ V] :
    V →ₗ[ℝ] (V →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ :=
  (LinearMap.id : Module.Dual ℝ V →ₗ[ℝ] Module.Dual ℝ V).flip

@[simp]
theorem evalPairing_apply (V : Type*) [AddCommGroup V] [Module ℝ V]
    (v : V) (φ : V →ₗ[ℝ] ℝ) : evalPairing V v φ = φ v := by rfl

/-- Scalar multiplication `(x, y) ↦ x * y` on `ℝ × ℝ` is a continuous perfect pairing. -/
theorem continuousPerfectPairing_mul : ContinuousPerfectPairing (LinearMap.mul ℝ ℝ) where
  continuous_uncurry := continuous_mul
  bijective_left := by
    refine ⟨fun x y hxy ↦ ?_, fun f ↦ ⟨f 1, LinearMap.ext fun y ↦ ?_⟩⟩
    · simpa using congrFun (congrArg DFunLike.coe hxy) 1
    · calc (LinearMap.mul ℝ ℝ) (f 1) y = y * f 1 := by
              simp [mul_comm]
        _ = y • f 1 := (smul_eq_mul y (f 1)).symm
        _ = f (y • 1) := (map_smul f y 1).symm
        _ = f y := by simp
  bijective_right := by
    refine ⟨fun x y hxy ↦ ?_, fun f ↦ ⟨f 1, LinearMap.ext fun y ↦ ?_⟩⟩
    · simpa using congrFun (congrArg DFunLike.coe hxy) 1
    · calc (LinearMap.mul ℝ ℝ).flip (f 1) y = y * f 1 := rfl
        _ = y • f 1 := (smul_eq_mul y (f 1)).symm
        _ = f (y • 1) := (map_smul f y 1).symm
        _ = f y := by simp

/-- The standard Euclidean dot-product pairing `(x, y) ↦ ∑ i, x i * y i` on
`(Fin n → ℝ) × (Fin n → ℝ)`. -/
def dotPairing (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ where
  toFun x :=
    { toFun := fun y ↦ ∑ i, x i * y i
      map_add' := fun y z ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c y ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring }
  map_add' x z := LinearMap.ext fun y ↦ by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c x := LinearMap.ext fun y ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.smul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring

@[simp]
theorem dotPairing_apply (n : ℕ) (x y : Fin n → ℝ) :
    dotPairing n x y = ∑ i, x i * y i := by rfl

/-- `dotPairing n` is a continuous perfect pairing on `(Fin n → ℝ) × (Fin n → ℝ)`. -/
theorem continuousPerfectPairing_dotPairing (n : ℕ) :
    ContinuousPerfectPairing (dotPairing n) where
  continuous_uncurry := by
    simp only [dotPairing_apply]
    classical
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (((continuous_apply a).comp continuous_fst).mul
        ((continuous_apply a).comp continuous_snd)).add ih
  bijective_left := by
    refine ⟨fun x y hxy ↦ funext fun i ↦ ?_,
      fun f ↦ ⟨fun i ↦ f (Pi.single i 1), LinearMap.ext fun y ↦ ?_⟩⟩
    · have h := congrFun (congrArg DFunLike.coe hxy) (Pi.single i 1)
      simp only [dotPairing_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, reduceIte] at h
      exact h
    · have hy : y = ∑ i, y i • (Pi.single i 1 : Fin n → ℝ) := by
        ext j; simp [Pi.single_apply]
      conv_rhs => rw [hy]
      simp only [map_sum, map_smul, smul_eq_mul, dotPairing_apply]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
  bijective_right := by
    have hflip : (dotPairing n).flip = dotPairing n :=
      LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ by simp [dotPairing_apply, mul_comm]
    rw [hflip]
    refine ⟨fun x y hxy ↦ funext fun i ↦ ?_,
      fun f ↦ ⟨fun i ↦ f (Pi.single i 1), LinearMap.ext fun y ↦ ?_⟩⟩
    · have h := congrFun (congrArg DFunLike.coe hxy) (Pi.single i 1)
      simp only [dotPairing_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, reduceIte] at h
      exact h
    · have hy : y = ∑ i, y i • (Pi.single i 1 : Fin n → ℝ) := by
        ext j; simp [Pi.single_apply]
      conv_rhs => rw [hy]
      simp only [map_sum, map_smul, smul_eq_mul, dotPairing_apply]
      refine Finset.sum_congr rfl fun i _ ↦ by ring

end CanonicalPairings

end PaperLib.ConeSubgroup
