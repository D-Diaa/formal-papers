module

public import PaperLib.LinearAlgebra.CliffordAlgebra.ArfDickson
public import PaperLib.LinearAlgebra.CliffordAlgebra.BivectorExponential
public import PaperLib.LinearAlgebra.CliffordAlgebra.ChevalleyPairing
public import Mathlib.Algebra.Lie.SkewAdjoint
public import TauCeti.LinearAlgebra.CliffordAlgebra.Basic
public import TauCeti.LinearAlgebra.CliffordAlgebra.Bivector.Basic
public import TauCeti.LinearAlgebra.CliffordAlgebra.CliffordExteriorSquare
public import TauCeti.LinearAlgebra.CliffordAlgebra.Even.Center
public import TauCeti.LinearAlgebra.CliffordAlgebra.Even.Conjugation
public import TauCeti.LinearAlgebra.CliffordAlgebra.Filtration
public import TauCeti.LinearAlgebra.CliffordAlgebra.Quadratic.Lie.Subalgebra
public import TauCeti.LinearAlgebra.CliffordAlgebra.Quadratic.Realization
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Action
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Basic
public import TauCeti.RepresentationTheory.Spin.Polarization.Split.Even

import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import TauCeti.LinearAlgebra.CliffordAlgebra.Grading
import TauCeti.LinearAlgebra.CliffordAlgebra.Reversal.Basic

/-!
# Cross-Stack Interoperability Bridge for Bivectors, Even Clifford Subalgebras, and Spin Groups

This module establishes unified interoperability across the `CliffordAlgebra`, `Bivector`,
`Even`, `Spin`, `ArfDickson`, `ChevalleyPairing`, and `BivectorExponential` developments under
standard Lean axioms:

1. **Bivector Lie subalgebra and `𝔰𝔬(M, Q)` isomorphism**:
   the image of `CliffordAlgebra.bivectorExterior Q` inside `CliffordAlgebra Q` and inside
   `CliffordAlgebra.even Q` (`evenBivectorLieSubalgebra Q`) is closed under the commutator bracket
   `⁅x, y⁆ = x * y - y * x`, generates `CliffordAlgebra.even Q`, lies in filtration degree `2`,
   and is canonically isomorphic as a Lie algebra (`bivectorLieSubalgebraIsoSO` and
   `evenBivectorLieSubalgebraIsoSO`) to `skewAdjointLieSubalgebra (QuadraticMap.polarBilin Q)`
   for nondegenerate `Q` over a field `K` with `[Invertible (2 : K)]`
   (`bivector_lieSubalgebra_iso_so`).
2. **Bivector exponentials, twisted adjoint action, and `Q`-isometries**:
   `ExteriorAlgebra.bivectorExp` transports both to `CliffordAlgebra Q` via
   `(CliffordAlgebra.equivExterior Q).symm` (`cliffordExteriorBivectorExp`) and along any isotropic
   polarization `P : TauCeti.SpinPolarizationData Q` via `polarizationExteriorToClifford P` to
   `spinGroup Q` (`spinBivectorExp`), whose twisted adjoint action yields orthogonal
   transformations in `TauCeti.QuadraticMap.orthogonalGroup Q` fixing `P.W` pointwise and mapping
   `P.W'` onto `P.bivectorGraph β` (`bivectorExp_twistedAdjoint_isIsometry`).
3. **Even center, signed discriminant, and Arf/Dickson bridge**:
   the characteristic-free identity `(1 - 2 • casimirArf Q e f) ^ 2 = 1 - 4 * arfScalar Q e f`
   unifies the characteristic-`≠ 2` discriminant center presentation (`Even.Center`) with the
   characteristic-`2` Casimir–Arf–Dickson center theory (`ArfDickson`) in
   `evenCenter_discriminant_arf_bridge`.
4. **Chevalley pairing, exterior filtration, and bivector compatibility**:
   every element of `CliffordAlgebra.quadraticLieSubalgebra Q` is reversal-anti-invariant, lies in
   filtration degree `2`, maps to `⋀² M` under `CliffordAlgebra.equivExterior`, and acts
   skew-adjointly on `P.chevalleySpinorBilin b`, while every `spinBivectorExp P β` preserves
   `P.chevalleySpinorBilin b` (`chevalleyPairing_exterior_filtration_equiv`).
5. **Concrete non-vacuity witnesses**:
   explicit nontrivial witnesses over `ℚ` (`TauCeti.splitEvenForm ℚ 2`, `TauCeti.splitEvenForm ℚ 1`)
   and `ZMod 2` (`QuadraticForm.zmod2HyperbolicForm`, `QuadraticForm.zmod2AnisotropicForm`).

## Main declarations

- `LinearAlgebra.CliffordInterop.evenBivectorLieSubalgebra`,
  `LinearAlgebra.CliffordInterop.quadraticLieEquivEvenBivector`,
  `LinearAlgebra.CliffordInterop.bivectorLieSubalgebraIsoSO`,
  `LinearAlgebra.CliffordInterop.evenBivectorLieSubalgebraIsoSO`,
  `LinearAlgebra.CliffordInterop.bivector_lieSubalgebra_iso_so`
- `LinearAlgebra.CliffordInterop.cliffordExteriorBivectorExp`,
  `LinearAlgebra.CliffordInterop.polarizationExteriorToClifford`,
  `LinearAlgebra.CliffordInterop.cliffordPolarizationBivectorExp`,
  `LinearAlgebra.CliffordInterop.spinBivectorExp`,
  `LinearAlgebra.CliffordInterop.spinVectorAction_spinBivectorExp_coe_W`,
  `LinearAlgebra.CliffordInterop.spinVectorAction_spinBivectorExp_coe_W'`,
  `LinearAlgebra.CliffordInterop.bivectorExp_twistedAdjoint_isIsometry`
- `LinearAlgebra.CliffordInterop.one_sub_two_smul_casimirArf_sq`,
  `LinearAlgebra.CliffordInterop.evenCenter_charNeTwo_discriminant`,
  `LinearAlgebra.CliffordInterop.evenCenter_charTwo_arf_dickson`,
  `LinearAlgebra.CliffordInterop.evenCenter_discriminant_arf_bridge`
- `LinearAlgebra.CliffordInterop.reverse_eq_neg_of_mem_quadraticLieSubalgebra`,
  `LinearAlgebra.CliffordInterop.chevalleySpinorBilin_spinAction_quadraticLieSubalgebra`,
  `LinearAlgebra.CliffordInterop.chevalleySpinorBilin_spinRep_spinBivectorExp`,
  `LinearAlgebra.CliffordInterop.chevalleyPairing_exterior_filtration_equiv`
- `LinearAlgebra.CliffordInterop.witness_splitEven_bivector_spin_chevalley`,
  `LinearAlgebra.CliffordInterop.witness_zmod2_evenCenter_arf_dickson`,
  `LinearAlgebra.CliffordInterop.witness_rat_evenCenter_discriminant`
-/

public section

open CliffordAlgebra Polynomial

namespace LinearAlgebra.CliffordInterop

/-! ### 1. Bivector Lie Subalgebra in `CliffordAlgebra Q` and `even Q` vs `𝔰𝔬(M, Q)` -/

section BivectorLieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The Lie subalgebra of bivectors embedded inside the even Clifford subalgebra
`CliffordAlgebra.even Q`, formed by elements of `CliffordAlgebra.even Q` whose ambient value in
`CliffordAlgebra Q` lies in `CliffordAlgebra.quadraticLieSubalgebra Q`. -/
@[expose] noncomputable def evenBivectorLieSubalgebra (Q : QuadraticForm R M)
    [Invertible (2 : R)] : LieSubalgebra R (CliffordAlgebra.even Q) where
  carrier := {x : CliffordAlgebra.even Q |
    (x : CliffordAlgebra Q) ∈ CliffordAlgebra.quadraticLieSubalgebra Q}
  zero_mem' := by
    simpa only [Set.mem_ofPred_eq, ZeroMemClass.coe_zero] using
      (CliffordAlgebra.quadraticLieSubalgebra Q).zero_mem
  add_mem' {x y} hx hy := by
    simpa only [Set.mem_ofPred_eq, AddMemClass.coe_add] using
      (CliffordAlgebra.quadraticLieSubalgebra Q).add_mem hx hy
  smul_mem' c {x} hx := by
    simpa only [Set.mem_ofPred_eq, SetLike.val_smul] using
      (CliffordAlgebra.quadraticLieSubalgebra Q).smul_mem c hx
  lie_mem' {x y} hx hy :=
    (CliffordAlgebra.quadraticLieSubalgebra Q).lie_mem hx hy

/-- Defining membership characterization of `evenBivectorLieSubalgebra`. -/
theorem evenBivectorLieSubalgebra_def (Q : QuadraticForm R M) [Invertible (2 : R)] :
    (evenBivectorLieSubalgebra Q : Set (CliffordAlgebra.even Q)) =
      {x : CliffordAlgebra.even Q |
        (x : CliffordAlgebra Q) ∈ CliffordAlgebra.quadraticLieSubalgebra Q} := rfl

/-- An element `x : CliffordAlgebra.even Q` belongs to `evenBivectorLieSubalgebra Q` if and only
if its ambient image lies in `LinearMap.range (CliffordAlgebra.bivectorExterior Q)`. -/
@[simp, grind =]
theorem mem_evenBivectorLieSubalgebra_iff (Q : QuadraticForm R M) [Invertible (2 : R)]
    {x : CliffordAlgebra.even Q} :
    x ∈ evenBivectorLieSubalgebra Q ↔
      (x : CliffordAlgebra Q) ∈ LinearMap.range (CliffordAlgebra.bivectorExterior Q) := by
  change (x : CliffordAlgebra Q) ∈ CliffordAlgebra.quadraticLieSubalgebra Q ↔ _
  exact CliffordAlgebra.mem_quadraticLieSubalgebra_iff Q

/-- Every elementary Clifford bivector `CliffordAlgebra.bivector Q a b`, viewed inside
`CliffordAlgebra.even Q`, lies in `evenBivectorLieSubalgebra Q`. -/
theorem bivector_mem_evenBivectorLieSubalgebra (Q : QuadraticForm R M) [Invertible (2 : R)]
    (a b : M) :
    (⟨CliffordAlgebra.bivector Q a b, CliffordAlgebra.bivector_mem_evenOdd_zero Q a b⟩ :
      CliffordAlgebra.even Q) ∈ evenBivectorLieSubalgebra Q :=
  CliffordAlgebra.bivector_mem_quadraticLieSubalgebra Q a b

/-- Every element of `evenBivectorLieSubalgebra Q` has Clifford filtration degree at most `2`. -/
theorem evenBivectorLieSubalgebra_le_filtration_two (Q : QuadraticForm R M) [Invertible (2 : R)]
    {x : CliffordAlgebra.even Q} (hx : x ∈ evenBivectorLieSubalgebra Q) :
    (x : CliffordAlgebra Q) ∈ CliffordAlgebra.filtration Q 2 :=
  CliffordAlgebra.quadraticLieSubalgebra_le_filtration_two Q hx

/-- The bivector Lie subalgebra generates all of `CliffordAlgebra.even Q` as an `R`-algebra. -/
@[simp]
theorem adjoin_evenBivectorLieSubalgebra (Q : QuadraticForm R M) [Invertible (2 : R)] :
    Algebra.adjoin R (evenBivectorLieSubalgebra Q : Set (CliffordAlgebra.even Q)) = ⊤ :=
  CliffordAlgebra.adjoin_coe_preimage_quadraticLieSubalgebra_eq_top Q

/-- Canonical `R`-Lie algebra isomorphism between `CliffordAlgebra.quadraticLieSubalgebra Q` in
`CliffordAlgebra Q` and `evenBivectorLieSubalgebra Q` in `CliffordAlgebra.even Q`. -/
@[expose] noncomputable def quadraticLieEquivEvenBivector (Q : QuadraticForm R M)
    [Invertible (2 : R)] :
    CliffordAlgebra.quadraticLieSubalgebra Q ≃ₗ⁅R⁆ evenBivectorLieSubalgebra Q where
  toFun x := ⟨⟨(x : CliffordAlgebra Q), CliffordAlgebra.quadraticLieSubalgebra_le_even Q x.2⟩, x.2⟩
  invFun y := ⟨(y : CliffordAlgebra.even Q), y.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Subtype.ext rfl)
  map_add' _ _ := Subtype.ext (Subtype.ext rfl)
  map_smul' _ _ := Subtype.ext (Subtype.ext rfl)
  map_lie' := Subtype.ext (Subtype.ext rfl)

/-- Underlying Clifford element of `quadraticLieEquivEvenBivector Q x`. -/
@[simp, grind =]
theorem coe_quadraticLieEquivEvenBivector_apply (Q : QuadraticForm R M) [Invertible (2 : R)]
    (x : CliffordAlgebra.quadraticLieSubalgebra Q) :
    ((quadraticLieEquivEvenBivector Q x : CliffordAlgebra.even Q) : CliffordAlgebra Q) = x := rfl

/-- Underlying Clifford element of `(quadraticLieEquivEvenBivector Q).symm y`. -/
@[simp, grind =]
theorem coe_quadraticLieEquivEvenBivector_symm_apply (Q : QuadraticForm R M) [Invertible (2 : R)]
    (y : evenBivectorLieSubalgebra Q) :
    ((quadraticLieEquivEvenBivector Q).symm y : CliffordAlgebra Q) = (y : CliffordAlgebra.even Q) :=
  rfl

section FieldIsoSO

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [Invertible (2 : K)]

/-- **Bivector–orthogonal Lie algebra isomorphism**: for a nondegenerate quadratic form
`Q : QuadraticForm K V` on a finite-dimensional `K`-vector space `V` (`[Invertible (2 : K)]`), the
Lie subalgebra `CliffordAlgebra.quadraticLieSubalgebra Q` (the image of
`CliffordAlgebra.bivectorExterior Q` under the commutator bracket) is canonically isomorphic as a
`K`-Lie algebra to `skewAdjointLieSubalgebra (QuadraticMap.polarBilin Q)` (`𝔰𝔬(V, Q)`). -/
@[expose] noncomputable def bivectorLieSubalgebraIsoSO (Q : QuadraticForm K V)
    (hQ : Q.Nondegenerate) :
    CliffordAlgebra.quadraticLieSubalgebra Q ≃ₗ⁅K⁆
      skewAdjointLieSubalgebra (QuadraticMap.polarBilin Q) :=
  (CliffordAlgebra.soEquivQuadratic Q hQ).symm

/-- Definitional expansion of `bivectorLieSubalgebraIsoSO`. -/
theorem bivectorLieSubalgebraIsoSO_def (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) :
    bivectorLieSubalgebraIsoSO Q hQ = (CliffordAlgebra.soEquivQuadratic Q hQ).symm := rfl

/-- Canonical `K`-Lie algebra isomorphism from `evenBivectorLieSubalgebra Q` inside
`CliffordAlgebra.even Q` to `skewAdjointLieSubalgebra (QuadraticMap.polarBilin Q)` (`𝔰𝔬(V, Q)`). -/
@[expose] noncomputable def evenBivectorLieSubalgebraIsoSO (Q : QuadraticForm K V)
    (hQ : Q.Nondegenerate) :
    evenBivectorLieSubalgebra Q ≃ₗ⁅K⁆
      skewAdjointLieSubalgebra (QuadraticMap.polarBilin Q) :=
  (quadraticLieEquivEvenBivector Q).symm.trans (bivectorLieSubalgebraIsoSO Q hQ)

/-- Definitional expansion of `evenBivectorLieSubalgebraIsoSO`. -/
theorem evenBivectorLieSubalgebraIsoSO_def (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) :
    evenBivectorLieSubalgebraIsoSO Q hQ =
      (quadraticLieEquivEvenBivector Q).symm.trans (bivectorLieSubalgebraIsoSO Q hQ) := rfl

/-- Evaluation of `evenBivectorLieSubalgebraIsoSO Q hQ` on `y : evenBivectorLieSubalgebra Q`. -/
@[simp]
theorem evenBivectorLieSubalgebraIsoSO_apply (Q : QuadraticForm K V) (hQ : Q.Nondegenerate)
    (y : evenBivectorLieSubalgebra Q) :
    evenBivectorLieSubalgebraIsoSO Q hQ y =
      bivectorLieSubalgebraIsoSO Q hQ ((quadraticLieEquivEvenBivector Q).symm y) := rfl

/-- The inverse of `bivectorLieSubalgebraIsoSO` realizes any skew-adjoint endomorphism
`f ∈ 𝔰𝔬(V, Q)` by its commutator action on `CliffordAlgebra.ι Q v`. -/
@[simp, grind =]
theorem bivectorLieSubalgebraIsoSO_symm_lie_ι (Q : QuadraticForm K V) (hQ : Q.Nondegenerate)
    (f : skewAdjointLieSubalgebra (QuadraticMap.polarBilin Q)) (v : V) :
    ⁅((bivectorLieSubalgebraIsoSO Q hQ).symm f : CliffordAlgebra Q), CliffordAlgebra.ι Q v⁆ =
      CliffordAlgebra.ι Q ((f : Module.End K V) v) :=
  CliffordAlgebra.soEquivQuadratic_lie_ι Q hQ f v

/-- Applying `bivectorLieSubalgebraIsoSO Q hQ b` to a vector `v : V` matches the commutator
bracket `⁅(b : CliffordAlgebra Q), CliffordAlgebra.ι Q v⁆`. -/
@[simp, grind =]
theorem bivectorLieSubalgebraIsoSO_lie_ι (Q : QuadraticForm K V) (hQ : Q.Nondegenerate)
    (b : CliffordAlgebra.quadraticLieSubalgebra Q) (v : V) :
    CliffordAlgebra.ι Q (((bivectorLieSubalgebraIsoSO Q hQ b : Module.End K V)) v) =
      ⁅(b : CliffordAlgebra Q), CliffordAlgebra.ι Q v⁆ := by
  have h := bivectorLieSubalgebraIsoSO_symm_lie_ι Q hQ (bivectorLieSubalgebraIsoSO Q hQ b) v
  rw [(bivectorLieSubalgebraIsoSO Q hQ).symm_apply_apply] at h
  exact h.symm

/-- On an elementary bivector `CliffordAlgebra.bivector Q a b`, `bivectorLieSubalgebraIsoSO`
evaluates to the infinitesimal orthogonal rotation
`v ↦ QuadraticMap.polar Q b v • a - QuadraticMap.polar Q a v • b`. -/
@[simp]
theorem bivectorLieSubalgebraIsoSO_bivector_apply (Q : QuadraticForm K V) (hQ : Q.Nondegenerate)
    (a b v : V) :
    ((bivectorLieSubalgebraIsoSO Q hQ
      ⟨CliffordAlgebra.bivector Q a b,
        CliffordAlgebra.bivector_mem_quadraticLieSubalgebra Q a b⟩ : Module.End K V)) v =
      QuadraticMap.polar Q b v • a - QuadraticMap.polar Q a v • b := by
  apply CliffordAlgebra.ι_injective Q
  rw [bivectorLieSubalgebraIsoSO_lie_ι, CliffordAlgebra.bivector_lie_ι]

/-- Complete transport summary for the bivector Lie subalgebra: the range of
`CliffordAlgebra.bivectorExterior Q` equals
`(CliffordAlgebra.quadraticLieSubalgebra Q).toSubmodule`, embeds into `CliffordAlgebra.even Q`
via `quadraticLieEquivEvenBivector Q`, and is isomorphic as a `K`-Lie algebra to
`skewAdjointLieSubalgebra (QuadraticMap.polarBilin Q)` with full commutator intertwining. -/
theorem bivector_lieSubalgebra_iso_so (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) :
    LinearMap.range (CliffordAlgebra.bivectorExterior Q) =
      (CliffordAlgebra.quadraticLieSubalgebra Q).toSubmodule ∧
    Nonempty (CliffordAlgebra.quadraticLieSubalgebra Q ≃ₗ⁅K⁆
      skewAdjointLieSubalgebra (QuadraticMap.polarBilin Q)) ∧
    Nonempty (evenBivectorLieSubalgebra Q ≃ₗ⁅K⁆
      skewAdjointLieSubalgebra (QuadraticMap.polarBilin Q)) ∧
    ∀ (b : CliffordAlgebra.quadraticLieSubalgebra Q) (v : V),
      ⁅(b : CliffordAlgebra Q), CliffordAlgebra.ι Q v⁆ =
        CliffordAlgebra.ι Q (((bivectorLieSubalgebraIsoSO Q hQ b : Module.End K V)) v) :=
  ⟨(CliffordAlgebra.quadraticLieSubalgebra_toSubmodule_eq_range Q).symm,
   ⟨bivectorLieSubalgebraIsoSO Q hQ⟩,
   ⟨evenBivectorLieSubalgebraIsoSO Q hQ⟩,
   fun b v ↦ (bivectorLieSubalgebraIsoSO_lie_ι Q hQ b v).symm⟩

end FieldIsoSO

end BivectorLieAlgebra

/-! ### 2. Bivector Exponentials, Twisted Adjoint Action, and `Q`-Isometries -/

section BivectorExpSpinBridge

section ExteriorCliffordTransport

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
  [Module.Free K V] [Module.Finite K V] [Invertible (2 : K)]

/-- Transport of `ExteriorAlgebra.bivectorExp β` (`β : ⋀[K]^2 V`) into `CliffordAlgebra Q` via
the Chevalley quantization isomorphism `(CliffordAlgebra.equivExterior Q).symm`. -/
@[expose] noncomputable def cliffordExteriorBivectorExp (Q : QuadraticForm K V) (β : ⋀[K]^2 V) :
    CliffordAlgebra Q :=
  (CliffordAlgebra.equivExterior Q).symm (ExteriorAlgebra.bivectorExp β)

/-- Defining formula for `cliffordExteriorBivectorExp`. -/
theorem cliffordExteriorBivectorExp_def (Q : QuadraticForm K V) (β : ⋀[K]^2 V) :
    cliffordExteriorBivectorExp Q β =
      (CliffordAlgebra.equivExterior Q).symm (ExteriorAlgebra.bivectorExp β) := rfl

/-- Applying `CliffordAlgebra.equivExterior Q` to `cliffordExteriorBivectorExp Q β` recovers
`ExteriorAlgebra.bivectorExp β`. -/
@[grind =]
theorem equivExterior_cliffordExteriorBivectorExp (Q : QuadraticForm K V) (β : ⋀[K]^2 V) :
    CliffordAlgebra.equivExterior Q (cliffordExteriorBivectorExp Q β) =
      ExteriorAlgebra.bivectorExp β :=
  (CliffordAlgebra.equivExterior Q).apply_symm_apply _

/-- At `β = 0`, `cliffordExteriorBivectorExp Q 0 = 1`. -/
@[simp]
theorem cliffordExteriorBivectorExp_zero (Q : QuadraticForm K V) :
    cliffordExteriorBivectorExp Q 0 = 1 := by
  apply (CliffordAlgebra.equivExterior Q).injective
  rw [equivExterior_cliffordExteriorBivectorExp, ExteriorAlgebra.bivectorExp_zero]
  simp [CliffordAlgebra.equivExterior]

/-- Projecting `CliffordAlgebra.equivExterior Q (cliffordExteriorBivectorExp Q β)` onto
`⋀[K]^2 V` recovers `β`. -/
theorem cliffordExteriorBivectorExp_proj_two (Q : QuadraticForm K V) (β : ⋀[K]^2 V) :
    TauCeti.exteriorPower.proj K V 2
      (CliffordAlgebra.equivExterior Q (cliffordExteriorBivectorExp Q β)) = β := by
  rw [equivExterior_cliffordExteriorBivectorExp, ExteriorAlgebra.proj_two_bivectorExp]

end ExteriorCliffordTransport

section PolarizationSpinExp

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
  {Q : QuadraticForm K V} (P : TauCeti.SpinPolarizationData Q)

/-- Canonical `K`-algebra homomorphism embedding `ExteriorAlgebra K P.W` into `CliffordAlgebra Q`
along the totally isotropic polarization subspace `P.W` (`Q|_{P.W} = 0`). -/
@[expose] noncomputable def polarizationExteriorToClifford :
    ExteriorAlgebra K P.W →ₐ[K] CliffordAlgebra Q :=
  CliffordAlgebra.lift (0 : QuadraticForm K P.W)
    ⟨CliffordAlgebra.ι Q ∘ₗ P.W.subtype, fun w ↦ by
      simp [CliffordAlgebra.ι_sq_scalar]⟩

/-- Defining formula for `polarizationExteriorToClifford`. -/
theorem polarizationExteriorToClifford_def :
    polarizationExteriorToClifford P =
      CliffordAlgebra.lift (0 : QuadraticForm K P.W)
        ⟨CliffordAlgebra.ι Q ∘ₗ P.W.subtype, fun w ↦ by
          simp [CliffordAlgebra.ι_sq_scalar]⟩ := rfl

/-- On generators `w : P.W`, `polarizationExteriorToClifford P (ExteriorAlgebra.ι K w)` equals
`CliffordAlgebra.ι Q (w : V)`. -/
@[simp, grind =]
theorem polarizationExteriorToClifford_ι (w : P.W) :
    polarizationExteriorToClifford P (ExteriorAlgebra.ι K w) = CliffordAlgebra.ι Q (w : V) := by
  simp [polarizationExteriorToClifford_def]

/-- Embedding of `ExteriorAlgebra.bivectorExp β` (`β : ⋀[K]^2 P.W`) into `CliffordAlgebra Q` via
`polarizationExteriorToClifford P`. -/
@[expose] noncomputable def cliffordPolarizationBivectorExp [Module.Free K P.W]
  [Module.Finite K P.W]
    (β : ⋀[K]^2 P.W) : CliffordAlgebra Q :=
  polarizationExteriorToClifford P (ExteriorAlgebra.bivectorExp β)

/-- Defining formula for `cliffordPolarizationBivectorExp`. -/
theorem cliffordPolarizationBivectorExp_def [Module.Free K P.W] [Module.Finite K P.W]
    (β : ⋀[K]^2 P.W) :
    cliffordPolarizationBivectorExp P β =
      polarizationExteriorToClifford P (ExteriorAlgebra.bivectorExp β) := rfl

/-- At `β = 0`, `cliffordPolarizationBivectorExp P 0 = 1`. -/
@[simp, grind =]
theorem cliffordPolarizationBivectorExp_zero [Module.Free K P.W] [Module.Finite K P.W] :
    cliffordPolarizationBivectorExp P 0 = 1 := by
  simp [cliffordPolarizationBivectorExp_def]

/-- Multiplicative exponential law `exp(β₁ + β₂) = exp(β₁) * exp(β₂)` in `CliffordAlgebra Q`. -/
@[simp, grind =]
theorem cliffordPolarizationBivectorExp_add [Module.Free K P.W] [Module.Finite K P.W]
    (β₁ β₂ : ⋀[K]^2 P.W) :
    cliffordPolarizationBivectorExp P (β₁ + β₂) =
      cliffordPolarizationBivectorExp P β₁ * cliffordPolarizationBivectorExp P β₂ := by
  simp [cliffordPolarizationBivectorExp_def, map_mul]

/-- Right inverse identity `exp(β) * exp(-β) = 1` in `CliffordAlgebra Q`. -/
@[simp]
theorem cliffordPolarizationBivectorExp_mul_neg [Module.Free K P.W] [Module.Finite K P.W]
    (β : ⋀[K]^2 P.W) :
    cliffordPolarizationBivectorExp P β * cliffordPolarizationBivectorExp P (-β) = 1 := by
  rw [← cliffordPolarizationBivectorExp_add, add_neg_cancel, cliffordPolarizationBivectorExp_zero]

/-- Left inverse identity `exp(-β) * exp(β) = 1` in `CliffordAlgebra Q`. -/
@[simp]
theorem cliffordPolarizationBivectorExp_neg_mul [Module.Free K P.W] [Module.Finite K P.W]
    (β : ⋀[K]^2 P.W) :
    cliffordPolarizationBivectorExp P (-β) * cliffordPolarizationBivectorExp P β = 1 := by
  rw [← cliffordPolarizationBivectorExp_add, neg_add_cancel, cliffordPolarizationBivectorExp_zero]

private lemma basis_transvection_mem_spinGroup [Invertible (2 : K)] {n : ℕ}
    (b : Module.Basis (Fin n) K P.W) {i j : Fin n} (hij : i ≠ j) (c : K) :
    1 + c • (CliffordAlgebra.ι Q (b i : V) * CliffordAlgebra.ι Q (b j : V)) ∈ spinGroup Q := by
  let y : P.W' := P.dualVector b i
  let w₁ : V := (b i : V)
  let w₂ : V := (-c * ⅟(2 : K)) • (b j : V)
  have hQw1 : Q w₁ = 0 := P.isotropic_W (b i)
  have hQw2 : Q w₂ = 0 := by
    simp only [w₂, QuadraticMap.map_smul, P.isotropic_W (b j), smul_zero]
  have hQy : Q (y : V) = 0 := P.isotropic_W' y
  have hpolar_w1_y : QuadraticMap.polar Q w₁ (y : V) = 1 := by
    simp [w₁, y]
  have hpolar_w2_y : QuadraticMap.polar Q w₂ (y : V) = 0 := by
    have hj : QuadraticMap.polar Q (b j : V) (y : V) = 0 := by
      have h := P.polar_dualVector b i j
      simp only [hij.symm, ↓reduceIte] at h
      exact h
    simp only [w₂, QuadraticMap.polar_smul_left, hj, smul_zero]
  have hpolar_w1_w2 : QuadraticMap.polar Q w₁ w₂ = 0 := by
    have hbij : QuadraticMap.polar Q (b i : V) (b j : V) = 0 := by
      have h0 : Q ((b i : V) + (b j : V)) = 0 := by
        simpa using P.isotropic_W (b i + b j)
      simp [QuadraticMap.polar, h0, P.isotropic_W]
    simp only [w₁, w₂, QuadraticMap.polar_smul_right, hbij, smul_zero]
  let u₁ : V := w₁ + (y : V)
  let u₂ : V := w₁ + (y : V) + w₂
  let u₃ : V := -((y : V) - w₁)
  let u₄ : V := (y : V) - w₁ - w₂
  have hQu1 : Q u₁ = 1 := by
    dsimp only [u₁]
    rw [QuadraticMap.map_add Q, hQw1, hQy, hpolar_w1_y]
    ring
  have hQu2 : Q u₂ = 1 := by
    have hp : QuadraticMap.polar Q (w₁ + (y : V)) w₂ = 0 := by
      rw [QuadraticMap.polar_add_left, hpolar_w1_w2, QuadraticMap.polar_comm Q (y : V) w₂,
        hpolar_w2_y, add_zero]
    dsimp only [u₂]
    rw [QuadraticMap.map_add Q, hQu1, hQw2, hp]
    ring
  have hQu3 : Q u₃ = -1 := by
    have hp : QuadraticMap.polar Q (y : V) w₁ = 1 := by
      rw [QuadraticMap.polar_comm]; exact hpolar_w1_y
    dsimp only [u₃]
    rw [QuadraticMap.map_neg, sub_eq_add_neg, QuadraticMap.map_add Q, QuadraticMap.map_neg,
      QuadraticMap.polar_neg_right, hQy, hQw1, hp]
    ring
  have hQu4 : Q u₄ = -1 := by
    have hp1 : QuadraticMap.polar Q (y : V) w₁ = 1 := by
      rw [QuadraticMap.polar_comm]; exact hpolar_w1_y
    have hp2 : QuadraticMap.polar Q ((y : V) - w₁) w₂ = 0 := by
      rw [QuadraticMap.polar_sub_left, QuadraticMap.polar_comm Q (y : V) w₂,
        hpolar_w2_y, hpolar_w1_w2, sub_zero]
    have hQu4_sub : Q ((y : V) - w₁) = -1 := by
      rw [sub_eq_add_neg, QuadraticMap.map_add Q, QuadraticMap.map_neg,
        QuadraticMap.polar_neg_right, hQy, hQw1, hp1]
      ring
    dsimp only [u₄]
    rw [sub_eq_add_neg, QuadraticMap.map_add Q, QuadraticMap.map_neg,
      QuadraticMap.polar_neg_right, hQu4_sub, hQw2, hp2]
    ring
  have heven4 : Even ([u₂, u₁, u₃, u₄].map (CliffordAlgebra.ι Q)).length := by
    simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil]
    decide
  have hprod_mem : ([u₂, u₁, u₃, u₄].map (CliffordAlgebra.ι Q)).prod ∈ spinGroup Q :=
    CliffordAlgebra.prod_map_ι_mem_spinGroup heven4 (by simp [hQu1, hQu2, hQu3, hQu4])
  have hw1_sq : CliffordAlgebra.ι Q w₁ * CliffordAlgebra.ι Q w₁ = 0 := by
    rw [CliffordAlgebra.ι_sq_scalar, hQw1, map_zero]
  have hw2_sq : CliffordAlgebra.ι Q w₂ * CliffordAlgebra.ι Q w₂ = 0 := by
    rw [CliffordAlgebra.ι_sq_scalar, hQw2, map_zero]
  have hy_sq : CliffordAlgebra.ι Q (y : V) * CliffordAlgebra.ι Q (y : V) = 0 := by
    rw [CliffordAlgebra.ι_sq_scalar, hQy, map_zero]
  have hw1_y : CliffordAlgebra.ι Q w₁ * CliffordAlgebra.ι Q (y : V) +
      CliffordAlgebra.ι Q (y : V) * CliffordAlgebra.ι Q w₁ = 1 := by
    rw [CliffordAlgebra.ι_mul_ι_add_swap, hpolar_w1_y, map_one]
  have hw2_y : CliffordAlgebra.ι Q w₂ * CliffordAlgebra.ι Q (y : V) =
      -(CliffordAlgebra.ι Q (y : V) * CliffordAlgebra.ι Q w₂) := by
    have h := CliffordAlgebra.ι_mul_ι_add_swap (Q := Q) w₂ (y : V)
    rw [hpolar_w2_y, map_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  have hw2_w1 : CliffordAlgebra.ι Q w₂ * CliffordAlgebra.ι Q w₁ =
      -(CliffordAlgebra.ι Q w₁ * CliffordAlgebra.ι Q w₂) := by
    have h := CliffordAlgebra.ι_mul_ι_add_swap (Q := Q) w₂ w₁
    rw [QuadraticMap.polar_comm, hpolar_w1_w2, map_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  have heq : ([u₂, u₁, u₃, u₄].map (CliffordAlgebra.ι Q)).prod =
      1 + c • (CliffordAlgebra.ι Q (b i : V) * CliffordAlgebra.ι Q (b j : V)) := by
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      u₁, u₂, u₃, u₄, map_add, map_sub, map_neg]
    set a := CliffordAlgebra.ι Q w₁
    set d := CliffordAlgebra.ι Q w₂
    set z := CliffordAlgebra.ι Q (y : V)
    have hstep1 : (a + z + d) * (a + z) = 1 + d * a + d * z := by
      calc (a + z + d) * (a + z)
          = a * a + z * z + (a * z + z * a) + d * a + d * z := by noncomm_ring
        _ = 1 + d * a + d * z := by rw [hw1_sq, hy_sq, hw1_y]; abel
    have hstep2 : -(z - a) * (z - a - d) = 1 + d * a - d * z := by
      calc -(z - a) * (z - a - d)
          = -(a * a) - z * z + (a * z + z * a) - a * d + z * d := by noncomm_ring
        _ = 1 + d * a - d * z := by rw [hw1_sq, hy_sq, hw1_y, hw2_w1, hw2_y]; abel
    have hAA : (d * a) * (d * a) = 0 := by
      calc (d * a) * (d * a) = -(a * d) * (d * a) := by rw [hw2_w1]
        _ = -(a * (d * d) * a) := by noncomm_ring
        _ = 0 := by rw [hw2_sq]; simp
    have hBB : (d * z) * (d * z) = 0 := by
      calc (d * z) * (d * z) = -(z * d) * (d * z) := by rw [hw2_y]
        _ = -(z * (d * d) * z) := by noncomm_ring
        _ = 0 := by rw [hw2_sq]; simp
    have hAB : (d * a) * (d * z) = 0 := by
      calc (d * a) * (d * z) = -(a * d) * (d * z) := by rw [hw2_w1]
        _ = -(a * (d * d) * z) := by noncomm_ring
        _ = 0 := by rw [hw2_sq]; simp
    have hBA : (d * z) * (d * a) = 0 := by
      calc (d * z) * (d * a) = -(z * d) * (d * a) := by rw [hw2_y]
        _ = -(z * (d * d) * a) := by noncomm_ring
        _ = 0 := by rw [hw2_sq]; simp
    rw [← mul_assoc, hstep1, hstep2]
    calc (1 + d * a + d * z) * (1 + d * a - d * z)
        = 1 + (2 : K) • (d * a) + (d * a) * (d * a) - (d * z) * (d * z) -
            (d * a) * (d * z) + (d * z) * (d * a) := by rw [two_smul]; noncomm_ring
      _ = 1 + (2 : K) • (d * a) := by rw [hAA, hBB, hAB, hBA]; abel
      _ = 1 + c • (CliffordAlgebra.ι Q (b i : V) * CliffordAlgebra.ι Q (b j : V)) := by
          rw [hw2_w1]
          simp only [a, d, w₁, w₂, map_smul, mul_smul_comm, ← neg_smul, smul_smul]
          congr 2
          calc (2 : K) * -(-c * ⅟(2 : K)) = c * ((2 : K) * ⅟(2 : K)) := by ring
            _ = c := by rw [mul_invOf_self, mul_one]
  rwa [heq] at hprod_mem

/-- For every polarization `P : TauCeti.SpinPolarizationData Q` with finite free `P.W` over a
commutative ring `K` with `[Invertible (2 : K)]`, the embedded bivector exponential
`cliffordPolarizationBivectorExp P β` belongs to `spinGroup Q`. -/
theorem cliffordPolarizationBivectorExp_mem_spinGroup [Module.Free K P.W] [Module.Finite K P.W]
    [Invertible (2 : K)] (β : ⋀[K]^2 P.W) :
    cliffordPolarizationBivectorExp P β ∈ spinGroup Q := by
  classical
  let _ := Fintype.ofFinite (Module.Free.ChooseBasisIndex K P.W)
  let b := (Module.Free.chooseBasis K P.W).reindex (Fintype.equivFin _)
  rw [cliffordPolarizationBivectorExp_def, ExteriorAlgebra.bivectorExp_def, map_list_prod]
  set L := (Finset.univ :
    Finset (Set.powersetCard (Fin (Fintype.card (Module.Free.ChooseBasisIndex K P.W))) 2)).toList
  have hprod : ∀ l : List (Set.powersetCard _ 2),
      (l.map fun s ↦ polarizationExteriorToClifford P
        (1 + (b.exteriorPower 2).repr β s • b.ExteriorAlgebra s.val)).prod ∈ spinGroup Q := by
    intro l
    induction l with
    | nil => exact (spinGroup Q).one_mem
    | cons s t ih =>
      simp only [List.map_cons, List.prod_cons]
      refine (spinGroup Q).mul_mem ?_ ih
      obtain ⟨i, j, hij, hs_eq⟩ := Finset.card_eq_two.mp (Set.powersetCard.mem_iff.mp s.2)
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · rw [hs_eq, TauCeti.ExteriorAlgebra.basis_pair b hlt]
        simpa [map_add, map_smul, map_mul] using basis_transvection_mem_spinGroup P b hij
          ((b.exteriorPower 2).repr β s)
      · rw [Finset.pair_comm] at hs_eq
        rw [hs_eq, TauCeti.ExteriorAlgebra.basis_pair b hgt]
        simpa [map_add, map_smul, map_mul] using basis_transvection_mem_spinGroup P b hij.symm
          ((b.exteriorPower 2).repr β s)
  simpa [Function.comp_def] using hprod L

/-- Bivector exponential `ExteriorAlgebra.bivectorExp β` (`β : ⋀[K]^2 P.W`) lifted as an element
of `spinGroup Q`. -/
@[expose] noncomputable def spinBivectorExp [Module.Free K P.W] [Module.Finite K P.W]
    [Invertible (2 : K)] (β : ⋀[K]^2 P.W) : spinGroup Q :=
  ⟨cliffordPolarizationBivectorExp P β, cliffordPolarizationBivectorExp_mem_spinGroup P β⟩

/-- Underlying Clifford element of `spinBivectorExp P β`. -/
@[simp, grind =]
theorem coe_spinBivectorExp [Module.Free K P.W] [Module.Finite K P.W] [Invertible (2 : K)]
    (β : ⋀[K]^2 P.W) :
    (spinBivectorExp P β : CliffordAlgebra Q) = cliffordPolarizationBivectorExp P β := rfl

/-- `spinBivectorExp P 0 = 1` in `spinGroup Q`. -/
@[simp, grind =]
theorem spinBivectorExp_zero [Module.Free K P.W] [Module.Finite K P.W] [Invertible (2 : K)] :
    spinBivectorExp P 0 = 1 :=
  Subtype.ext (cliffordPolarizationBivectorExp_zero P)

/-- Group homomorphism law
`spinBivectorExp P (β₁ + β₂) = spinBivectorExp P β₁ * spinBivectorExp P β₂` in `spinGroup Q`. -/
@[simp, grind =]
theorem spinBivectorExp_add [Module.Free K P.W] [Module.Finite K P.W] [Invertible (2 : K)]
    (β₁ β₂ : ⋀[K]^2 P.W) :
    spinBivectorExp P (β₁ + β₂) = spinBivectorExp P β₁ * spinBivectorExp P β₂ :=
  Subtype.ext (cliffordPolarizationBivectorExp_add P β₁ β₂)

/-- `spinBivectorExp P β` acts trivially on every vector `w : P.W` of the isotropic polarization
subspace. -/
@[simp, grind =]
theorem spinVectorAction_spinBivectorExp_coe_W [Module.Free K P.W] [Module.Finite K P.W]
    [Invertible (2 : K)] (β : ⋀[K]^2 P.W) (w : P.W) :
    CliffordAlgebra.spinVectorAction Q (spinBivectorExp P β) (w : V) = (w : V) := by
  apply CliffordAlgebra.spinVectorAction_eq_of_mul_ι_eq
  rw [coe_spinBivectorExp, cliffordPolarizationBivectorExp_def, ← polarizationExteriorToClifford_ι,
    ← map_mul, ← map_mul, ExteriorAlgebra.bivectorExp_mul_comm]

private lemma transvection_conj_ι_W' (w₁ w₂ : P.W) (c : K) (y : P.W') :
    (1 + c • (CliffordAlgebra.ι Q (w₁ : V) * CliffordAlgebra.ι Q (w₂ : V))) *
      CliffordAlgebra.ι Q (y : V) *
      (1 - c • (CliffordAlgebra.ι Q (w₁ : V) * CliffordAlgebra.ι Q (w₂ : V))) =
    CliffordAlgebra.ι Q ((y : V) +
      c • (QuadraticMap.polar Q (w₂ : V) (y : V) • (w₁ : V) -
        QuadraticMap.polar Q (w₁ : V) (y : V) • (w₂ : V))) := by
  let B := CliffordAlgebra.ι Q (w₁ : V) * CliffordAlgebra.ι Q (w₂ : V)
  have hQw1 : Q (w₁ : V) = 0 := P.isotropic_W w₁
  have hQw2 : Q (w₂ : V) = 0 := P.isotropic_W w₂
  have hpolar12 : QuadraticMap.polar Q (w₁ : V) (w₂ : V) = 0 := by
    have h0 : Q ((w₁ : V) + (w₂ : V)) = 0 := by simpa using P.isotropic_W (w₁ + w₂)
    simp [QuadraticMap.polar, h0, hQw1, hQw2]
  have hw1_sq : CliffordAlgebra.ι Q (w₁ : V) * CliffordAlgebra.ι Q (w₁ : V) = 0 := by
    rw [CliffordAlgebra.ι_sq_scalar, hQw1, map_zero]
  have hw2_sq : CliffordAlgebra.ι Q (w₂ : V) * CliffordAlgebra.ι Q (w₂ : V) = 0 := by
    rw [CliffordAlgebra.ι_sq_scalar, hQw2, map_zero]
  have hw2_w1 : CliffordAlgebra.ι Q (w₂ : V) * CliffordAlgebra.ι Q (w₁ : V) = -B := by
    have h := CliffordAlgebra.ι_mul_ι_add_swap (Q := Q) (w₂ : V) (w₁ : V)
    rw [QuadraticMap.polar_comm, hpolar12, map_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  have hB_sq : B * B = 0 := by
    calc B * B = (CliffordAlgebra.ι Q (w₁ : V) * CliffordAlgebra.ι Q (w₂ : V)) *
          (CliffordAlgebra.ι Q (w₁ : V) * CliffordAlgebra.ι Q (w₂ : V)) := rfl
      _ = CliffordAlgebra.ι Q (w₁ : V) *
          (CliffordAlgebra.ι Q (w₂ : V) * CliffordAlgebra.ι Q (w₁ : V)) *
          CliffordAlgebra.ι Q (w₂ : V) := by noncomm_ring
      _ = CliffordAlgebra.ι Q (w₁ : V) * (-B) * CliffordAlgebra.ι Q (w₂ : V) := by
          rw [hw2_w1]
      _ = -(CliffordAlgebra.ι Q (w₁ : V) * CliffordAlgebra.ι Q (w₁ : V) *
            CliffordAlgebra.ι Q (w₂ : V) * CliffordAlgebra.ι Q (w₂ : V)) := by
          simp only [B]; noncomm_ring
      _ = 0 := by rw [hw1_sq]; simp
  have hlie : B * CliffordAlgebra.ι Q (y : V) - CliffordAlgebra.ι Q (y : V) * B =
      CliffordAlgebra.ι Q (QuadraticMap.polar Q (w₂ : V) (y : V) • (w₁ : V) -
        QuadraticMap.polar Q (w₁ : V) (y : V) • (w₂ : V)) :=
    CliffordAlgebra.ι_mul_ι_lie_ι Q (w₁ : V) (w₂ : V) (y : V)
  have hByB : B * CliffordAlgebra.ι Q (y : V) * B = 0 := by
    have hBy : B * CliffordAlgebra.ι Q (y : V) =
        CliffordAlgebra.ι Q (y : V) * B +
          CliffordAlgebra.ι Q (QuadraticMap.polar Q (w₂ : V) (y : V) • (w₁ : V) -
            QuadraticMap.polar Q (w₁ : V) (y : V) • (w₂ : V)) :=
      sub_eq_iff_eq_add'.mp hlie
    rw [hBy, add_mul, mul_assoc (CliffordAlgebra.ι Q (y : V)) B B, hB_sq, mul_zero, zero_add]
    simp only [B, map_sub, map_smul, sub_mul, smul_mul_assoc]
    have ht1 : CliffordAlgebra.ι Q (w₁ : V) *
        (CliffordAlgebra.ι Q (w₁ : V) * CliffordAlgebra.ι Q (w₂ : V)) = 0 := by
      rw [← mul_assoc, hw1_sq, zero_mul]
    have ht2 : CliffordAlgebra.ι Q (w₂ : V) *
        (CliffordAlgebra.ι Q (w₁ : V) * CliffordAlgebra.ι Q (w₂ : V)) = 0 := by
      rw [← mul_assoc, hw2_w1, neg_mul, mul_assoc, hw2_sq, mul_zero, neg_zero]
    rw [ht1, ht2, smul_zero, smul_zero, sub_self]
  calc (1 + c • B) * CliffordAlgebra.ι Q (y : V) * (1 - c • B)
      = CliffordAlgebra.ι Q (y : V) +
          c • (B * CliffordAlgebra.ι Q (y : V) - CliffordAlgebra.ι Q (y : V) * B) -
          (c * c) • (B * CliffordAlgebra.ι Q (y : V) * B) := by
        simp only [sub_eq_add_neg, add_mul, mul_add, one_mul, mul_one,
          smul_mul_assoc, mul_smul_comm, mul_neg, smul_neg, smul_add, smul_smul]
        abel
    _ = CliffordAlgebra.ι Q (y : V) +
          c • CliffordAlgebra.ι Q (QuadraticMap.polar Q (w₂ : V) (y : V) • (w₁ : V) -
            QuadraticMap.polar Q (w₁ : V) (y : V) • (w₂ : V)) := by
        rw [hlie, hByB, smul_zero, sub_zero]
    _ = CliffordAlgebra.ι Q ((y : V) +
          c • (QuadraticMap.polar Q (w₂ : V) (y : V) • (w₁ : V) -
            QuadraticMap.polar Q (w₁ : V) (y : V) • (w₂ : V))) := by
        simp [map_add, map_smul]

private lemma exterior_bivector_commute (u v : P.W) (x : ExteriorAlgebra K P.W) :
    Commute (ExteriorAlgebra.ι K u * ExteriorAlgebra.ι K v) x := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r => exact Algebra.commutes r _ |>.symm
  | ι w =>
    have hvw : ExteriorAlgebra.ι K v * ExteriorAlgebra.ι K w =
        -(ExteriorAlgebra.ι K w * ExteriorAlgebra.ι K v) :=
      eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap v w)
    have huw : ExteriorAlgebra.ι K u * ExteriorAlgebra.ι K w =
        -(ExteriorAlgebra.ι K w * ExteriorAlgebra.ι K u) :=
      eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap u w)
    change ExteriorAlgebra.ι K u * ExteriorAlgebra.ι K v * ExteriorAlgebra.ι K w =
      ExteriorAlgebra.ι K w * (ExteriorAlgebra.ι K u * ExteriorAlgebra.ι K v)
    rw [mul_assoc, hvw, mul_neg, ← mul_assoc, huw, neg_mul, neg_neg, mul_assoc]
  | mul x y ihx ihy => exact ihx.mul_right ihy
  | add x y ihx ihy => exact ihx.add_right ihy

private lemma basis_pair_exists_mul {n : ℕ} (b : Module.Basis (Fin n) K P.W)
    (s : Set.powersetCard (Fin n) 2) :
    ∃ u v : P.W, b.ExteriorAlgebra s.val = ExteriorAlgebra.ι K u * ExteriorAlgebra.ι K v := by
  obtain ⟨i, j, hij, hs_eq⟩ := Finset.card_eq_two.mp (Set.powersetCard.mem_iff.mp s.2)
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact ⟨b i, b j, by rw [hs_eq, TauCeti.ExteriorAlgebra.basis_pair b hlt]⟩
  · rw [Finset.pair_comm] at hs_eq
    exact ⟨b j, b i, by rw [hs_eq, TauCeti.ExteriorAlgebra.basis_pair b hgt]⟩

/-- `spinBivectorExp P β` maps every vector `y : P.W'` onto `P.bivectorGraphMap β y` in the
isotropic graph `P.bivectorGraph β`. -/
@[simp, grind =]
theorem spinVectorAction_spinBivectorExp_coe_W' [Module.Free K P.W] [Module.Finite K P.W]
    [Invertible (2 : K)] (β : ⋀[K]^2 P.W) (y : P.W') :
    CliffordAlgebra.spinVectorAction Q (spinBivectorExp P β) (y : V) = P.bivectorGraphMap β y := by
  classical
  let _ := Fintype.ofFinite (Module.Free.ChooseBasisIndex K P.W)
  let b := (Module.Free.chooseBasis K P.W).reindex (Fintype.equivFin _)
  apply CliffordAlgebra.ι_injective Q
  have hact :
      CliffordAlgebra.ι Q (CliffordAlgebra.spinVectorAction Q (spinBivectorExp P β) (y : V)) =
        cliffordPolarizationBivectorExp P β * CliffordAlgebra.ι Q (y : V) *
          cliffordPolarizationBivectorExp P (-β) := by
    have hmul := CliffordAlgebra.ι_spinVectorAction_apply_mul Q (spinBivectorExp P β) (y : V)
    rw [coe_spinBivectorExp] at hmul
    calc CliffordAlgebra.ι Q (CliffordAlgebra.spinVectorAction Q (spinBivectorExp P β) (y : V))
        = (CliffordAlgebra.ι Q (CliffordAlgebra.spinVectorAction Q (spinBivectorExp P β) (y : V)) *
            cliffordPolarizationBivectorExp P β) * cliffordPolarizationBivectorExp P (-β) := by
          rw [mul_assoc, cliffordPolarizationBivectorExp_mul_neg, mul_one]
      _ = cliffordPolarizationBivectorExp P β * CliffordAlgebra.ι Q (y : V) *
            cliffordPolarizationBivectorExp P (-β) := by rw [hmul]
  rw [hact]
  let cMap (x : ExteriorAlgebra K P.W) : P.W :=
    ExteriorAlgebra.ιInv (contractLeft (Q := (0 : QuadraticForm K P.W)) (P.pairingEquiv y) x)
  have hsingle : ∀ (s : Set.powersetCard (Fin _) 2) (c : K) (w : P.W),
      polarizationExteriorToClifford P (1 + c • b.ExteriorAlgebra s.val) *
        CliffordAlgebra.ι Q ((y : V) + (w : V)) *
        polarizationExteriorToClifford P (1 + (-c) • b.ExteriorAlgebra s.val) =
      CliffordAlgebra.ι Q ((y : V) + (w : V) + -(cMap (c • b.ExteriorAlgebra s.val) : V)) := by
    intro s c w
    obtain ⟨u, v, huv⟩ := basis_pair_exists_mul P b s
    have hcomm_w : Commute
        (polarizationExteriorToClifford P (1 + c • b.ExteriorAlgebra s.val))
        (CliffordAlgebra.ι Q (w : V)) := by
      rw [← polarizationExteriorToClifford_ι, huv]
      exact ((Commute.one_left _).add_left
        ((exterior_bivector_commute P u v _).smul_left c)).map (polarizationExteriorToClifford P)
    have hinv_cancel :
        polarizationExteriorToClifford P (1 + c • b.ExteriorAlgebra s.val) *
          polarizationExteriorToClifford P (1 + (-c) • b.ExteriorAlgebra s.val) = 1 := by
      rw [← map_mul, huv, ← map_one (polarizationExteriorToClifford P)]
      congr 1
      have hvu : ExteriorAlgebra.ι K v * ExteriorAlgebra.ι K u =
          -(ExteriorAlgebra.ι K u * ExteriorAlgebra.ι K v) :=
        eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap v u)
      let E : ExteriorAlgebra K P.W := ExteriorAlgebra.ι K u * ExteriorAlgebra.ι K v
      have hsq : E * E = 0 := by
        calc E * E = ExteriorAlgebra.ι K u * (ExteriorAlgebra.ι K v * ExteriorAlgebra.ι K u) *
                ExteriorAlgebra.ι K v := by dsimp only [E]; noncomm_ring
          _ = -(ExteriorAlgebra.ι K u * ExteriorAlgebra.ι K u *
                (ExteriorAlgebra.ι K v * ExteriorAlgebra.ι K v)) := by
              rw [hvu]; noncomm_ring
          _ = 0 := by simp
      calc (1 + c • E) * (1 + (-c) • E)
          = 1 + (c • E + (-c) • E) + (c • E) * ((-c) • E) := by
            rw [add_mul, mul_add, mul_add, one_mul, mul_one, one_mul]; abel
        _ = 1 := by
            rw [← add_smul, add_neg_cancel, zero_smul, add_zero, smul_mul_smul_comm, hsq,
              smul_zero, add_zero]
    have hW_part :
        polarizationExteriorToClifford P (1 + c • b.ExteriorAlgebra s.val) *
          CliffordAlgebra.ι Q (w : V) *
          polarizationExteriorToClifford P (1 + (-c) • b.ExteriorAlgebra s.val) =
        CliffordAlgebra.ι Q (w : V) := by
      rw [hcomm_w.eq, mul_assoc, hinv_cancel, mul_one]
    have hY_part :
        polarizationExteriorToClifford P (1 + c • b.ExteriorAlgebra s.val) *
          CliffordAlgebra.ι Q (y : V) *
          polarizationExteriorToClifford P (1 + (-c) • b.ExteriorAlgebra s.val) =
        CliffordAlgebra.ι Q ((y : V) + -(cMap (c • b.ExteriorAlgebra s.val) : V)) := by
      have hlhs :
          polarizationExteriorToClifford P (1 + c • b.ExteriorAlgebra s.val) *
            CliffordAlgebra.ι Q (y : V) *
            polarizationExteriorToClifford P (1 + (-c) • b.ExteriorAlgebra s.val) =
          (1 + c • (CliffordAlgebra.ι Q (u : V) * CliffordAlgebra.ι Q (v : V))) *
            CliffordAlgebra.ι Q (y : V) *
            (1 - c • (CliffordAlgebra.ι Q (u : V) * CliffordAlgebra.ι Q (v : V))) := by
        rw [huv]; simp [map_add, map_smul, map_mul, sub_eq_add_neg, neg_smul]
      rw [hlhs, transvection_conj_ι_W' P u v c y]
      congr 2
      have hcon :
          contractLeft (Q := (0 : QuadraticForm K P.W)) (P.pairingEquiv y)
            (c • b.ExteriorAlgebra s.val) =
          ExteriorAlgebra.ι K
            (c • (QuadraticMap.polar Q (u : V) (y : V) • v -
              QuadraticMap.polar Q (v : V) (y : V) • u)) := by
        rw [huv, map_smul]
        change c • contractLeft (Q := (0 : QuadraticForm K P.W)) (P.pairingEquiv y)
            (CliffordAlgebra.ι 0 u * CliffordAlgebra.ι 0 v) = _
        rw [contractLeft_ι_mul, contractLeft_ι, Algebra.algebraMap_eq_smul_one,
          mul_smul_comm, mul_one, P.pairingEquiv_apply, P.pairingEquiv_apply,
          QuadraticMap.polar_comm Q (u : V), QuadraticMap.polar_comm Q (v : V)]
        simp [map_sub, map_smul, smul_sub]
      dsimp only [cMap]
      rw [hcon, ExteriorAlgebra.ι_leftInverse]
      simp [sub_eq_add_neg, add_comm]
    rw [map_add (CliffordAlgebra.ι Q), mul_add, add_mul, hY_part, hW_part, ← map_add]
    congr 1
    abel
  rw [cliffordPolarizationBivectorExp_def, cliffordPolarizationBivectorExp_def,
    ExteriorAlgebra.bivectorExp_def, ExteriorAlgebra.bivectorExp_def,
    map_list_prod, map_list_prod, List.map_map, List.map_map]
  set L := (Finset.univ :
    Finset (Set.powersetCard (Fin (Fintype.card (Module.Free.ChooseBasisIndex K P.W))) 2)).toList
  have hlist : ∀ (l : List (Set.powersetCard _ 2)) (w : P.W),
      (l.map fun s ↦ polarizationExteriorToClifford P
        (1 + (b.exteriorPower 2).repr β s • b.ExteriorAlgebra s.val)).prod *
      CliffordAlgebra.ι Q ((y : V) + (w : V)) *
      (l.map fun s ↦ polarizationExteriorToClifford P
        (1 + (b.exteriorPower 2).repr (-β) s • b.ExteriorAlgebra s.val)).prod =
      CliffordAlgebra.ι Q ((y : V) + (w : V) +
        -(cMap (l.map fun s ↦ (b.exteriorPower 2).repr β s • b.ExteriorAlgebra s.val).sum : V))
          := by
    intro l
    induction l with
    | nil =>
      intro w
      simp [cMap]
    | cons s t ih =>
      intro w
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      obtain ⟨u, v, huv⟩ := basis_pair_exists_mul P b s
      have hcomm : Commute
          (polarizationExteriorToClifford P
            (1 + (b.exteriorPower 2).repr (-β) s • b.ExteriorAlgebra s.val))
          (t.map fun s' ↦ polarizationExteriorToClifford P
            (1 + (b.exteriorPower 2).repr (-β) s' • b.ExteriorAlgebra s'.val)).prod := by
        refine Commute.list_prod_right _ _ fun x hx ↦ ?_
        obtain ⟨s', _, rfl⟩ := List.mem_map.mp hx
        rw [huv]
        exact ((Commute.one_left _).add_left
          ((exterior_bivector_commute P u v _).smul_left _)).map (polarizationExteriorToClifford P)
      have hreassoc :
          (polarizationExteriorToClifford P
              (1 + (b.exteriorPower 2).repr β s • b.ExteriorAlgebra s.val) *
            (t.map fun s' ↦ polarizationExteriorToClifford P
              (1 + (b.exteriorPower 2).repr β s' • b.ExteriorAlgebra s'.val)).prod) *
          CliffordAlgebra.ι Q ((y : V) + (w : V)) *
          (polarizationExteriorToClifford P
              (1 + (b.exteriorPower 2).repr (-β) s • b.ExteriorAlgebra s.val) *
            (t.map fun s' ↦ polarizationExteriorToClifford P
              (1 + (b.exteriorPower 2).repr (-β) s' • b.ExteriorAlgebra s'.val)).prod) =
          polarizationExteriorToClifford P
              (1 + (b.exteriorPower 2).repr β s • b.ExteriorAlgebra s.val) *
            ((t.map fun s' ↦ polarizationExteriorToClifford P
              (1 + (b.exteriorPower 2).repr β s' • b.ExteriorAlgebra s'.val)).prod *
              CliffordAlgebra.ι Q ((y : V) + (w : V)) *
              (t.map fun s' ↦ polarizationExteriorToClifford P
                (1 + (b.exteriorPower 2).repr (-β) s' • b.ExteriorAlgebra s'.val)).prod) *
            polarizationExteriorToClifford P
              (1 + (b.exteriorPower 2).repr (-β) s • b.ExteriorAlgebra s.val) := by
        rw [hcomm.eq]
        simp only [mul_assoc]
      rw [hreassoc, ih w]
      have hneg :
          polarizationExteriorToClifford P
            (1 + (b.exteriorPower 2).repr (-β) s • b.ExteriorAlgebra s.val) =
          polarizationExteriorToClifford P
            (1 + (-((b.exteriorPower 2).repr β s)) • b.ExteriorAlgebra s.val) := by
        simp [map_neg]
      rw [hneg]
      let w_tail : P.W :=
        -cMap (t.map fun s' ↦ (b.exteriorPower 2).repr β s' • b.ExteriorAlgebra s'.val).sum
      have hw_eq :
          (y : V) + (w : V) +
            -(cMap (t.map fun s' ↦ (b.exteriorPower 2).repr β s' •
                b.ExteriorAlgebra s'.val).sum : V) =
          (y : V) + ((w + w_tail : P.W) : V) := by
        simp only [w_tail, Submodule.coe_add, Submodule.coe_neg, add_assoc]
      rw [hw_eq, hsingle s ((b.exteriorPower 2).repr β s) (w + w_tail)]
      congr 1
      simp only [w_tail, cMap, map_add, neg_add, Submodule.coe_add, Submodule.coe_neg]
      abel
  have hL_sum :
      (L.map fun s ↦ (b.exteriorPower 2).repr β s • b.ExteriorAlgebra s.val).sum =
        (β : ExteriorAlgebra K P.W) := by
    rw [Finset.sum_map_toList]
    conv_rhs => rw [← (b.exteriorPower 2).sum_repr β]
    rw [Submodule.coe_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Submodule.coe_smul_of_tower, ExteriorAlgebra.basis_eq_coe_basis b s]
  have hres := hlist L 0
  simp only [Submodule.coe_zero, add_zero] at hres
  exact hres.trans (by rw [hL_sum, P.bivectorGraphMap_apply, add_comm])

/-- **Bivector exponential orthogonal isometry bridge**: for any polarization
`P : TauCeti.SpinPolarizationData Q` with finite free `P.W` over a commutative ring `K` with
`[Invertible (2 : K)]` and any `β : ⋀[K]^2 P.W`, the lifted spin element `g := spinBivectorExp P β`
acts via `CliffordAlgebra.spinVectorAction Q g` preserving `Q`, satisfies twisted adjoint
conjugation `exp(β) * ι Q v * exp(-β) = ι Q (spinVectorAction Q g v)`, fixes `P.W` pointwise, and
maps `P.W'` onto `P.bivectorGraph β`. -/
theorem bivectorExp_twistedAdjoint_isIsometry [Module.Free K P.W] [Module.Finite K P.W]
    [Invertible (2 : K)] (β : ⋀[K]^2 P.W) :
    (∀ v : V, Q (CliffordAlgebra.spinVectorAction Q (spinBivectorExp P β) v) = Q v) ∧
    (∀ v : V,
      cliffordPolarizationBivectorExp P β * CliffordAlgebra.ι Q v *
          cliffordPolarizationBivectorExp P (-β) =
        CliffordAlgebra.ι Q (CliffordAlgebra.spinVectorAction Q (spinBivectorExp P β) v)) ∧
    (∀ w : P.W, CliffordAlgebra.spinVectorAction Q (spinBivectorExp P β) (w : V) = (w : V)) ∧
    (∀ y : P.W',
      CliffordAlgebra.spinVectorAction Q (spinBivectorExp P β) (y : V) =
        P.bivectorGraphMap β y) := by
  refine ⟨fun v ↦ CliffordAlgebra.spinVectorAction_map_app Q (spinBivectorExp P β) v,
    fun v ↦ ?_,
    spinVectorAction_spinBivectorExp_coe_W P β,
    spinVectorAction_spinBivectorExp_coe_W' P β⟩
  have hmul := CliffordAlgebra.ι_spinVectorAction_apply_mul Q (spinBivectorExp P β) v
  rw [coe_spinBivectorExp] at hmul
  calc cliffordPolarizationBivectorExp P β * CliffordAlgebra.ι Q v *
        cliffordPolarizationBivectorExp P (-β)
      = (CliffordAlgebra.ι Q (CliffordAlgebra.spinVectorAction Q (spinBivectorExp P β) v) *
          cliffordPolarizationBivectorExp P β) * cliffordPolarizationBivectorExp P (-β) := by
        rw [hmul]
    _ = CliffordAlgebra.ι Q (CliffordAlgebra.spinVectorAction Q (spinBivectorExp P β) v) := by
        rw [mul_assoc, cliffordPolarizationBivectorExp_mul_neg, mul_one]

end PolarizationSpinExp

end BivectorExpSpinBridge

/-! ### 3. Even Center, Signed Discriminant, and Arf/Dickson Bridge -/

section EvenCenterArfBridge

section CharFreeDiscriminant

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {Q : QuadraticForm R M} {m : ℕ}

/-- Multiplicative factorization `1 - 2 • casimirArf Q e f = ∏_i (1 - 2 • planeCasimir Q e f i)`
over every commutative ring `R`. -/
theorem one_sub_two_smul_casimirArf_eq_prod (Q : QuadraticForm R M) (e f : Fin m → M) :
    1 - (2 : R) • casimirArf Q e f =
      ((List.finRange m).map fun i ↦ 1 - (2 : R) • planeCasimir Q e f i).prod := by
  have hfold : ∀ l : List (even Q),
      1 - (2 : R) • List.foldr etaleStar 0 l = (l.map fun x ↦ 1 - (2 : R) • x).prod := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.foldr_cons, List.map_cons, List.prod_cons]
      have h2 : ∀ x : even Q, (2 : R) • x = 2 * x := fun x ↦ by rw [two_smul, two_mul]
      rw [h2, one_sub_two_mul_etaleStar, ← h2, ← h2, ih]
  rw [casimirArf_def, hfold, List.ofFn_eq_map, List.map_map]
  rfl

/-- Multiplicative factorization `1 - 4 * arfScalar Q e f = ∏_i (1 - 4 * Q(e_i) Q(f_i))`
over every commutative ring `R`. -/
theorem one_sub_four_mul_arfScalar_eq_prod (Q : QuadraticForm R M) (e f : Fin m → M) :
    1 - 4 * arfScalar Q e f =
      ((List.finRange m).map fun i ↦ 1 - 4 * (Q (e i) * Q (f i))).prod := by
  have hfold : ∀ l : List R,
      1 - 4 * List.foldr arfDiscrOp 0 l = (l.map fun c ↦ 1 - 4 * c).prod := by
    intro l
    induction l with
    | nil => simp
    | cons c t ih =>
      simp only [List.foldr_cons, List.map_cons, List.prod_cons, one_sub_four_mul_arfDiscrOp, ih]
  rw [arfScalar_def, hfold, List.ofFn_eq_map, List.map_map]
  rfl

/-- **Characteristic-free Casimir–discriminant identity**: for any symplectic polar frame `(e, f)`
over *any* commutative ring `R`,
`(1 - 2 • casimirArf Q e f) ^ 2 = algebraMap R (even Q) (1 - 4 * arfScalar Q e f)`.
In characteristic `≠ 2`, `1 - 2 • casimirArf` is a central square root of the signed discriminant
`1 - 4 * Δ`; in characteristic `2`, the relation specializes to `z ^ 2 + z = Δ`. -/
theorem one_sub_two_smul_casimirArf_sq {e f : Fin m → M} (hf : Q.IsSymplecticPolarFrame e f) :
    (1 - (2 : R) • casimirArf Q e f) ^ 2 =
      algebraMap R (even Q) (1 - 4 * arfScalar Q e f) := by
  have hz : casimirArf Q e f ^ 2 - casimirArf Q e f =
      -algebraMap R (even Q) (arfScalar Q e f) :=
    eq_neg_of_add_eq_zero_left (casimirArf_sq_sub_self hf)
  have h2 : (2 : R) • casimirArf Q e f = 2 * casimirArf Q e f := by rw [two_smul, two_mul]
  rw [h2]
  calc (1 - 2 * casimirArf Q e f) ^ 2
      = 1 + 4 * (casimirArf Q e f ^ 2 - casimirArf Q e f) := by noncomm_ring
    _ = 1 + 4 * (-algebraMap R (even Q) (arfScalar Q e f)) := by rw [hz]
    _ = algebraMap R (even Q) (1 - 4 * arfScalar Q e f) := by
        simp only [map_sub, map_one, map_mul, map_ofNat]
        noncomm_ring

/-- Even-generator orthogonality relations bridging `Even.Conjugation` with `planeCasimir`:
for orthogonal `x, y : M`, `(even.ι Q).bilin x y` anticommutes with its swap and squares to
`-(Q x * Q y)`. -/
theorem even_ι_bilin_ortho_bridge {x y : M} (h : Q.IsOrtho x y) :
    (even.ι Q).bilin x y + (even.ι Q).bilin y x = 0 ∧
      (even.ι Q).bilin x y * (even.ι Q).bilin x y = algebraMap R (even Q) (-(Q x * Q y)) :=
  ⟨by rw [even_ι_bilin_add_swap, h.polar_eq_zero, map_zero],
    even_ι_bilin_mul_self_of_isOrtho h⟩

end CharFreeDiscriminant

private lemma neg_one_pow_choose_two_of_even {R : Type*} [Ring R] {n : ℕ} (hn : Even n) :
    (-1 : R) ^ n.choose 2 = (-1 : R) ^ (n / 2) := by
  obtain ⟨m, rfl⟩ := hn
  have hdiv : (m + m) / 2 = m := by omega
  rw [hdiv]
  rcases m with _ | m
  · simp
  · have hch : (m + 1 + (m + 1)).choose 2 = (m + 1) + 2 * ((m + 1) * m) := by
      have : (2 * (m + 1)).choose 2 = (m + 1) * (2 * m + 1) := by
        rw [Nat.choose_two_right, show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
        exact Nat.div_eq_of_eq_mul_left (by omega) (by ring)
      rw [show m + 1 + (m + 1) = 2 * (m + 1) by omega, this]; ring
    rw [hch, pow_add, pow_mul]
    norm_num

private lemma charP_two_of_two_eq_zero {K : Type*} [Field K] (h2 : (2 : K) = 0) :
    CharP K 2 := by
  refine ⟨fun n ↦ ?_⟩
  rw [← Nat.mod_add_div n 2, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, h2, zero_mul, add_zero]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h, Nat.dvd_iff_mod_eq_zero]

private noncomputable def adjoinRootDiscrEquivArf {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (Δ : K) :
    AdjoinRoot (X ^ 2 - C (1 - 4 * Δ)) ≃ₐ[K] AdjoinRoot (X ^ 2 - X + C Δ) := by
  let p₁ : K[X] := X ^ 2 - C (1 - 4 * Δ)
  let p₂ : K[X] := X ^ 2 - X + C Δ
  let r₁ : AdjoinRoot p₁ := AdjoinRoot.root p₁
  let r₂ : AdjoinRoot p₂ := AdjoinRoot.root p₂
  have hr₁ : r₁ ^ 2 - (1 - 4 * AdjoinRoot.of p₁ Δ) = 0 := by
    have h := AdjoinRoot.eval₂_root p₁
    simp only [p₁, eval₂_sub, eval₂_X_pow, eval₂_C] at h
    simpa only [map_sub, map_one, map_mul, map_ofNat] using h
  have hr₂ : r₂ ^ 2 - r₂ + AdjoinRoot.of p₂ Δ = 0 := by
    have h := AdjoinRoot.eval₂_root p₂
    simpa only [p₂, eval₂_add, eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_C] using h
  let f : AdjoinRoot p₁ →ₐ[K] AdjoinRoot p₂ :=
    AdjoinRoot.liftAlgHom p₁ (Algebra.ofId K (AdjoinRoot p₂)) (1 - 2 * r₂) (by
      rw [eval₂_sub, eval₂_X_pow, eval₂_C]
      simp only [AlgHom.coe_toRingHom, Algebra.ofId_apply, AdjoinRoot.algebraMap_eq,
        map_sub, map_one, map_mul, map_ofNat]
      linear_combination 4 * hr₂)
  let q : AdjoinRoot p₁ := AdjoinRoot.of p₁ (2 : K)⁻¹
  have h2q : 2 * q = 1 := by
    dsimp only [q]
    rw [← map_ofNat (AdjoinRoot.of p₁) 2, ← map_mul, mul_inv_cancel₀ h2, map_one]
  let g : AdjoinRoot p₂ →ₐ[K] AdjoinRoot p₁ :=
    AdjoinRoot.liftAlgHom p₂ (Algebra.ofId K (AdjoinRoot p₁)) (q * (1 - r₁)) (by
      simp only [p₂, eval₂_add, eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_C, AlgHom.coe_toRingHom,
        Algebra.ofId_apply, AdjoinRoot.algebraMap_eq]
      have h4x : 4 * ((q * (1 - r₁)) ^ 2 - q * (1 - r₁) + AdjoinRoot.of p₁ Δ) = 0 := by
        linear_combination ((1 - r₁) ^ 2 * (2 * q + 1) - 2 * (1 - r₁)) * h2q + hr₁
      have h4q : q ^ 2 * 4 = 1 := by linear_combination (2 * q + 1) * h2q
      linear_combination q ^ 2 * h4x - ((q * (1 - r₁)) ^ 2 - q * (1 - r₁) +
        AdjoinRoot.of p₁ Δ) * h4q)
  refine AlgEquiv.ofAlgHom f g ?_ ?_
  · apply AdjoinRoot.algHom_ext
    change f (g r₂) = r₂
    have hgr₂ : g r₂ = q * (1 - r₁) := AdjoinRoot.liftAlgHom_root _ _ _ _
    have hfr₁ : f r₁ = 1 - 2 * r₂ := AdjoinRoot.liftAlgHom_root _ _ _ _
    have hfq : f q = AdjoinRoot.of p₂ (2 : K)⁻¹ := AlgHom.commutes f (2 : K)⁻¹
    rw [hgr₂, map_mul, map_sub, map_one, hfr₁, hfq]
    have h2inv : (2 : AdjoinRoot p₂) * AdjoinRoot.of p₂ (2 : K)⁻¹ = 1 := by
      rw [← map_ofNat (AdjoinRoot.of p₂) 2, ← map_mul, mul_inv_cancel₀ h2, map_one]
    linear_combination r₂ * h2inv
  · apply AdjoinRoot.algHom_ext
    change g (f r₁) = r₁
    have hfr₁ : f r₁ = 1 - 2 * r₂ := AdjoinRoot.liftAlgHom_root _ _ _ _
    have hgr₂ : g r₂ = q * (1 - r₁) := AdjoinRoot.liftAlgHom_root _ _ _ _
    rw [hfr₁, map_sub, map_one, map_mul, map_ofNat, hgr₂]
    linear_combination -(1 - r₁) * h2q

/-- **Characteristic-`≠ 2` even-center discriminant theorem**: for an anisotropic orthogonal
spanning list `l` of positive even length over a field `K` with `[NeZero (2 : K)]` and signed
discriminant `d = (-1) ^ (l.length / 2) * (l.map Q).prod`, the center `Subalgebra.center K (even Q)`
is `K`-algebra isomorphic to `AdjoinRoot (X ^ 2 - C d)`, has dimension `2`, is a field iff `d` is
not a square, and splits as `K × K` iff `d` is a square. -/
theorem evenCenter_charNeTwo_discriminant {K V : Type*} [Field K] [NeZero (2 : K)]
    [AddCommGroup V] [Module K V] {Q : QuadraticForm K V} {l : List V}
    (hl : l.Pairwise Q.IsOrtho) (hlen : Even l.length) (hne : l ≠ [])
    (hspan : Submodule.span K {x : V | x ∈ l} = ⊤) (hQl : ∀ v ∈ l, Q v ≠ 0) :
    let d : K := (-1 : K) ^ (l.length / 2) * (l.map Q).prod
    Nonempty (AdjoinRoot (X ^ 2 - C d) ≃ₐ[K] Subalgebra.center K (even Q)) ∧
      Module.finrank K (Subalgebra.center K (even Q)) = 2 ∧
      (IsField (Subalgebra.center K (even Q)) ↔ ¬ IsSquare d) ∧
      (Nonempty (Subalgebra.center K (even Q) ≃ₐ[K] K × K) ↔ IsSquare d) := by
  intro d
  have hd : (-1 : K) ^ l.length.choose 2 * (l.map Q).prod = d := by
    simp only [d, neg_one_pow_choose_two_of_even hlen]
  let e := CliffordAlgebra.adjoinRootEquivCenterEven hl hlen hne hspan hQl
  have hfin : Module.finrank K (Subalgebra.center K (even Q)) = 2 := by
    calc Module.finrank K (Subalgebra.center K (even Q))
        = Module.finrank K
            (AdjoinRoot (X ^ 2 - C ((-1 : K) ^ l.length.choose 2 * (l.map Q).prod))) :=
          e.toLinearEquiv.finrank_eq.symm
      _ = (X ^ 2 - C ((-1 : K) ^ l.length.choose 2 * (l.map Q).prod)).natDegree :=
          (AdjoinRoot.powerBasis (X_pow_sub_C_ne_zero two_pos _)).finrank
      _ = 2 := natDegree_X_pow_sub_C _
  have hEq : ∀ a b : K, a = b →
      Nonempty (AdjoinRoot (X ^ 2 - C a) ≃ₐ[K] Subalgebra.center K (even Q)) →
      Nonempty (AdjoinRoot (X ^ 2 - C b) ≃ₐ[K] Subalgebra.center K (even Q)) := by
    rintro a _ rfl h; exact h
  refine ⟨hEq _ _ hd ⟨e⟩, hfin, ?_, ?_⟩
  · simpa only [hd] using isField_center_even_iff_not_isSquare_discriminant hl hlen hne hspan hQl
  · simpa only [hd] using
      nonempty_center_even_algEquiv_prod_iff_isSquare_discriminant hl hlen hne hspan hQl

/-- **Characteristic-`2` even-center Arf–Dickson theorem**: over a field `K` of characteristic `2`
with a symplectic polar basis `b` of positive half-rank `0 < m`, `Subalgebra.center K (even Q)` is
generated by `casimirArf`, is isomorphic to `AdjoinRoot (X ^ 2 - X + C Δ)`, has dimension `2`,
determines `Q.arfInvariant`, and controls the Dickson orientation homomorphism `dicksonHom`. -/
theorem evenCenter_charTwo_arf_dickson {K M : Type*} [Field K] [CharP K 2]
    [AddCommGroup M] [Module K M] {Q : QuadraticForm K M} {m : ℕ} (hm : 0 < m)
    (b : Module.Basis (Fin m ⊕ Fin m) K M)
    (hb : Q.IsSymplecticPolarFrame (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i))) :
    let e := fun i ↦ b (.inl i)
    let f := fun i ↦ b (.inr i)
    let z := casimirArf Q e f
    let Δ := arfScalar Q e f
    Subalgebra.center K (even Q) = Algebra.adjoin K ({z} : Set (even Q)) ∧
      Nonempty (AdjoinRoot (X ^ 2 - X + C Δ) ≃ₐ[K] Subalgebra.center K (even Q)) ∧
      Module.finrank K (Subalgebra.center K (even Q)) = 2 ∧
      z ^ 2 + z = algebraMap K (even Q) Δ ∧
      Q.arfInvariant ⟨m, b, hb⟩ =
        QuotientAddGroup.mk' (ExpChar.artinSchreierHom K 2).range Δ ∧
      (∀ g : TauCeti.QuadraticMap.orthogonalGroup Q,
        dicksonHom hm b hb g = 1 ↔
          evenEquivOfIsometry
            (TauCeti.QuadraticMap.orthogonalGroupEquivIsometryEquiv Q g) z = z) := by
  intro e f z Δ
  have hcenter := center_even_eq_adjoin_casimirArf hm b hb
  refine ⟨hcenter,
    ⟨(adjoinRootEquivAdjoinCasimirArf hm b hb).trans (Subalgebra.equivOfEq _ _ hcenter.symm)⟩,
    finrank_center_even_charTwo hm b hb,
    casimirArf_sq_add_self_charTwo Q hb,
    QuadraticForm.arfInvariant_eq_mk ⟨m, b, hb⟩ b hb,
    fun g ↦ dicksonHom_eq_one_iff hm b hb g⟩

/-- **Characteristic-free even-center discriminant–Arf bridge**: over *any* field `K` (arbitrary
characteristic) and any nondegenerate quadratic form `Q` with a symplectic polar basis `b` of
positive half-rank `0 < m`, the even center `Subalgebra.center K (even Q)` equals
`Algebra.adjoin K {casimirArf}`, is isomorphic to `AdjoinRoot (X ^ 2 - X + C Δ)` of dimension `2`,
satisfies `(1 - 2 • casimirArf) ^ 2 = 1 - 4 * Δ`, identifies with `AdjoinRoot (X ^ 2 - C (1 - 4Δ))`
(being a field iff `¬ IsSquare (1 - 4Δ)`) whenever `(2 : K) ≠ 0`, and satisfies the Artin–Schreier
equation `z ^ 2 + z = Δ` whenever `(2 : K) = 0`. -/
theorem evenCenter_discriminant_arf_bridge {K M : Type*} [Field K]
    [AddCommGroup M] [Module K M] {Q : QuadraticForm K M} (hQ : Q.Nondegenerate) {m : ℕ}
    (hm : 0 < m) (b : Module.Basis (Fin m ⊕ Fin m) K M)
    (hb : Q.IsSymplecticPolarFrame (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i))) :
    let e := fun i ↦ b (.inl i)
    let f := fun i ↦ b (.inr i)
    let z := casimirArf Q e f
    let Δ := arfScalar Q e f
    Subalgebra.center K (even Q) = Algebra.adjoin K ({z} : Set (even Q)) ∧
      Nonempty (AdjoinRoot (X ^ 2 - X + C Δ) ≃ₐ[K] Subalgebra.center K (even Q)) ∧
      Module.finrank K (Subalgebra.center K (even Q)) = 2 ∧
      (1 - (2 : K) • z) ^ 2 = algebraMap K (even Q) (1 - 4 * Δ) ∧
      ((2 : K) ≠ 0 →
        Nonempty (AdjoinRoot (X ^ 2 - C (1 - 4 * Δ)) ≃ₐ[K] Subalgebra.center K (even Q)) ∧
          (IsField (Subalgebra.center K (even Q)) ↔ ¬ IsSquare (1 - 4 * Δ))) ∧
      ((2 : K) = 0 → z ^ 2 + z = algebraMap K (even Q) Δ) := by
  intro e f z Δ
  have hfin_adj : Module.finrank K (Algebra.adjoin K ({z} : Set (even Q))) = 2 := by
    have hdeg_lt : (-X + C Δ : K[X]).degree < (X ^ 2 : K[X]).degree :=
      lt_of_le_of_lt (le_trans (degree_add_le _ _)
        (max_le (by rw [degree_neg, degree_X]) (le_trans degree_C_le (by decide))))
        (by rw [degree_X_pow]; decide)
    have hp_deg : (X ^ 2 - X + C Δ : K[X]).natDegree = 2 := by
      have hd : (X ^ 2 - X + C Δ : K[X]).degree = 2 := by
        rw [show (X ^ 2 - X + C Δ : K[X]) = X ^ 2 + (-X + C Δ) by ring,
          degree_add_eq_left_of_degree_lt hdeg_lt, degree_X_pow]
        rfl
      exact natDegree_eq_of_degree_eq_some hd
    have hp_ne : (X ^ 2 - X + C Δ : K[X]) ≠ 0 := by
      intro h0; rw [h0, natDegree_zero] at hp_deg; omega
    calc Module.finrank K (Algebra.adjoin K ({z} : Set (even Q)))
        = Module.finrank K (AdjoinRoot (X ^ 2 - X + C Δ)) :=
          (adjoinRootEquivAdjoinCasimirArf hm b hb).toLinearEquiv.finrank_eq.symm
      _ = (X ^ 2 - X + C Δ : K[X]).natDegree := (AdjoinRoot.powerBasis hp_ne).finrank
      _ = 2 := hp_deg
  have hcenter : Subalgebra.center K (even Q) = Algebra.adjoin K ({z} : Set (even Q)) := by
    by_cases h2 : (2 : K) = 0
    · let _ : CharP K 2 := charP_two_of_two_eq_zero h2
      exact center_even_eq_adjoin_casimirArf hm b hb
    · let _ : NeZero (2 : K) := ⟨h2⟩
      have hfinM : Module.finrank K M = m + m := by
        simpa [Fintype.card_sum, Fintype.card_fin] using Module.finrank_eq_card_basis b
      have hfin_c : Module.finrank K (Subalgebra.center K (even Q)) = 2 :=
        finrank_center_even Q hQ ⟨m, hfinM⟩ (by omega)
      have _ : FiniteDimensional K (Subalgebra.center K (even Q)) :=
        Module.finite_of_finrank_pos (by omega)
      have hle : Algebra.adjoin K ({z} : Set (even Q)) ≤ Subalgebra.center K (even Q) :=
        Algebra.adjoin_le (Set.singleton_subset_iff.mpr (casimirArf_mem_center b hb))
      exact (Subalgebra.toSubmodule_injective
        (Submodule.eq_of_le_of_finrank_eq hle (hfin_adj.trans hfin_c.symm))).symm
  let eCenter : AdjoinRoot (X ^ 2 - X + C Δ) ≃ₐ[K] Subalgebra.center K (even Q) :=
    (adjoinRootEquivAdjoinCasimirArf hm b hb).trans (Subalgebra.equivOfEq _ _ hcenter.symm)
  have hfin_c : Module.finrank K (Subalgebra.center K (even Q)) = 2 := by
    rw [hcenter]; exact hfin_adj
  refine ⟨hcenter, ⟨eCenter⟩, hfin_c, one_sub_two_smul_casimirArf_sq hb, fun h2 ↦ ?_, fun h2 ↦ ?_⟩
  · let eDiscr : AdjoinRoot (X ^ 2 - C (1 - 4 * Δ)) ≃ₐ[K] Subalgebra.center K (even Q) :=
      (adjoinRootDiscrEquivArf h2 Δ).trans eCenter
    refine ⟨⟨eDiscr⟩, ?_⟩
    rw [← eDiscr.toMulEquiv.isField_congr, AdjoinRoot.isField_iff_irreducible,
      irreducible_X_pow_sub_C_iff_of_prime Nat.prime_two, isSquare_iff_exists_sq]
    simp only [not_exists]
    exact forall_congr' fun _ ↦ not_congr eq_comm
  · let _ : CharP K 2 := charP_two_of_two_eq_zero h2
    exact casimirArf_sq_add_self_charTwo Q hb

end EvenCenterArfBridge

/-! ### 4. Chevalley Pairing, Exterior Filtration, and Bivector Compatibility -/

section ChevalleyBivectorBridge

section ReversalFiltration

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  (Q : QuadraticForm R M) [Invertible (2 : R)]

/-- Every quadratic Clifford element `x ∈ CliffordAlgebra.quadraticLieSubalgebra Q` is
anti-invariant under Clifford reversal: `CliffordAlgebra.reverse x = -x`. -/
theorem reverse_eq_neg_of_mem_quadraticLieSubalgebra {x : CliffordAlgebra Q}
    (hx : x ∈ CliffordAlgebra.quadraticLieSubalgebra Q) :
    CliffordAlgebra.reverse x = -x := by
  have hle : (CliffordAlgebra.quadraticLieSubalgebra Q).toSubmodule ≤
      LinearMap.ker (CliffordAlgebra.reverse + LinearMap.id) :=
    CliffordAlgebra.quadraticLieSubalgebra_toSubmodule_le_of_bivector_mem Q fun a b ↦ by
      rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply,
        CliffordAlgebra.reverse_bivector, neg_add_cancel]
  have h0 : CliffordAlgebra.reverse x + x = 0 := hle hx
  exact eq_neg_of_add_eq_zero_left h0

/-- Applying `CliffordAlgebra.equivExterior Q` to any `x : CliffordAlgebra.quadraticLieSubalgebra Q`
agrees with the canonical inverse equivalence
`((bivectorExteriorEquivQuadraticLieSubalgebra Q).symm x : ExteriorAlgebra R M)`. -/
theorem equivExterior_quadraticLieSubalgebra (x : CliffordAlgebra.quadraticLieSubalgebra Q) :
    CliffordAlgebra.equivExterior Q (x : CliffordAlgebra Q) =
      ((CliffordAlgebra.bivectorExteriorEquivQuadraticLieSubalgebra Q).symm x :
        ExteriorAlgebra R M) :=
  (CliffordAlgebra.coe_bivectorExteriorEquivQuadraticLieSubalgebra_symm_apply Q x).symm

end ReversalFiltration

section ChevalleySpinorCompatibility

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
  {Q : QuadraticForm K V} (P : TauCeti.SpinPolarizationData Q)

/-- **Infinitesimal skew-adjointness of bivectors**: for any polarization `P` with `P.line = ⊥`,
ordered basis `b : Module.Basis (Fin l) K P.W`, and quadratic Clifford element
`x : CliffordAlgebra.quadraticLieSubalgebra Q`, the spinor action of `x` is skew-adjoint with
respect to the Chevalley–Cartan bilinear form `P.chevalleySpinorBilin b`. -/
theorem chevalleySpinorBilin_spinAction_quadraticLieSubalgebra [Invertible (2 : K)]
    (hline : P.line = ⊥) {l : ℕ} (b : Module.Basis (Fin l) K P.W)
    (x : CliffordAlgebra.quadraticLieSubalgebra Q) (φ ψ : ExteriorAlgebra K P.W) :
    P.chevalleySpinorBilin b (TauCeti.spinAction Q P (x : CliffordAlgebra Q) φ) ψ +
      P.chevalleySpinorBilin b φ
        (TauCeti.spinAction Q P (x : CliffordAlgebra Q) ψ) = 0 := by
  rw [P.chevalleySpinorBilin_spinAction hline b (x : CliffordAlgebra Q) φ ψ,
    reverse_eq_neg_of_mem_quadraticLieSubalgebra Q x.2, map_neg, LinearMap.neg_apply,
    map_neg, neg_add_cancel]

/-- **Spin bivector exponential invariance**: every lifted bivector exponential
`spinBivectorExp P β` preserves the Chevalley–Cartan spinor bilinear form
`P.chevalleySpinorBilin b`. -/
@[grind =]
theorem chevalleySpinorBilin_spinRep_spinBivectorExp [Module.Free K P.W] [Module.Finite K P.W]
    [Invertible (2 : K)] (hline : P.line = ⊥) {l : ℕ} (b : Module.Basis (Fin l) K P.W)
    (β : ⋀[K]^2 P.W) (φ ψ : ExteriorAlgebra K P.W) :
    P.chevalleySpinorBilin b
        (TauCeti.spinRep Q P (spinBivectorExp P β) φ)
        (TauCeti.spinRep Q P (spinBivectorExp P β) ψ) =
      P.chevalleySpinorBilin b φ ψ :=
  P.chevalleySpinorBilin_spinRep hline b (spinBivectorExp P β) φ ψ

/-- **Chevalley pairing, exterior filtration, and bivector compatibility theorem**: for any
polarization `P : TauCeti.SpinPolarizationData Q` (`P.line = ⊥`) with basis
`b : Module.Basis (Fin l) K P.W` over a commutative ring `K` with `[Invertible (2 : K)]`,
`P.chevalleySpinorBilin b` is unimodular (`IsPerfPair`), every quadratic Clifford element lies in
`CliffordAlgebra.filtration Q 2`, maps to `⋀² V` via `bivectorExteriorEquivQuadraticLieSubalgebra`
under `equivExterior`, is reversal-anti-invariant, and acts skew-adjointly on
`P.chevalleySpinorBilin b`, while every lifted `spinBivectorExp P β` is an isometry of
`P.chevalleySpinorBilin b`. -/
theorem chevalleyPairing_exterior_filtration_equiv [Module.Free K P.W] [Module.Finite K P.W]
    [Invertible (2 : K)] (hline : P.line = ⊥) {l : ℕ} (b : Module.Basis (Fin l) K P.W) :
    (P.chevalleySpinorBilin b).IsPerfPair ∧
      (∀ x : CliffordAlgebra.quadraticLieSubalgebra Q,
        (x : CliffordAlgebra Q) ∈ CliffordAlgebra.filtration Q 2 ∧
          CliffordAlgebra.equivExterior Q (x : CliffordAlgebra Q) =
            ((CliffordAlgebra.bivectorExteriorEquivQuadraticLieSubalgebra Q).symm x :
              ExteriorAlgebra K V) ∧
          CliffordAlgebra.reverse (x : CliffordAlgebra Q) = -(x : CliffordAlgebra Q)) ∧
      (∀ (x : CliffordAlgebra.quadraticLieSubalgebra Q) (φ ψ : ExteriorAlgebra K P.W),
        P.chevalleySpinorBilin b (TauCeti.spinAction Q P (x : CliffordAlgebra Q) φ) ψ +
          P.chevalleySpinorBilin b φ (TauCeti.spinAction Q P (x : CliffordAlgebra Q) ψ) = 0) ∧
      (∀ (β : ⋀[K]^2 P.W) (φ ψ : ExteriorAlgebra K P.W),
        P.chevalleySpinorBilin b
            (TauCeti.spinRep Q P (spinBivectorExp P β) φ)
            (TauCeti.spinRep Q P (spinBivectorExp P β) ψ) =
          P.chevalleySpinorBilin b φ ψ) :=
  ⟨P.isPerfPair_chevalleySpinorBilin b,
    fun x ↦ ⟨CliffordAlgebra.quadraticLieSubalgebra_le_filtration_two Q x.2,
      equivExterior_quadraticLieSubalgebra Q x,
      reverse_eq_neg_of_mem_quadraticLieSubalgebra Q x.2⟩,
    fun x φ ψ ↦ chevalleySpinorBilin_spinAction_quadraticLieSubalgebra P hline b x φ ψ,
    fun β φ ψ ↦ chevalleySpinorBilin_spinRep_spinBivectorExp P hline b β φ ψ⟩

end ChevalleySpinorCompatibility

end ChevalleyBivectorBridge

/-! ### 5. Concrete Non-Vacuity Witnesses -/

section NonVacuityWitnesses

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Concrete nontrivial witness over `ℚ` on `TauCeti.splitEvenForm ℚ 2` demonstrating joint
non-vacuity of `bivector_lieSubalgebra_iso_so`, `spinBivectorExp` (with a genuinely nontrivial
element `spinBivectorExp P β ≠ 1`), `bivectorExp_twistedAdjoint_isIsometry`, and
`chevalleyPairing_exterior_filtration_equiv`. -/
theorem witness_splitEven_bivector_spin_chevalley :
    let Q := TauCeti.splitEvenForm ℚ 2
    let P := TauCeti.splitEvenPolarization ℚ 2
    let b := TauCeti.splitEvenBasis ℚ 2
    Nonempty (CliffordAlgebra.quadraticLieSubalgebra Q ≃ₗ⁅ℚ⁆
        skewAdjointLieSubalgebra (QuadraticMap.polarBilin Q)) ∧
      (∃ β : ⋀[ℚ]^2 P.W, β ≠ 0 ∧ spinBivectorExp P β ≠ 1 ∧
        (∀ v, Q (CliffordAlgebra.spinVectorAction Q (spinBivectorExp P β) v) = Q v) ∧
        (∀ φ ψ, P.chevalleySpinorBilin b
            (TauCeti.spinRep Q P (spinBivectorExp P β) φ)
            (TauCeti.spinRep Q P (spinBivectorExp P β) ψ) =
          P.chevalleySpinorBilin b φ ψ)) ∧
      (P.chevalleySpinorBilin b).IsPerfPair ∧
      (∀ (x : CliffordAlgebra.quadraticLieSubalgebra Q) (φ ψ : ExteriorAlgebra ℚ P.W),
        P.chevalleySpinorBilin b (TauCeti.spinAction Q P (x : CliffordAlgebra Q) φ) ψ +
          P.chevalleySpinorBilin b φ (TauCeti.spinAction Q P (x : CliffordAlgebra Q) ψ) = 0) := by
  let Q := TauCeti.splitEvenForm ℚ 2
  let P := TauCeti.splitEvenPolarization ℚ 2
  let b := TauCeti.splitEvenBasis ℚ 2
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  have hQ : Q.Nondegenerate := TauCeti.nondegenerate_splitEvenForm ℚ 2
  have hline : P.line = ⊥ := TauCeti.splitEvenPolarization_line ℚ 2
  have hche := chevalleyPairing_exterior_filtration_equiv P hline b
  let s01 : Set.powersetCard (Fin 2) 2 := ⟨{0, 1}, Set.powersetCard.mem_iff.mpr (by decide)⟩
  let β : ⋀[ℚ]^2 P.W := (b.exteriorPower 2) s01
  have hβ_ne : β ≠ 0 := (b.exteriorPower 2).ne_zero s01
  have hβ_coe : (β : ExteriorAlgebra ℚ P.W) =
      ExteriorAlgebra.ι ℚ (b 0) * ExteriorAlgebra.ι ℚ (b 1) := by
    rw [← ExteriorAlgebra.basis_eq_coe_basis b s01]
    exact TauCeti.ExteriorAlgebra.basis_pair b (i := 0) (j := 1) (by decide)
  have hspin_ne : spinBivectorExp P β ≠ 1 := by
    intro h1
    let y : P.W' := P.dualVector b 0
    have hact := spinVectorAction_spinBivectorExp_coe_W' P β y
    have hone : CliffordAlgebra.spinVectorAction Q 1 (y : TauCeti.SplitEvenSpace ℚ 2) = y :=
      CliffordAlgebra.spinVectorAction_eq_of_mul_ι_eq Q 1 (by simp)
    rw [h1, hone, P.bivectorGraphMap_apply] at hact
    have hcon : contractLeft (Q := (0 : QuadraticForm ℚ P.W)) (P.pairingEquiv y)
        (β : ExteriorAlgebra ℚ P.W) = ExteriorAlgebra.ι ℚ (b 1) := by
      rw [hβ_coe]
      change contractLeft (Q := (0 : QuadraticForm ℚ P.W)) (P.pairingEquiv y)
          (CliffordAlgebra.ι 0 (b 0) * CliffordAlgebra.ι 0 (b 1)) = _
      rw [contractLeft_ι_mul, contractLeft_ι, P.pairingEquiv_apply, P.pairingEquiv_apply]
      have h0 : QuadraticMap.polar Q (b 0 : TauCeti.SplitEvenSpace ℚ 2) y = 1 := by
        have h := P.polar_dualVector b 0 0; simp only [↓reduceIte] at h; exact h
      have h1' : QuadraticMap.polar Q (b 1 : TauCeti.SplitEvenSpace ℚ 2) y = 0 := by
        have h := P.polar_dualVector b 0 1; simp only [Fin.reduceEq, ↓reduceIte] at h; exact h
      rw [h0, h1', one_smul, map_zero (algebraMap ℚ (CliffordAlgebra (0 : QuadraticForm ℚ P.W))),
        mul_zero, sub_zero]
    rw [hcon, ExteriorAlgebra.ι_leftInverse] at hact
    have hb1_zero : ((b 1 : P.W) : TauCeti.SplitEvenSpace ℚ 2) = 0 :=
      neg_eq_zero.mp (by simpa using (eq_sub_of_add_eq hact.symm).symm)
    exact b.ne_zero 1 (Subtype.ext hb1_zero)
  refine ⟨⟨bivectorLieSubalgebraIsoSO Q hQ⟩,
    ⟨β, hβ_ne, hspin_ne, (bivectorExp_twistedAdjoint_isIsometry P β).1, hche.2.2.2 β⟩,
    hche.1, hche.2.2.1⟩

/-- Concrete characteristic-`2` witness over `ZMod 2` applying `evenCenter_charTwo_arf_dickson` and
`evenCenter_discriminant_arf_bridge` to both `zmod2HyperbolicForm` (Arf invariant `0`) and
`zmod2AnisotropicForm` (nonzero Arf invariant `1`). -/
theorem witness_zmod2_evenCenter_arf_dickson :
    Module.finrank (ZMod 2) (Subalgebra.center (ZMod 2)
        (even QuadraticForm.zmod2HyperbolicForm)) = 2 ∧
      Module.finrank (ZMod 2) (Subalgebra.center (ZMod 2)
        (even QuadraticForm.zmod2AnisotropicForm)) = 2 ∧
      QuadraticForm.zmod2HyperbolicForm.arfInvariant
        QuadraticForm.hasSymplecticPolarBasis_zmod2HyperbolicForm = 0 ∧
      QuadraticForm.zmod2AnisotropicForm.arfInvariant
        QuadraticForm.hasSymplecticPolarBasis_zmod2AnisotropicForm ≠ 0 ∧
      Nonempty (AdjoinRoot (X ^ 2 - X + C (0 : ZMod 2)) ≃ₐ[ZMod 2]
        Subalgebra.center (ZMod 2) (even QuadraticForm.zmod2HyperbolicForm)) ∧
      Nonempty (AdjoinRoot (X ^ 2 - X + C (1 : ZMod 2)) ≃ₐ[ZMod 2]
        Subalgebra.center (ZMod 2) (even QuadraticForm.zmod2AnisotropicForm)) := by
  have hHyp := evenCenter_charTwo_arf_dickson Nat.one_pos QuadraticForm.zmod2Fin2Basis
    QuadraticForm.isSymplecticPolarFrame_zmod2HyperbolicForm
  have hAniso := evenCenter_charTwo_arf_dickson Nat.one_pos QuadraticForm.zmod2Fin2Basis
    QuadraticForm.isSymplecticPolarFrame_zmod2AnisotropicForm
  have hΔ0 : arfScalar QuadraticForm.zmod2HyperbolicForm
      (fun i ↦ QuadraticForm.zmod2Fin2Basis (.inl i))
      (fun i ↦ QuadraticForm.zmod2Fin2Basis (.inr i)) = 0 := by
    rw [arfScalar_one, QuadraticForm.zmod2Fin2Basis_inl_zero,
      QuadraticForm.zmod2Fin2Basis_inr_zero, QuadraticForm.zmod2HyperbolicForm_apply,
      QuadraticForm.zmod2HyperbolicForm_apply]
    decide
  have hΔ1 : arfScalar QuadraticForm.zmod2AnisotropicForm
      (fun i ↦ QuadraticForm.zmod2Fin2Basis (.inl i))
      (fun i ↦ QuadraticForm.zmod2Fin2Basis (.inr i)) = 1 := by
    rw [arfScalar_one, QuadraticForm.zmod2Fin2Basis_inl_zero,
      QuadraticForm.zmod2Fin2Basis_inr_zero]
    decide
  refine ⟨hHyp.2.2.1, hAniso.2.2.1,
    QuadraticForm.arfInvariant_zmod2HyperbolicForm,
    QuadraticForm.arfInvariant_zmod2AnisotropicForm_ne_zero, ?_, ?_⟩
  · rw [← hΔ0]; exact hHyp.2.1
  · rw [← hΔ1]; exact hAniso.2.1

/-- Concrete characteristic-`0` witness over `ℚ` on the binary hyperbolic plane
`TauCeti.splitEvenForm ℚ 1`, verifying `evenCenter_discriminant_arf_bridge` in characteristic
`≠ 2`: its Arf scalar vanishes (`Δ = 0`), its signed discriminant `1 - 4Δ = 1` is a square, its
even center has dimension `2`, is isomorphic to `AdjoinRoot (X ^ 2 - C 1)`, and is not a field. -/
theorem witness_rat_evenCenter_discriminant :
    let Q := TauCeti.splitEvenForm ℚ 1
    Module.finrank ℚ (Subalgebra.center ℚ (even Q)) = 2 ∧
      Nonempty (AdjoinRoot (X ^ 2 - C (1 : ℚ)) ≃ₐ[ℚ] Subalgebra.center ℚ (even Q)) ∧
      ¬ IsField (Subalgebra.center ℚ (even Q)) := by
  let Q := TauCeti.splitEvenForm ℚ 1
  let e₀ : TauCeti.SplitEvenSpace ℚ 1 := (0, Pi.single 0 1)
  let f₀ : TauCeti.SplitEvenSpace ℚ 1 := (LinearMap.proj 0, 0)
  let b : Module.Basis (Fin 1 ⊕ Fin 1) ℚ (TauCeti.SplitEvenSpace ℚ 1) :=
    Module.Basis.ofEquivFun
      { toFun := fun v ↦ Sum.elim (fun _ ↦ v.2 0) (fun _ ↦ v.1 (Pi.single 0 1))
        invFun := fun g ↦ (g (.inr 0) • LinearMap.proj 0, g (.inl 0) • Pi.single 0 1)
        left_inv := fun v ↦ by
          ext i
          · simp [Fin.eq_zero i]
          · simp [Fin.eq_zero i]
        right_inv := fun g ↦ by
          funext s; rcases s with i | i <;> simp [Fin.eq_zero i]
        map_add' := fun u v ↦ by
          funext s; rcases s with i | i <;> simp
        map_smul' := fun c v ↦ by
          funext s; rcases s with i | i <;> simp }
  have hb_inl : b (.inl 0) = e₀ := by
    apply b.repr.injective
    ext s; rcases s with i | i <;> simp [b, e₀, Fin.eq_zero i]
  have hb_inr : b (.inr 0) = f₀ := by
    apply b.repr.injective
    ext s; rcases s with i | i <;> simp [b, f₀, Fin.eq_zero i]
  have hb : Q.IsSymplecticPolarFrame (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i)) := by
    refine ⟨fun i j ↦ ?_, fun i j hij ↦ False.elim (hij (Subsingleton.elim i j)),
      fun i j hij ↦ False.elim (hij (Subsingleton.elim i j))⟩
    dsimp only
    rw [Fin.eq_zero i, Fin.eq_zero j, hb_inl, hb_inr]
    simp [Q, e₀, f₀]
  have hbridge := evenCenter_discriminant_arf_bridge (TauCeti.nondegenerate_splitEvenForm ℚ 1)
    Nat.one_pos b hb
  have hΔ : arfScalar Q (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i)) = 0 := by
    rw [arfScalar_one, hb_inl, hb_inr]
    simp [Q, e₀, f₀]
  have hne2 : (2 : ℚ) ≠ 0 := by norm_num
  have hchar := hbridge.2.2.2.2.1 hne2
  rw [hΔ, mul_zero, sub_zero] at hchar
  exact ⟨hbridge.2.2.1, hchar.1, fun hf ↦ (hchar.2.mp hf) ⟨1, by ring⟩⟩

end NonVacuityWitnesses

end LinearAlgebra.CliffordInterop
