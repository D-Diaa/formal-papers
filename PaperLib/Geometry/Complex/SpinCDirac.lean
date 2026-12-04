/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.CliffordAlgebra.BaseChange
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
public import TauCeti.LinearAlgebra.CliffordAlgebra.Bivector.Basic
public import TauCeti.RepresentationTheory.Spin.Polarization.Fock.Basic
public import TauCeti.RepresentationTheory.Spin.Polarization.Fock.Kahler

import TauCeti.Geometry.Symplectic.Complex.OrthonormalBasis
import TauCeti.Geometry.Symplectic.Complex.QuadraticForm
import TauCeti.LinearAlgebra.CliffordAlgebra.OrthonormalBasis
import TauCeti.LinearAlgebra.Eigenspace.Separation

/-!
# Canonical Spin-c Spinor Decomposition on Hermitian Spaces

Pointwise linear-algebraic foundation for canonical and anti-canonical spin-$c$ spinors on
Hermitian vector spaces of arbitrary complex dimension `k`, extending the Fock-space Clifford
module `TauCeti.AlmostComplexStructure.realFockAction`.

## Main declarations

* `ComplexGeometry.kahlerCliffordElement`: the Clifford algebra element
  `ω_Cl = (1/2) ∑_j c(e_j) c(J e_j)` representing Clifford multiplication by the Kähler form
  `ω` in an orthonormal basis `(e_j)` of a `2k`-dimensional real inner product space `(V, J)`.
* `ComplexGeometry.kahlerCliffordElement_eq_of_orthonormalBasis`: basis-independence of
  `kahlerCliffordElement` across any two orthonormal bases of `V`.
* `ComplexGeometry.kahlerCliffordElement_lie_ι`: commutator relation
  `⁅ω_Cl, ι v⁆ = 2 ι(J v)`.
* `ComplexGeometry.realFockAction_kahlerCliffordElement_of_mem_exteriorPower`:
  `ω_Cl` acts on `⋀^q W` by the eigenvalue `i (2q - k)`, and under the opposite sign convention
  `-ω_Cl` (`realFockAction_neg_kahlerCliffordElement_of_mem_exteriorPower`) by `i (k - 2q)`,
  yielding `+i k` on `⋀^0 W` (`S_0`) and `-i k` on `⋀^k W` (`S_k`).
* `ComplexGeometry.eigenspace_realFockAction_kahlerCliffordElement` and
  `ComplexGeometry.eigenspace_realFockAction_neg_kahlerCliffordElement`: exact characterization
  of the `i (2q - k)`- and `i (k - 2q)`-eigenspaces on `⋀^• W` as `⋀^q W`, specialized to the
  extreme eigenlines `S_0` (`eigenspace_neg_kahlerCliffordElement_zero`) and `S_k`
  (`eigenspace_neg_kahlerCliffordElement_top`).
* `ComplexGeometry.eigenspace_tensor_neg_kahlerCliffordElement`: for any complex vector space `L`,
  the `i (k - 2q)`-eigenspace of `-ω_Cl ⊗ id_L` on `(⋀^• W) ⊗_ℂ L` equals the image of
  `(⋀^q W) ⊗_ℂ L`.
* `ComplexGeometry.hermitianSpinorDecomp_dimFour`: concrete 4-dimensional (`k = 2`) specialization
  showing `⋀^0 W` (`+2i`), `⋀^1 W` (`0`), and `⋀^2 W` (`-2i`) as the eigenspaces of `-ω_Cl`.
-/

public section
noncomputable section

namespace ComplexGeometry

open CliffordAlgebra Module TauCeti TauCeti.AlmostComplexStructure
open scoped RealInnerProductSpace TensorProduct

section KahlerClifford

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {Q : QuadraticForm ℝ V}
  (J : AlmostComplexStructure V) (hQJ : ∀ v, Q (J v) = Q v) (hQ : ∀ v, Q v = -‖v‖ ^ 2)

/-- The Clifford algebra element `(1 / 2) • ∑ k, ι Q (b k) * ι Q (J (b k))` representing the
Clifford action of the Kähler 2-form `ω` of an orthogonal complex structure `J` on `(V, Q)` with
respect to an orthonormal basis `b`. -/
def kahlerCliffordElement {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ V) :
    CliffordAlgebra Q :=
  (2 : ℝ)⁻¹ • ∑ k : κ, CliffordAlgebra.ι Q (b k) * CliffordAlgebra.ι Q (J (b k))

/-- Definitional formula for `kahlerCliffordElement`. -/
theorem kahlerCliffordElement_def {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ V) :
    kahlerCliffordElement J (Q := Q) b =
      (2 : ℝ)⁻¹ • ∑ k : κ, CliffordAlgebra.ι Q (b k) * CliffordAlgebra.ι Q (J (b k)) := by
  rfl

/-- The Clifford Kähler element `kahlerCliffordElement` is independent of the choice of
orthonormal basis of `V`. -/
theorem kahlerCliffordElement_eq_of_orthonormalBasis
    {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    (b₁ : OrthonormalBasis κ₁ ℝ V) (b₂ : OrthonormalBasis κ₂ ℝ V) :
    kahlerCliffordElement J (Q := Q) b₁ = kahlerCliffordElement J (Q := Q) b₂ := by
  classical
  simp only [kahlerCliffordElement_def]
  congr 1
  have h1 : ∀ k : κ₁, CliffordAlgebra.ι Q (b₁ k) * CliffordAlgebra.ι Q (J (b₁ k)) =
      ∑ m : κ₂, ∑ l : κ₂, (⟪b₂ m, b₁ k⟫ * ⟪b₂ l, b₁ k⟫) •
        (CliffordAlgebra.ι Q (b₂ m) * CliffordAlgebra.ι Q (J (b₂ l))) := by
    intro k
    have hexp : b₁ k = ∑ m : κ₂, ⟪b₂ m, b₁ k⟫ • b₂ m := (b₂.sum_repr' (b₁ k)).symm
    have hJexp : J (b₁ k) = ∑ l : κ₂, ⟪b₂ l, b₁ k⟫ • J (b₂ l) := by
      conv_lhs => rw [hexp]
      simp [map_sum, map_smul]
    calc
      CliffordAlgebra.ι Q (b₁ k) * CliffordAlgebra.ι Q (J (b₁ k))
          = CliffordAlgebra.ι Q (∑ m : κ₂, ⟪b₂ m, b₁ k⟫ • b₂ m) *
              CliffordAlgebra.ι Q (∑ l : κ₂, ⟪b₂ l, b₁ k⟫ • J (b₂ l)) := by
        rw [← hexp, ← hJexp]
      _ = ∑ m : κ₂, ∑ l : κ₂, (⟪b₂ m, b₁ k⟫ * ⟪b₂ l, b₁ k⟫) •
            (CliffordAlgebra.ι Q (b₂ m) * CliffordAlgebra.ι Q (J (b₂ l))) := by
        simp only [map_sum, map_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
          mul_smul_comm, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        rw [mul_comm]
  simp_rw [h1]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext m
    rw [Finset.sum_comm]
  have horth : ∀ m l : κ₂,
      ∑ k : κ₁, ⟪b₂ m, b₁ k⟫ * ⟪b₂ l, b₁ k⟫ = if m = l then 1 else 0 := by
    intro m l
    have hsum := b₁.sum_inner_mul_inner (b₂ m) (b₂ l)
    have hrewrite :
        ∑ k : κ₁, ⟪b₂ m, b₁ k⟫ * ⟪b₂ l, b₁ k⟫ = ∑ k : κ₁, ⟪b₂ m, b₁ k⟫ * ⟪b₁ k, b₂ l⟫ := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [real_inner_comm (b₂ l) (b₁ k)]
    rw [hrewrite, hsum]
    by_cases hml : m = l
    · subst hml; simp [b₂.orthonormal.1]
    · simp [hml, b₂.orthonormal.2 hml]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  calc
    ∑ l : κ₂, ∑ k : κ₁, (⟪b₂ m, b₁ k⟫ * ⟪b₂ l, b₁ k⟫) •
        (CliffordAlgebra.ι Q (b₂ m) * CliffordAlgebra.ι Q (J (b₂ l)))
        = ∑ l : κ₂, (∑ k : κ₁, ⟪b₂ m, b₁ k⟫ * ⟪b₂ l, b₁ k⟫) •
            (CliffordAlgebra.ι Q (b₂ m) * CliffordAlgebra.ι Q (J (b₂ l))) := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.sum_smul]
    _ = ∑ l : κ₂, (if m = l then (1 : ℝ) else 0) •
          (CliffordAlgebra.ι Q (b₂ m) * CliffordAlgebra.ι Q (J (b₂ l))) := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [horth m l]
    _ = CliffordAlgebra.ι Q (b₂ m) * CliffordAlgebra.ι Q (J (b₂ m)) := by
      simp

include hQJ hQ in
/-- Commutator relation `⁅ω_Cl, ι v⁆ = 2 ι(J v)` for the Clifford Kähler element. -/
theorem kahlerCliffordElement_lie_ι {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ V) (v : V) :
    ⁅kahlerCliffordElement J (Q := Q) b, CliffordAlgebra.ι Q v⁆ =
      CliffordAlgebra.ι Q ((2 : ℝ) • J v) := by
  rw [kahlerCliffordElement_def, Ring.lie_def, smul_mul_assoc, mul_smul_comm, ← smul_sub,
    ← Ring.lie_def, J.sum_ι_mul_ι_lie_ι hQJ hQ b v, ← map_smul, smul_smul]
  norm_num

section FockDecomposition

variable [FiniteDimensional ℝ V] (hQnd : Q.Nondegenerate)

include hQJ hQ in
/-- **Eigenvalue of the Kähler form on `⋀^q W`**. On a Hermitian space `V` of complex dimension
`k` (real dimension `2k`), the Clifford Kähler element `ω_Cl` acts on the degree-`q` Fock spinor
subspace `⋀^q W` by the scalar `i (2q - k)`. -/
theorem realFockAction_kahlerCliffordElement_of_mem_exteriorPower
    {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ V)
    {k q : ℕ} (hdim : Module.finrank ℝ V = 2 * k)
    {s : ExteriorAlgebra ℂ (J.spinPolarizationData hQJ hQnd).W}
    (hs : s ∈ ⋀[ℂ]^q (J.spinPolarizationData hQJ hQnd).W) :
    J.realFockAction hQJ hQnd (kahlerCliffordElement J (Q := Q) b) s =
      (Complex.I * (2 * (q : ℂ) - k)) • s := by
  rw [kahlerCliffordElement_def, map_smul, LinearMap.smul_apply,
    J.realFockAction_sum_ι_mul_ι_of_mem_exteriorPower hQJ hQ b hQnd hs, hdim,
    ← Complex.coe_smul, smul_smul]
  congr 1
  push_cast
  ring

include hQJ hQ in
/-- With the opposite sign convention `(-ω_Cl)` (as in Friedrich §3.4), the Kähler form acts on
`⋀^q W` by `i (k - 2q)`: `+i k` on `⋀^0 W` (`S_0`) and `-i k` on `⋀^k W` (`S_k`). -/
theorem realFockAction_neg_kahlerCliffordElement_of_mem_exteriorPower
    {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ V)
    {k q : ℕ} (hdim : Module.finrank ℝ V = 2 * k)
    {s : ExteriorAlgebra ℂ (J.spinPolarizationData hQJ hQnd).W}
    (hs : s ∈ ⋀[ℂ]^q (J.spinPolarizationData hQJ hQnd).W) :
    J.realFockAction hQJ hQnd (-kahlerCliffordElement J (Q := Q) b) s =
      (Complex.I * ((k : ℂ) - 2 * q)) • s := by
  rw [map_neg, LinearMap.neg_apply,
    realFockAction_kahlerCliffordElement_of_mem_exteriorPower J hQJ hQ hQnd b hdim hs,
    ← neg_smul]
  congr 1
  ring

include hQJ hQ in
/-- **Hermitian spinor eigenspace decomposition** (Friedrich, *Dirac Operators in Riemannian
Geometry*, §3.4): the `i (2q - k)`-eigenspace of `ω_Cl` on the canonical Fock spinor space `⋀^• W`
is precisely `⋀^q W`. -/
theorem eigenspace_realFockAction_kahlerCliffordElement
    {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ V)
    {k : ℕ} (hdim : Module.finrank ℝ V = 2 * k) (q : ℕ) :
    Module.End.eigenspace (J.realFockAction hQJ hQnd (kahlerCliffordElement J (Q := Q) b))
        (Complex.I * (2 * (q : ℂ) - k)) =
      ⋀[ℂ]^q (J.spinPolarizationData hQJ hQnd).W := by
  refine Module.End.genEigenspace_eq_of_iSup_eq_top _ (W := fun r : ℕ ↦ ⋀[ℂ]^r _)
    (g := fun r : ℕ ↦ Complex.I * (2 * (r : ℂ) - k)) (n := 1)
    (fun r _ hs ↦ Module.End.mem_eigenspace_iff.2
      (realFockAction_kahlerCliffordElement_of_mem_exteriorPower J hQJ hQ hQnd b hdim hs))
    (DirectSum.Decomposition.isInternal _).submodule_iSup_eq_top
    (fun r r' h ↦ ?_) q
  have h1 : 2 * (r : ℂ) - (k : ℂ) = 2 * (r' : ℂ) - (k : ℂ) :=
    mul_left_cancel₀ Complex.I_ne_zero h
  have h2 : (r : ℂ) = (r' : ℂ) := by
    apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
    linear_combination h1
  exact Nat.cast_injective h2

include hQJ hQ in
/-- Under the Friedrich sign convention `-ω_Cl`, the `i (k - 2q)`-eigenspace on `⋀^• W` is
precisely `⋀^q W`. -/
theorem eigenspace_realFockAction_neg_kahlerCliffordElement
    {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ V)
    {k : ℕ} (hdim : Module.finrank ℝ V = 2 * k) (q : ℕ) :
    Module.End.eigenspace (J.realFockAction hQJ hQnd (-kahlerCliffordElement J (Q := Q) b))
        (Complex.I * ((k : ℂ) - 2 * q)) =
      ⋀[ℂ]^q (J.spinPolarizationData hQJ hQnd).W := by
  refine Module.End.genEigenspace_eq_of_iSup_eq_top _ (W := fun r : ℕ ↦ ⋀[ℂ]^r _)
    (g := fun r : ℕ ↦ Complex.I * ((k : ℂ) - 2 * r)) (n := 1)
    (fun r _ hs ↦ Module.End.mem_eigenspace_iff.2
      (realFockAction_neg_kahlerCliffordElement_of_mem_exteriorPower J hQJ hQ hQnd b hdim hs))
    (DirectSum.Decomposition.isInternal _).submodule_iSup_eq_top
    (fun r r' h ↦ ?_) q
  have h1 : (k : ℂ) - 2 * (r : ℂ) = (k : ℂ) - 2 * (r' : ℂ) :=
    mul_left_cancel₀ Complex.I_ne_zero h
  have h2 : (r : ℂ) = (r' : ℂ) := by
    apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
    linear_combination -h1
  exact Nat.cast_injective h2

include hQJ hQ in
/-- The `+i k`-eigenspace `S_0` of `-ω_Cl` on the canonical spinor module is `⋀^0 W`. -/
theorem eigenspace_neg_kahlerCliffordElement_zero
    {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ V)
    {k : ℕ} (hdim : Module.finrank ℝ V = 2 * k) :
    Module.End.eigenspace (J.realFockAction hQJ hQnd (-kahlerCliffordElement J (Q := Q) b))
        (Complex.I * (k : ℂ)) =
      ⋀[ℂ]^0 (J.spinPolarizationData hQJ hQnd).W := by
  have h := eigenspace_realFockAction_neg_kahlerCliffordElement J hQJ hQ hQnd b hdim 0
  simpa using h

include hQJ hQ in
/-- The `-i k`-eigenspace `S_k` of `-ω_Cl` on the canonical spinor module is `⋀^k W`. -/
theorem eigenspace_neg_kahlerCliffordElement_top
    {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ V)
    {k : ℕ} (hdim : Module.finrank ℝ V = 2 * k) :
    Module.End.eigenspace (J.realFockAction hQJ hQnd (-kahlerCliffordElement J (Q := Q) b))
        (-(Complex.I * (k : ℂ))) =
      ⋀[ℂ]^k (J.spinPolarizationData hQJ hQnd).W := by
  have h := eigenspace_realFockAction_neg_kahlerCliffordElement J hQJ hQ hQnd b hdim k
  have hval : Complex.I * ((k : ℂ) - 2 * (k : ℂ)) = -(Complex.I * (k : ℂ)) := by ring
  rwa [hval] at h

include hQJ hQ in
/-- For an arbitrary spin-$c$ twist `S = (⋀^• W) ⊗_ℂ L` by a complex line `L`, the Clifford
action `c(a) ⊗ id_L` of `-ω_Cl` acts on the `q`-th summand `⋀^q W ⊗ L` by `i (k - 2q)`. -/
theorem tensor_neg_kahlerCliffordElement_tmul
    {L : Type*} [AddCommGroup L] [Module ℂ L]
    {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ V)
    {k q : ℕ} (hdim : Module.finrank ℝ V = 2 * k)
    {s : ExteriorAlgebra ℂ (J.spinPolarizationData hQJ hQnd).W}
    (hs : s ∈ ⋀[ℂ]^q (J.spinPolarizationData hQJ hQnd).W) (v : L) :
    LinearMap.rTensor L (J.realFockAction hQJ hQnd (-kahlerCliffordElement J (Q := Q) b))
        (s ⊗ₜ[ℂ] v) =
      (Complex.I * ((k : ℂ) - 2 * q)) • (s ⊗ₜ[ℂ] v) := by
  rw [LinearMap.rTensor_tmul,
    realFockAction_neg_kahlerCliffordElement_of_mem_exteriorPower J hQJ hQ hQnd b hdim hs,
    TensorProduct.smul_tmul']

include hQJ hQ in
/-- The `i (k - 2q)`-eigenspace of `-ω_Cl ⊗ id_L` on any twisted spinor module
`(⋀^• W) ⊗_ℂ L` equals the image of `(⋀^q W) ⊗_ℂ L`. -/
theorem eigenspace_tensor_neg_kahlerCliffordElement
    {L : Type*} [AddCommGroup L] [Module ℂ L]
    {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ V)
    {k : ℕ} (hdim : Module.finrank ℝ V = 2 * k) (q : ℕ) :
    Module.End.eigenspace
        (LinearMap.rTensor L (J.realFockAction hQJ hQnd (-kahlerCliffordElement J (Q := Q) b)))
        (Complex.I * ((k : ℂ) - 2 * q)) =
      LinearMap.range
        (LinearMap.rTensor L (⋀[ℂ]^q (J.spinPolarizationData hQJ hQnd).W).subtype) := by
  set W := (J.spinPolarizationData hQJ hQnd).W
  set T := LinearMap.rTensor L (J.realFockAction hQJ hQnd (-kahlerCliffordElement J (Q := Q) b))
  have hsub : ∀ r : ℕ,
      LinearMap.range (LinearMap.rTensor L (⋀[ℂ]^r W).subtype) ≤
        Module.End.eigenspace T (Complex.I * ((k : ℂ) - 2 * r)) := by
    intro r z hz
    rcases hz with ⟨x, rfl⟩
    rw [Module.End.mem_eigenspace_iff]
    induction x using TensorProduct.inductionOn with
    | tmul s v =>
      simp only [LinearMap.rTensor_tmul, Submodule.coe_subtype]
      exact tensor_neg_kahlerCliffordElement_tmul J hQJ hQ hQnd b hdim s.2 v
    | add x y hx hy =>
      simp only [map_add, smul_add] at hx hy ⊢
      rw [hx, hy]
  have hiSup : ⨆ r : ℕ, LinearMap.range (LinearMap.rTensor L (⋀[ℂ]^r W).subtype) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => exact add_mem (hx trivial) (hy trivial)
    | tmul s v =>
      have hs_top : s ∈ ⨆ r : ℕ, (⋀[ℂ]^r W : Submodule ℂ (ExteriorAlgebra ℂ W)) := by
        rw [(DirectSum.Decomposition.isInternal (fun r : ℕ ↦ ⋀[ℂ]^r W)).submodule_iSup_eq_top]
        trivial
      have hmem : ∀ s' ∈ ⨆ r : ℕ, (⋀[ℂ]^r W : Submodule ℂ (ExteriorAlgebra ℂ W)),
          s' ⊗ₜ[ℂ] v ∈ ⨆ r : ℕ, LinearMap.range (LinearMap.rTensor L (⋀[ℂ]^r W).subtype) := by
        intro s' hs'
        induction hs' using Submodule.iSup_induction' with
        | mem r y hy =>
          exact Submodule.mem_iSup_of_mem r ⟨⟨y, hy⟩ ⊗ₜ[ℂ] v, rfl⟩
        | zero => simp
        | add y z _ _ hy hz =>
          rw [TensorProduct.add_tmul]
          exact add_mem hy hz
      exact hmem s hs_top
  refine Module.End.genEigenspace_eq_of_iSup_eq_top T
    (W := fun r : ℕ ↦ LinearMap.range (LinearMap.rTensor L (⋀[ℂ]^r W).subtype))
    (g := fun r : ℕ ↦ Complex.I * ((k : ℂ) - 2 * r)) (n := 1)
    (fun r x hx ↦ hsub r hx) hiSup (fun r r' h ↦ ?_) q
  have h1 : (k : ℂ) - 2 * (r : ℂ) = (k : ℂ) - 2 * (r' : ℂ) :=
    mul_left_cancel₀ Complex.I_ne_zero h
  have h2 : (r : ℂ) = (r' : ℂ) := by
    apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
    linear_combination -h1
  exact Nat.cast_injective h2

include hQJ hQ in
/-- In complex dimension `k = 2` (real dimension `4`), the Kähler Clifford element `-ω_Cl` acts on
`⋀^0 W` by `+2i`, on `⋀^1 W` (the negative spinors `W^-`) by `0`, and on `⋀^2 W` by `-2i`,
splitting the positive spinors `W^+ = ⋀^0 W ⊕ ⋀^2 W` into the `±2i`-eigenlines. -/
theorem hermitianSpinorDecomp_dimFour
    {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ V)
    (hdim : Module.finrank ℝ V = 4) :
    Module.End.eigenspace (J.realFockAction hQJ hQnd (-kahlerCliffordElement J (Q := Q) b))
        (2 * Complex.I) = ⋀[ℂ]^0 (J.spinPolarizationData hQJ hQnd).W ∧
    Module.End.eigenspace (J.realFockAction hQJ hQnd (-kahlerCliffordElement J (Q := Q) b))
        0 = ⋀[ℂ]^1 (J.spinPolarizationData hQJ hQnd).W ∧
    Module.End.eigenspace (J.realFockAction hQJ hQnd (-kahlerCliffordElement J (Q := Q) b))
        (-(2 * Complex.I)) = ⋀[ℂ]^2 (J.spinPolarizationData hQJ hQnd).W := by
  have hdim' : Module.finrank ℝ V = 2 * 2 := hdim
  refine ⟨?_, ?_, ?_⟩
  · have h := eigenspace_realFockAction_neg_kahlerCliffordElement J hQJ hQ hQnd b hdim' 0
    convert h using 2; push_cast; ring
  · have h := eigenspace_realFockAction_neg_kahlerCliffordElement J hQJ hQ hQnd b hdim' 1
    convert h using 2; push_cast; ring
  · have h := eigenspace_realFockAction_neg_kahlerCliffordElement J hQJ hQ hQnd b hdim' 2
    convert h using 2; push_cast; ring

end FockDecomposition

end KahlerClifford

end ComplexGeometry
