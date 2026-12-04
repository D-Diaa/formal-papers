module

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import PaperLib.LinearAlgebra.QuantumInformation.LocalOperator

import Mathlib.Data.Finset.Sort
import PaperLib.LinearAlgebra.QuantumInformation.Basic
import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup

/-!
# Two-Register Tensor Products and Multi-Qubit Operator Locality

This module develops two-register tensor product states and operators
(`PaperLib.Quantum.tensorState`, `PaperLib.Quantum.tensorOp`), subset supports
(`PaperLib.Quantum.ActsOn`), `k`-locality (`PaperLib.Quantum.IsLocalOp`,
`PaperLib.Quantum.IsLocalUnitary`), and Hamming-distance matrix-element orthogonality on
`Cslib.Quantum.Qubits n` under standard Lean axioms.

## Main definitions

* `PaperLib.Quantum.splitLeft`, `PaperLib.Quantum.splitRight`, `PaperLib.Quantum.appendBits`:
  two-register bitstring splitting and concatenation.
* `PaperLib.Quantum.tensorState`, `PaperLib.Quantum.tensorOp`: two-register tensor product states
  and operators on `Qubits (n + m)`.
* `PaperLib.Quantum.ActsOn`, `PaperLib.Quantum.IsLocalOp`, `PaperLib.Quantum.IsLocalUnitary`:
  subset support, `k`-locality, and `k`-local unitaries.

## Main results

* `PaperLib.Quantum.tensorOp_isPositive`, `PaperLib.Quantum.tensorOp_ge_smul_of_isPositive`:
  Loewner positivity and lower bounds for two-register tensor products.
* `PaperLib.Quantum.actsOn_commute_of_disjoint`: operators on disjoint qubit subsets commute.
* `PaperLib.Quantum.inner_ket_eq_zero_of_isLocalOp_of_hamming_gt`: Hamming-distance matrix-element
  orthogonality for `k`-local operators.

## References

* M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information*, Cambridge
  University Press, 2010, ISBN 978-1-107-00217-3.
* J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018,
  ISBN 978-1-107-18056-7.
-/

public section

open Cslib.Quantum
open PaperLib.QuantumInformation
open QuantumInformation (expectationValue expectationValue_apply expectationValue_zero
  expectationValue_zero_right expectationValue_id expectationValue_add expectationValue_sub
  expectationValue_real_smul expectationValue_ofReal_smul_id
  coe_expectationValue_of_isSymmetric bitFlip bitFlip_eval bitFlip_same bitFlip_ne
  bitFlip_bitFlip bitFlipEquiv diagBasisOp diagBasisOp_apply diagBasisOp_ket diagBasisOp_comp
  isSymmetric_diagBasisOp pauliXOp pauliXOp_apply pauliXOp_ket pauliXOp_apply_pauliXOp
  isSymmetric_pauliXOp norm_pauliXOp pauliZOp pauliZOp_apply isSymmetric_pauliZOp
  norm_pauliZOp)
open scoped InnerProductSpace

namespace PaperLib.Quantum

private noncomputable def fiberEquiv {n k : ℕ} (ι : Fin k ↪ Fin n) :
    (Fin n → Bool) ≃ ((Fin k → Bool) × ({r : Fin n // r ∉ Finset.univ.image ι} → Bool)) where
  toFun x := (x ∘ ι, fun r ↦ x r.1)
  invFun p := patchBits ι (fun r ↦ if hr : r ∈ Finset.univ.image ι then false else p.2 ⟨r, hr⟩) p.1
  left_inv x := by
    ext r
    dsimp only
    by_cases hr : r ∈ Set.range ι
    · obtain ⟨j, rfl⟩ := hr
      simp
    · have hr' : r ∉ Finset.univ.image ι := by simpa [Finset.mem_image] using hr
      rw [patchBits_apply_of_notMem_range ι _ _ hr]
      simp only [hr', ↓reduceDIte]
  right_inv := fun ⟨y, w⟩ ↦ by
    ext j
    · dsimp only
      simp
    · dsimp only
      have hj : j.1 ∉ Set.range ι := fun ⟨i, hi⟩ ↦
        j.2 (hi ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
      rw [patchBits_apply_of_notMem_range ι _ y hj]
      simp only [j.2, ↓reduceDIte]

private lemma fiberEquiv_symm_fst {n k : ℕ} (ι : Fin k ↪ Fin n) (y : Fin k → Bool)
    (w : {r : Fin n // r ∉ Finset.univ.image ι} → Bool) :
    (fiberEquiv ι).symm (y, w) ∘ ι = y := by
  change ((fiberEquiv ι) ((fiberEquiv ι).symm (y, w))).1 = y
  simp

private lemma fiberEquiv_symm_patchBits {n k : ℕ} (ι : Fin k ↪ Fin n)
    (y z : Fin k → Bool) (w : {r : Fin n // r ∉ Finset.univ.image ι} → Bool) :
    patchBits ι ((fiberEquiv ι).symm (y, w)) z = (fiberEquiv ι).symm (z, w) := by
  simp [fiberEquiv]

private lemma inner_ket_left_cslib {k : ℕ} (x : Fin k → Bool) (v : Qubits k) :
    ⟪ket x, v⟫_ℂ = v.ofLp x :=
  QuantumInformation.inner_ket_left x v

private lemma ket_sum_repr {k : ℕ} (v : Qubits k) :
    ∑ y : Fin k → Bool, ⟪ket y, v⟫_ℂ • ket y = v := by
  ext z
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, ket_apply, inner_ket_left_cslib,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma apply_ofLp_eq_sum_ket {k : ℕ} (L : Qubits k →ₗ[ℂ] Qubits k)
    (v : Qubits k) (y : Fin k → Bool) :
    (L v).ofLp y = ∑ z : Fin k → Bool, ⟪ket y, L (ket z)⟫_ℂ * v.ofLp z := by
  rw [← inner_ket_left_cslib]
  conv_lhs => rw [← ket_sum_repr v]
  simp [map_sum, map_smul, inner_sum, inner_smul_right, inner_ket_left_cslib, mul_comm]

section TensorOp

/-- Left `n`-qubit bitstring prefix of an `(n + m)`-qubit bitstring. -/
def splitLeft {n m : ℕ} (z : Fin (n + m) → Bool) : Fin n → Bool := z ∘ Fin.castAdd m

/-- Right `m`-qubit bitstring suffix of an `(n + m)`-qubit bitstring. -/
def splitRight {n m : ℕ} (z : Fin (n + m) → Bool) : Fin m → Bool := z ∘ Fin.natAdd n

/-- Concatenate an `n`-qubit bitstring and an `m`-qubit bitstring via `Fin.addCases`. -/
def appendBits {n m : ℕ} (x : Fin n → Bool) (y : Fin m → Bool) : Fin (n + m) → Bool :=
  Fin.addCases x y

/-- Coordinate evaluation of `splitLeft`. -/
@[simp]
theorem splitLeft_apply {n m : ℕ} (z : Fin (n + m) → Bool) (i : Fin n) :
    splitLeft z i = z (Fin.castAdd m i) := by
  unfold splitLeft
  rfl

/-- Coordinate evaluation of `splitRight`. -/
@[simp]
theorem splitRight_apply {n m : ℕ} (z : Fin (n + m) → Bool) (j : Fin m) :
    splitRight z j = z (Fin.natAdd n j) := by
  unfold splitRight
  rfl

/-- Left coordinate evaluation of `appendBits`. -/
@[simp]
theorem appendBits_castAdd {n m : ℕ} (x : Fin n → Bool) (y : Fin m → Bool)
    (i : Fin n) : appendBits x y (Fin.castAdd m i) = x i :=
  Fin.addCases_left i

/-- Right coordinate evaluation of `appendBits`. -/
@[simp]
theorem appendBits_natAdd {n m : ℕ} (x : Fin n → Bool) (y : Fin m → Bool)
    (j : Fin m) : appendBits x y (Fin.natAdd n j) = y j :=
  Fin.addCases_right j

/-- `splitLeft` recovers the left bitstring from `appendBits x y`. -/
@[simp]
theorem splitLeft_appendBits {n m : ℕ} (x : Fin n → Bool) (y : Fin m → Bool) :
    splitLeft (appendBits x y) = x := by
  ext
  simp

/-- `splitRight` recovers the right bitstring from `appendBits x y`. -/
@[simp]
theorem splitRight_appendBits {n m : ℕ} (x : Fin n → Bool) (y : Fin m → Bool) :
    splitRight (appendBits x y) = y := by
  ext
  simp

/-- Concatenating `splitLeft z` and `splitRight z` reconstructs `z`. -/
@[simp]
theorem appendBits_splitLeft_splitRight {n m : ℕ} (z : Fin (n + m) → Bool) :
    appendBits (splitLeft z) (splitRight z) = z :=
  funext (Fin.addCases_castAdd_natAdd z)

private def splitBitsEquiv (n m : ℕ) :
    (Fin (n + m) → Bool) ≃ ((Fin n → Bool) × (Fin m → Bool)) where
  toFun z := (splitLeft z, splitRight z)
  invFun p := appendBits p.1 p.2
  left_inv := appendBits_splitLeft_splitRight
  right_inv := fun ⟨x, y⟩ ↦ Prod.ext (splitLeft_appendBits x y) (splitRight_appendBits x y)

private lemma disjoint_castAddEmb_natAddEmb (n m : ℕ) :
    Disjoint (Finset.univ.image (Fin.castAddEmb m : Fin n ↪ Fin (n + m)))
      (Finset.univ.image (Fin.natAddEmb n : Fin m ↪ Fin (n + m))) := by
  rw [Finset.disjoint_left]
  intro r hr₁ hr₂
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr₁
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hr₂
  have hval := congrArg Fin.val hj
  simp only [Fin.castAddEmb_apply, Fin.val_castAdd, Fin.natAddEmb_apply, Fin.val_natAdd] at hval
  omega

private lemma patchBits_castAddEmb_eq_appendBits {n m : ℕ} (z : Fin (n + m) → Bool)
    (x : Fin n → Bool) : patchBits (Fin.castAddEmb m) z x = appendBits x (splitRight z) := by
  ext r
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) r
  · change patchBits (Fin.castAddEmb m) z x (Fin.castAddEmb m i) = _
    rw [patchBits_apply_emb, appendBits_castAdd]
  · have hnot : Fin.natAdd n j ∉ Set.range (Fin.castAddEmb m) := fun ⟨i, hi⟩ ↦ by
      have hval := congrArg Fin.val hi
      simp only [Fin.castAddEmb_apply, Fin.val_castAdd, Fin.val_natAdd] at hval
      omega
    rw [patchBits_apply_of_notMem_range _ _ _ hnot, appendBits_natAdd, splitRight_apply]

private lemma patchBits_natAddEmb_eq_appendBits {n m : ℕ} (z : Fin (n + m) → Bool)
    (y : Fin m → Bool) : patchBits (Fin.natAddEmb n) z y = appendBits (splitLeft z) y := by
  ext r
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) r
  · have hnot : Fin.castAdd m i ∉ Set.range (Fin.natAddEmb n) := fun ⟨j, hj⟩ ↦ by
      have hval := congrArg Fin.val hj
      simp only [Fin.natAddEmb_apply, Fin.val_natAdd, Fin.val_castAdd] at hval
      omega
    rw [patchBits_apply_of_notMem_range _ _ _ hnot, appendBits_castAdd, splitLeft_apply]
  · change patchBits (Fin.natAddEmb n) z y (Fin.natAddEmb n j) = _
    rw [patchBits_apply_emb, appendBits_natAdd]

/-- Tensor product of `ψ : Qubits n` and `φ : Qubits m` in `Qubits (n + m)`. -/
def tensorState {n m : ℕ} (ψ : Qubits n) (φ : Qubits m) : Qubits (n + m) :=
  WithLp.toLp 2 fun z ↦ ψ.ofLp (splitLeft z) * φ.ofLp (splitRight z)

/-- Coordinate evaluation of `tensorState ψ φ`. -/
@[simp]
theorem tensorState_apply {n m : ℕ} (ψ : Qubits n) (φ : Qubits m)
    (z : Fin (n + m) → Bool) :
    (tensorState ψ φ).ofLp z = ψ.ofLp (splitLeft z) * φ.ofLp (splitRight z) := by
  unfold tensorState
  rfl

/-- Tensor product of computational basis kets: `|x⟩ ⊗ |y⟩ = |appendBits x y⟩`. -/
@[simp]
theorem tensorState_ket {n m : ℕ} (x : Fin n → Bool) (y : Fin m → Bool) :
    tensorState (ket x) (ket y) = ket (appendBits x y) := by
  ext z
  simp only [tensorState_apply, ket_apply, mul_ite, mul_one, mul_zero]
  by_cases hx : splitLeft z = x
  · by_cases hy : splitRight z = y
    · simp [show z = appendBits x y by rw [← hx, ← hy, appendBits_splitLeft_splitRight]]
    · simp [hy, show z ≠ appendBits x y from fun h ↦ hy (by rw [h, splitRight_appendBits])]
  · simp [hx, show z ≠ appendBits x y from fun h ↦ hx (by rw [h, splitLeft_appendBits])]

/-- Right zero annihilation of `tensorState`. -/
@[simp]
theorem tensorState_zero_right {n m : ℕ} (ψ : Qubits n) :
    tensorState ψ (0 : Qubits m) = 0 := by
  ext
  simp

/-- Left zero annihilation of `tensorState`. -/
@[simp]
theorem tensorState_zero_left {n m : ℕ} (φ : Qubits m) :
    tensorState (0 : Qubits n) φ = 0 := by
  ext
  simp

/-- Left additivity of `tensorState`. -/
theorem tensorState_add_left {n m : ℕ} (ψ₁ ψ₂ : Qubits n) (φ : Qubits m) :
    tensorState (ψ₁ + ψ₂) φ = tensorState ψ₁ φ + tensorState ψ₂ φ := by
  ext
  simp [add_mul]

/-- Right additivity of `tensorState`. -/
theorem tensorState_add_right {n m : ℕ} (ψ : Qubits n) (φ₁ φ₂ : Qubits m) :
    tensorState ψ (φ₁ + φ₂) = tensorState ψ φ₁ + tensorState ψ φ₂ := by
  ext
  simp [mul_add]

/-- Left scalar linearity of `tensorState`. -/
theorem tensorState_smul_left {n m : ℕ} (c : ℂ) (ψ : Qubits n) (φ : Qubits m) :
    tensorState (c • ψ) φ = c • tensorState ψ φ := by
  ext
  simp [mul_assoc]

/-- Right scalar linearity of `tensorState`. -/
theorem tensorState_smul_right {n m : ℕ} (c : ℂ) (ψ : Qubits n) (φ : Qubits m) :
    tensorState ψ (c • φ) = c • tensorState ψ φ := by
  ext
  simp [mul_left_comm]

/-- Inner product multiplicativity for two-register tensor states. -/
theorem inner_tensorState {n m : ℕ} (ψ₁ ψ₂ : Qubits n) (φ₁ φ₂ : Qubits m) :
    ⟪tensorState ψ₁ φ₁, tensorState ψ₂ φ₂⟫_ℂ = ⟪ψ₁, ψ₂⟫_ℂ * ⟪φ₁, φ₂⟫_ℂ := by
  simp only [PiLp.inner_apply, tensorState_apply, RCLike.inner_apply, map_mul]
  rw [← (splitBitsEquiv n m).symm.sum_comp]
  simp only [Fintype.sum_prod_type, splitBitsEquiv, Equiv.coe_fn_symm_mk,
    splitLeft_appendBits, splitRight_appendBits, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Norm multiplicativity `‖ψ ⊗ φ‖ = ‖ψ‖ * ‖φ‖` for tensor states. -/
@[simp]
theorem norm_tensorState {n m : ℕ} (ψ : Qubits n) (φ : Qubits m) :
    ‖tensorState ψ φ‖ = ‖ψ‖ * ‖φ‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_tensorState, inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K]
  have hre : (((‖ψ‖ : ℂ) ^ 2 * (‖φ‖ : ℂ) ^ 2)).re = (‖ψ‖ * ‖φ‖) ^ 2 := by
    norm_cast
    ring
  change √(((‖ψ‖ : ℂ) ^ 2 * (‖φ‖ : ℂ) ^ 2).re) = ‖ψ‖ * ‖φ‖
  rw [hre, Real.sqrt_sq (mul_nonneg (norm_nonneg ψ) (norm_nonneg φ))]

/-- Tensor product `A ⊗ B` on `Qubits (n + m)` via canonical register lifts. -/
noncomputable def tensorOp {n m : ℕ} (A : Qubits n →ₗ[ℂ] Qubits n)
    (B : Qubits m →ₗ[ℂ] Qubits m) : Qubits (n + m) →ₗ[ℂ] Qubits (n + m) :=
  liftLocalOp (Fin.castAddEmb m) A ∘ₗ liftLocalOp (Fin.natAddEmb n) B

private lemma commute_lift_castAdd_natAdd {n m : ℕ}
    (A : Qubits n →ₗ[ℂ] Qubits n) (B : Qubits m →ₗ[ℂ] Qubits m) :
    Commute (liftLocalOp (Fin.castAddEmb m) A) (liftLocalOp (Fin.natAddEmb n) B) :=
  commute_liftLocalOp_of_disjoint (disjoint_castAddEmb_natAddEmb n m) A B

/-- Action of `tensorOp A B` on a product state: `(A ⊗ B)(ψ ⊗ φ) = (A ψ) ⊗ (B φ)`. -/
@[simp]
theorem tensorOp_tensorState {n m : ℕ} (A : Qubits n →ₗ[ℂ] Qubits n)
    (B : Qubits m →ₗ[ℂ] Qubits m) (ψ : Qubits n) (φ : Qubits m) :
    tensorOp A B (tensorState ψ φ) = tensorState (A ψ) (B φ) := by
  have hB : liftLocalOp (Fin.natAddEmb n) B (tensorState ψ φ) = tensorState ψ (B φ) := by
    ext z
    rw [liftLocalOp_apply]
    change (∑ y, ⟪ket (splitRight z), B (ket y)⟫_ℂ *
      (tensorState ψ φ).ofLp (patchBits (Fin.natAddEmb n) z y)) = _
    simp only [patchBits_natAddEmb_eq_appendBits, tensorState_apply, splitLeft_appendBits,
      splitRight_appendBits, apply_ofLp_eq_sum_ket B φ (splitRight z), Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hA : ∀ χ, liftLocalOp (Fin.castAddEmb m) A (tensorState ψ χ) = tensorState (A ψ) χ := by
    intro χ
    ext z
    rw [liftLocalOp_apply]
    change (∑ x, ⟪ket (splitLeft z), A (ket x)⟫_ℂ *
      (tensorState ψ χ).ofLp (patchBits (Fin.castAddEmb m) z x)) = _
    simp only [patchBits_castAddEmb_eq_appendBits, tensorState_apply, splitLeft_appendBits,
      splitRight_appendBits, apply_ofLp_eq_sum_ket A ψ (splitLeft z), Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [tensorOp, LinearMap.comp_apply, hB, hA]

/-- `id ⊗ id = id`. -/
@[simp]
theorem tensorOp_id_id {n m : ℕ} :
    tensorOp (LinearMap.id : Qubits n →ₗ[ℂ] Qubits n)
      (LinearMap.id : Qubits m →ₗ[ℂ] Qubits m) = LinearMap.id := by
  simp [tensorOp]

/-- Interchange law `(A₁ ∘ₗ A₂) ⊗ (B₁ ∘ₗ B₂) = (A₁ ⊗ B₁) ∘ₗ (A₂ ⊗ B₂)`. -/
theorem tensorOp_comp {n m : ℕ} (A₁ A₂ : Qubits n →ₗ[ℂ] Qubits n)
    (B₁ B₂ : Qubits m →ₗ[ℂ] Qubits m) :
    tensorOp (A₁ ∘ₗ A₂) (B₁ ∘ₗ B₂) = tensorOp A₁ B₁ ∘ₗ tensorOp A₂ B₂ := by
  simp only [tensorOp, liftLocalOp_comp]
  change (liftLocalOp (Fin.castAddEmb m) A₁ * liftLocalOp (Fin.castAddEmb m) A₂) *
      (liftLocalOp (Fin.natAddEmb n) B₁ * liftLocalOp (Fin.natAddEmb n) B₂) =
    (liftLocalOp (Fin.castAddEmb m) A₁ * liftLocalOp (Fin.natAddEmb n) B₁) *
      (liftLocalOp (Fin.castAddEmb m) A₂ * liftLocalOp (Fin.natAddEmb n) B₂)
  rw [mul_assoc (liftLocalOp (Fin.castAddEmb m) A₁),
    ← mul_assoc (liftLocalOp (Fin.castAddEmb m) A₂),
    (commute_lift_castAdd_natAdd A₂ B₁).eq, mul_assoc, mul_assoc]

/-- Left additivity of `tensorOp`. -/
theorem tensorOp_add_left {n m : ℕ} (A₁ A₂ : Qubits n →ₗ[ℂ] Qubits n)
    (B : Qubits m →ₗ[ℂ] Qubits m) :
    tensorOp (A₁ + A₂) B = tensorOp A₁ B + tensorOp A₂ B := by
  simp only [tensorOp, liftLocalOp_add, LinearMap.add_comp]

/-- Right additivity of `tensorOp`. -/
theorem tensorOp_add_right {n m : ℕ} (A : Qubits n →ₗ[ℂ] Qubits n)
    (B₁ B₂ : Qubits m →ₗ[ℂ] Qubits m) :
    tensorOp A (B₁ + B₂) = tensorOp A B₁ + tensorOp A B₂ := by
  simp only [tensorOp, liftLocalOp_add, LinearMap.comp_add]

/-- Left subtraction linearity of `tensorOp`. -/
theorem tensorOp_sub_left {n m : ℕ} (A₁ A₂ : Qubits n →ₗ[ℂ] Qubits n)
    (B : Qubits m →ₗ[ℂ] Qubits m) :
    tensorOp (A₁ - A₂) B = tensorOp A₁ B - tensorOp A₂ B := by
  simp only [tensorOp, liftLocalOp_sub, LinearMap.sub_comp]

/-- Right subtraction linearity of `tensorOp`. -/
theorem tensorOp_sub_right {n m : ℕ} (A : Qubits n →ₗ[ℂ] Qubits n)
    (B₁ B₂ : Qubits m →ₗ[ℂ] Qubits m) :
    tensorOp A (B₁ - B₂) = tensorOp A B₁ - tensorOp A B₂ := by
  simp only [tensorOp, liftLocalOp_sub, LinearMap.comp_sub]

/-- Left scalar linearity of `tensorOp`. -/
theorem tensorOp_smul_left {n m : ℕ} (c : ℂ) (A : Qubits n →ₗ[ℂ] Qubits n)
    (B : Qubits m →ₗ[ℂ] Qubits m) : tensorOp (c • A) B = c • tensorOp A B := by
  simp only [tensorOp, liftLocalOp_smul, LinearMap.smul_comp]

/-- Right scalar linearity of `tensorOp`. -/
theorem tensorOp_smul_right {n m : ℕ} (c : ℂ) (A : Qubits n →ₗ[ℂ] Qubits n)
    (B : Qubits m →ₗ[ℂ] Qubits m) : tensorOp A (c • B) = c • tensorOp A B := by
  simp only [tensorOp, liftLocalOp_smul, LinearMap.comp_smul]

/-- Left zero annihilation for `tensorOp`. -/
@[simp]
theorem tensorOp_zero_left {n m : ℕ} (B : Qubits m →ₗ[ℂ] Qubits m) :
    tensorOp (0 : Qubits n →ₗ[ℂ] Qubits n) B = 0 := by
  simp [tensorOp]

/-- Right zero annihilation for `tensorOp`. -/
@[simp]
theorem tensorOp_zero_right {n m : ℕ} (A : Qubits n →ₗ[ℂ] Qubits n) :
    tensorOp A (0 : Qubits m →ₗ[ℂ] Qubits m) = 0 := by
  simp [tensorOp]

/-- Adjoint of a tensor product operator: `(A ⊗ B)† = A† ⊗ B†`. -/
@[simp]
theorem tensorOp_adjoint {n m : ℕ} (A : Qubits n →ₗ[ℂ] Qubits n)
    (B : Qubits m →ₗ[ℂ] Qubits m) : (tensorOp A B).adjoint = tensorOp A.adjoint B.adjoint :=
  (LinearMap.adjoint_comp _ _).trans <| by
    rw [liftLocalOp_adjoint, liftLocalOp_adjoint]
    exact (commute_lift_castAdd_natAdd A.adjoint B.adjoint).symm

/-- The tensor product of two symmetric operators is symmetric. -/
theorem tensorOp_isSymmetric {n m : ℕ} {A : Qubits n →ₗ[ℂ] Qubits n}
    {B : Qubits m →ₗ[ℂ] Qubits m} (hA : A.IsSymmetric) (hB : B.IsSymmetric) :
    (tensorOp A B).IsSymmetric := by
  rw [LinearMap.isSymmetric_iff_isSelfAdjoint, LinearMap.isSelfAdjoint_iff', tensorOp_adjoint]
  have hASA : A.adjoint = A := (LinearMap.isSymmetric_iff_isSelfAdjoint A).mp hA
  have hBSA : B.adjoint = B := (LinearMap.isSymmetric_iff_isSelfAdjoint B).mp hB
  rw [hASA, hBSA]

private noncomputable def positiveSqrtOp {k : ℕ} {A : Qubits k →ₗ[ℂ] Qubits k}
    (hA : A.IsPositive) : Qubits k →ₗ[ℂ] Qubits k :=
  let d := Module.finrank ℂ (Qubits k)
  let b := hA.isSymmetric.eigenvectorBasis (rfl : Module.finrank ℂ (Qubits k) = d)
  ∑ i : Fin d, ((√(hA.isSymmetric.eigenvalues rfl i) : ℝ) : ℂ) •
    (ContinuousLinearMap.toSpanSingleton ℂ (b i) ∘L innerSL ℂ (b i)).toLinearMap

private lemma positiveSqrtOp_isSymmetric {k : ℕ} {A : Qubits k →ₗ[ℂ] Qubits k}
    (hA : A.IsPositive) : (positiveSqrtOp hA).IsSymmetric :=
  LinearMap.isSymmetric_sum _ fun _ _ ↦ LinearMap.IsSymmetric.smul (Complex.conj_ofReal _)
    fun _ _ ↦ by simp [inner_smul_left, inner_smul_right, mul_comm]

private lemma positiveSqrtOp_sq {k : ℕ} {A : Qubits k →ₗ[ℂ] Qubits k}
    (hA : A.IsPositive) : positiveSqrtOp hA ∘ₗ positiveSqrtOp hA = A := by
  let d := Module.finrank ℂ (Qubits k)
  let b := hA.isSymmetric.eigenvectorBasis (rfl : Module.finrank ℂ (Qubits k) = d)
  refine LinearMap.ext fun v ↦ b.repr.injective ?_
  ext i
  have hS_apply : ∀ w, positiveSqrtOp hA w = ∑ j : Fin d,
      (((√(hA.isSymmetric.eigenvalues rfl j) : ℝ) : ℂ) * ⟪b j, w⟫_ℂ) • b j := fun w ↦ by
    rw [positiveSqrtOp, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (((√(hA.isSymmetric.eigenvalues rfl j) : ℝ) : ℂ) • (⟪b j, w⟫_ℂ • b j)) = _
    rw [smul_smul]
  have horth := orthonormal_iff_ite.mp b.orthonormal
  have h1 : (b.repr (positiveSqrtOp hA (positiveSqrtOp hA v))).ofLp i =
      ((√(hA.isSymmetric.eigenvalues rfl i) : ℝ) : ℂ) *
        (((√(hA.isSymmetric.eigenvalues rfl i) : ℝ) : ℂ) * ⟪b i, v⟫_ℂ) := by
    rw [b.repr_apply_apply, hS_apply (positiveSqrtOp hA v), inner_sum]
    simp only [inner_smul_right, horth, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    rw [hS_apply v, inner_sum]
    simp only [inner_smul_right, horth, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  rw [LinearMap.comp_apply, h1, hA.isSymmetric.eigenvectorBasis_apply_self_apply rfl v i,
    b.repr_apply_apply, ← mul_assoc, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (hA.nonneg_eigenvalues rfl i)]
  rfl

/-- The tensor product of two positive operators on multi-qubit spaces is positive. -/
theorem tensorOp_isPositive {n m : ℕ} {A : Qubits n →ₗ[ℂ] Qubits n}
    {B : Qubits m →ₗ[ℂ] Qubits m} (hA : A.IsPositive) (hB : B.IsPositive) :
    (tensorOp A B).IsPositive := by
  have hS_sym :=
    tensorOp_isSymmetric (positiveSqrtOp_isSymmetric hA) (positiveSqrtOp_isSymmetric hB)
  have hS_sq : tensorOp (positiveSqrtOp hA) (positiveSqrtOp hB) ∘ₗ
      tensorOp (positiveSqrtOp hA) (positiveSqrtOp hB) = tensorOp A B := by
    rw [← tensorOp_comp, positiveSqrtOp_sq hA, positiveSqrtOp_sq hB]
  refine ⟨tensorOp_isSymmetric hA.isSymmetric hB.isSymmetric, fun w ↦ ?_⟩
  rw [← hS_sq, LinearMap.comp_apply, hS_sym]
  exact inner_self_nonneg

/-- The tensor product of two unitary operators is unitary. -/
theorem tensorOp_isUnitaryOp {n m : ℕ} {U : Qubits n →ₗ[ℂ] Qubits n}
    {V : Qubits m →ₗ[ℂ] Qubits m} (hU : IsUnitaryOp U) (hV : IsUnitaryOp V) :
    IsUnitaryOp (tensorOp U V) :=
  (liftLocalOp_isUnitaryOp _ hU).comp (liftLocalOp_isUnitaryOp _ hV)

/-- Submultiplicativity `opNorm (A ⊗ B) ≤ opNorm A * opNorm B` for `tensorOp`. -/
theorem opNorm_tensorOp_le {n m : ℕ} (A : Qubits n →ₗ[ℂ] Qubits n)
    (B : Qubits m →ₗ[ℂ] Qubits m) : opNorm (tensorOp A B) ≤ opNorm A * opNorm B :=
  (opNorm_comp_le _ _).trans <| mul_le_mul (opNorm_liftLocalOp_le _ A) (opNorm_liftLocalOp_le _ B)
    (opNorm_nonneg _) (opNorm_nonneg A)

/-- Componentwise commuting operators have commuting tensor products. -/
theorem tensorOp_commute {n m : ℕ} {A₁ A₂ : Qubits n →ₗ[ℂ] Qubits n}
    {B₁ B₂ : Qubits m →ₗ[ℂ] Qubits m} (hA : Commute A₁ A₂) (hB : Commute B₁ B₂) :
    Commute (tensorOp A₁ B₁) (tensorOp A₂ B₂) := by
  change tensorOp A₁ B₁ ∘ₗ tensorOp A₂ B₂ = tensorOp A₂ B₂ ∘ₗ tensorOp A₁ B₁
  rw [← tensorOp_comp, ← tensorOp_comp, show A₁ ∘ₗ A₂ = A₂ ∘ₗ A₁ from hA,
    show B₁ ∘ₗ B₂ = B₂ ∘ₗ B₁ from hB]

/-- Expectation value factorization `⟨A ⊗ B⟩_{ψ ⊗ φ} = ⟨A⟩_ψ * ⟨B⟩_φ` for symmetric operators. -/
theorem expectationValue_tensorOp_tensorState {n m : ℕ} {A : Qubits n →ₗ[ℂ] Qubits n}
    {B : Qubits m →ₗ[ℂ] Qubits m} (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (ψ : Qubits n) (φ : Qubits m) :
    expectationValue (tensorOp A B) (tensorState ψ φ) =
      expectationValue A ψ * expectationValue B φ := by
  rw [expectationValue_apply, tensorOp_tensorState, inner_tensorState,
    ← coe_expectationValue_of_isSymmetric hA ψ, ← coe_expectationValue_of_isSymmetric hB φ,
    ← Complex.ofReal_mul, Complex.ofReal_re]

/-- If `A` is symmetric with unit-vector expectation at least `β`, and `B` is positive, then
`β * ⟨id ⊗ B⟩_w ≤ ⟨A ⊗ B⟩_w` for every state `w ∈ Qubits (n + m)`. -/
theorem tensorOp_ge_smul_of_isPositive {n m : ℕ} {A : Qubits n →ₗ[ℂ] Qubits n}
    {B : Qubits m →ₗ[ℂ] Qubits m} {β : ℝ} (hA : A.IsSymmetric) (hB : B.IsPositive)
    (hβ : ∀ ψ : Qubits n, ‖ψ‖ = 1 → β ≤ expectationValue A ψ)
    (w : Qubits (n + m)) :
    β * expectationValue (tensorOp LinearMap.id B) w ≤ expectationValue (tensorOp A B) w := by
  have hnn := expectationValue_nonneg_of_isPositive
    (tensorOp_isPositive (isPositive_sub_smul_id_of_forall_norm_eq_one hA hβ) hB) w
  rw [tensorOp_sub_left, tensorOp_smul_left, expectationValue_sub, expectationValue_real_smul]
    at hnn
  linarith

end TensorOp

section Locality

private lemma liftLocalOp_liftLocalOp {n s k : ℕ} (ιS : Fin s ↪ Fin n) (σ : Fin k ↪ Fin s)
    (L : Qubits k →ₗ[ℂ] Qubits k) :
    liftLocalOp ιS (liftLocalOp σ L) = liftLocalOp (σ.trans ιS) L := by
  symm
  ext ψ x
  have hpatch : ∀ y, patchBits (σ.trans ιS) x y = patchBits ιS x (patchBits σ (x ∘ ιS) y) := by
    intro y
    ext r
    by_cases hrS : r ∈ Set.range ιS
    · obtain ⟨m, rfl⟩ := hrS
      rw [patchBits_apply_emb]
      by_cases hm : m ∈ Set.range σ
      · obtain ⟨j, rfl⟩ := hm
        change patchBits (σ.trans ιS) x y ((σ.trans ιS) j) = patchBits σ (x ∘ ιS) y (σ j)
        rw [patchBits_apply_emb, patchBits_apply_emb]
      · have hrι : ιS m ∉ Set.range (σ.trans ιS) := fun ⟨j, hj⟩ ↦ hm ⟨j, ιS.injective hj⟩
        rw [patchBits_apply_of_notMem_range _ x y hrι,
          patchBits_apply_of_notMem_range σ (x ∘ ιS) y hm, Function.comp_apply]
    · have hrι : r ∉ Set.range (σ.trans ιS) := fun ⟨j, hj⟩ ↦ hrS ⟨σ j, hj⟩
      rw [patchBits_apply_of_notMem_range _ x y hrι, patchBits_apply_of_notMem_range ιS x _ hrS]
  rw [liftLocalOp_apply, liftLocalOp_apply]
  simp_rw [inner_ket_liftLocalOp_ket σ L (x ∘ ιS), ite_mul, zero_mul]
  rw [← (fiberEquiv σ).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hw_eq : ∀ w : {r : Fin s // r ∉ Finset.univ.image σ} → Bool,
      (patchBits σ (x ∘ ιS) (((fiberEquiv σ).symm (y, w)) ∘ σ) = (fiberEquiv σ).symm (y, w)) ↔
        w = fun r ↦ (x ∘ ιS) r.1 := fun w ↦ by
    rw [fiberEquiv_symm_fst, ← (fiberEquiv σ).apply_eq_iff_eq, Equiv.apply_symm_apply]
    change (patchBits σ (x ∘ ιS) y ∘ σ, fun r : {r : Fin s // r ∉ Finset.univ.image σ} ↦
      patchBits σ (x ∘ ιS) y r.1) = (y, w) ↔ _
    rw [patchBits_comp_emb, Prod.mk.injEq]
    simp only [true_and]
    refine ⟨fun h ↦ h ▸ funext fun r ↦ ?_, fun h ↦ h ▸ funext fun r ↦ ?_⟩ <;>
      exact patchBits_apply_of_notMem_range σ (x ∘ ιS) y
        fun ⟨j, hj⟩ ↦ r.2 (hj ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j))
  simp_rw [hw_eq]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hz0 : (fiberEquiv σ).symm (y, fun r ↦ (x ∘ ιS) r.1) = patchBits σ (x ∘ ιS) y := by
    rw [← (fiberEquiv σ).apply_eq_iff_eq, Equiv.apply_symm_apply]
    change (y, _) = (patchBits σ (x ∘ ιS) y ∘ σ, _)
    rw [patchBits_comp_emb]
    congr 1
    ext r
    exact (patchBits_apply_of_notMem_range σ (x ∘ ιS) y
      fun ⟨j, hj⟩ ↦ r.2 (hj ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j))).symm
  rw [fiberEquiv_symm_fst, hz0, hpatch y]
  rfl

/-- An operator `A` on `Qubits n` acts on `S ⊆ Fin n` if lifted along an embedding into `S`. -/
@[expose]
def ActsOn {n : ℕ} (S : Finset (Fin n)) (A : Qubits n →ₗ[ℂ] Qubits n) : Prop :=
  ∃ (k : ℕ) (ι : Fin k ↪ Fin n) (L : Qubits k →ₗ[ℂ] Qubits k),
    Finset.univ.image ι ⊆ S ∧ A = liftLocalOp ι L

/-- An operator `A` on `Qubits n` is `k`-local if it acts on a subset of size at most `k`. -/
@[expose]
def IsLocalOp {n : ℕ} (k : ℕ) (A : Qubits n →ₗ[ℂ] Qubits n) : Prop :=
  ∃ S : Finset (Fin n), S.card ≤ k ∧ ActsOn S A

/-- An operator `U` on `Qubits n` is a `k`-local unitary if it is both unitary and `k`-local. -/
@[expose]
def IsLocalUnitary {n : ℕ} (k : ℕ) (U : Qubits n →ₗ[ℂ] Qubits n) : Prop :=
  IsUnitaryOp U ∧ IsLocalOp k U

/-- Characterization of `ActsOn` by local lifting. -/
theorem actsOn_iff {n : ℕ} (S : Finset (Fin n)) (A : Qubits n →ₗ[ℂ] Qubits n) :
    ActsOn S A ↔ ∃ (k : ℕ) (ι : Fin k ↪ Fin n) (L : Qubits k →ₗ[ℂ] Qubits k),
      Finset.univ.image ι ⊆ S ∧ A = liftLocalOp ι L :=
  Iff.rfl

/-- Characterization of `IsLocalOp` by a bounded-cardinality support. -/
theorem isLocalOp_iff {n : ℕ} (k : ℕ) (A : Qubits n →ₗ[ℂ] Qubits n) :
    IsLocalOp k A ↔ ∃ S : Finset (Fin n), S.card ≤ k ∧ ActsOn S A :=
  Iff.rfl

/-- Characterization of `IsLocalUnitary` as unitary and `k`-local. -/
theorem isLocalUnitary_iff {n : ℕ} (k : ℕ) (U : Qubits n →ₗ[ℂ] Qubits n) :
    IsLocalUnitary k U ↔ IsUnitaryOp U ∧ IsLocalOp k U :=
  Iff.rfl

/-- `liftLocalOp ι L` acts on `Finset.univ.image ι`. -/
theorem actsOn_liftLocalOp {n k : ℕ} (ι : Fin k ↪ Fin n) (L : Qubits k →ₗ[ℂ] Qubits k) :
    ActsOn (Finset.univ.image ι) (liftLocalOp ι L) :=
  ⟨k, ι, L, Finset.Subset.refl _, rfl⟩

/-- Subset monotonicity of `ActsOn`. -/
theorem actsOn_mono {n : ℕ} {S T : Finset (Fin n)} {A : Qubits n →ₗ[ℂ] Qubits n}
    (hST : S ⊆ T) (hA : ActsOn S A) : ActsOn T A := by
  obtain ⟨k, ι, L, hι, rfl⟩ := hA
  exact ⟨k, ι, L, hι.trans hST, rfl⟩

/-- `liftLocalOp ι L` along `ι : Fin k ↪ Fin n` is `k`-local. -/
theorem isLocalOp_liftLocalOp {n k : ℕ} (ι : Fin k ↪ Fin n) (L : Qubits k →ₗ[ℂ] Qubits k) :
    IsLocalOp k (liftLocalOp ι L) :=
  ⟨Finset.univ.image ι, Finset.card_image_le.trans (by simp), actsOn_liftLocalOp ι L⟩

/-- Locality parameter monotonicity of `IsLocalOp`. -/
theorem IsLocalOp.mono {n k₁ k₂ : ℕ} {A : Qubits n →ₗ[ℂ] Qubits n}
    (hk : k₁ ≤ k₂) (hA : IsLocalOp k₁ A) : IsLocalOp k₂ A := by
  obtain ⟨S, hcard, hS⟩ := hA
  exact ⟨S, hcard.trans hk, hS⟩

private lemma exists_liftLocalOp_orderEmbOfFin {n : ℕ} {S : Finset (Fin n)}
    {A : Qubits n →ₗ[ℂ] Qubits n} (hA : ActsOn S A) :
    ∃ L' : Qubits S.card →ₗ[ℂ] Qubits S.card,
      A = liftLocalOp (S.orderEmbOfFin rfl).toEmbedding L' := by
  obtain ⟨k, ι, L, hιS, rfl⟩ := hA
  let σ : Fin k ↪ Fin S.card :=
    { toFun := fun j ↦ (S.orderIsoOfFin rfl).symm
        ⟨ι j, hιS (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩
      inj' := fun _ _ h ↦
        ι.injective (congrArg Subtype.val ((S.orderIsoOfFin rfl).symm.injective h)) }
  have htrans : σ.trans (S.orderEmbOfFin rfl).toEmbedding = ι :=
    Function.Embedding.ext fun j ↦ by
      change S.orderEmbOfFin rfl (σ j) = ι j
      rw [← Finset.coe_orderIsoOfFin_apply]
      exact congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply
        ⟨ι j, hιS (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩)
  exact ⟨liftLocalOp σ L, by rw [liftLocalOp_liftLocalOp, htrans]⟩

/-- The identity operator acts on every subset `S`. -/
theorem actsOn_id {n : ℕ} (S : Finset (Fin n)) :
    ActsOn S (LinearMap.id : Qubits n →ₗ[ℂ] Qubits n) :=
  ⟨0, ⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩, LinearMap.id, by simp, (liftLocalOp_id _).symm⟩

/-- The identity operator is `k`-local for every `k`. -/
theorem isLocalOp_id {n : ℕ} (k : ℕ) :
    IsLocalOp k (LinearMap.id : Qubits n →ₗ[ℂ] Qubits n) :=
  ⟨∅, by simp, actsOn_id ∅⟩

/-- The zero operator acts on every subset `S`. -/
theorem actsOn_zero {n : ℕ} (S : Finset (Fin n)) :
    ActsOn S (0 : Qubits n →ₗ[ℂ] Qubits n) :=
  ⟨0, ⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩, 0, by simp, (liftLocalOp_zero _).symm⟩

/-- The zero operator is `k`-local for every `k`. -/
theorem isLocalOp_zero {n : ℕ} (k : ℕ) : IsLocalOp k (0 : Qubits n →ₗ[ℂ] Qubits n) :=
  ⟨∅, by simp, actsOn_zero ∅⟩

/-- Operators acting on `S` are closed under scalar multiplication. -/
theorem actsOn_smul {n : ℕ} {S : Finset (Fin n)} (c : ℂ) {A : Qubits n →ₗ[ℂ] Qubits n}
    (hA : ActsOn S A) : ActsOn S (c • A) := by
  obtain ⟨k, ι, L, hι, rfl⟩ := hA
  exact ⟨k, ι, c • L, hι, (liftLocalOp_smul ι c L).symm⟩

/-- `k`-locality is preserved under complex scalar multiplication. -/
theorem isLocalOp_smul {n k : ℕ} (c : ℂ) {A : Qubits n →ₗ[ℂ] Qubits n}
    (hA : IsLocalOp k A) : IsLocalOp k (c • A) := by
  obtain ⟨S, hcard, hS⟩ := hA
  exact ⟨S, hcard, actsOn_smul c hS⟩

/-- Operators acting on `S` are closed under addition. -/
theorem actsOn_add {n : ℕ} {S : Finset (Fin n)} {A B : Qubits n →ₗ[ℂ] Qubits n}
    (hA : ActsOn S A) (hB : ActsOn S B) : ActsOn S (A + B) := by
  obtain ⟨LA, rfl⟩ := exists_liftLocalOp_orderEmbOfFin hA
  obtain ⟨LB, rfl⟩ := exists_liftLocalOp_orderEmbOfFin hB
  refine ⟨S.card, (S.orderEmbOfFin rfl).toEmbedding, LA + LB, ?_, (liftLocalOp_add _ LA LB).symm⟩
  intro r hr
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hr
  exact S.orderEmbOfFin_mem rfl j

/-- Operators acting on `S` are closed under subtraction. -/
theorem actsOn_sub {n : ℕ} {S : Finset (Fin n)} {A B : Qubits n →ₗ[ℂ] Qubits n}
    (hA : ActsOn S A) (hB : ActsOn S B) : ActsOn S (A - B) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ B]
  exact actsOn_add hA (actsOn_smul (-1) hB)

/-- Operators acting on `S` are closed under composition. -/
theorem actsOn_comp {n : ℕ} {S : Finset (Fin n)} {A B : Qubits n →ₗ[ℂ] Qubits n}
    (hA : ActsOn S A) (hB : ActsOn S B) : ActsOn S (A ∘ₗ B) := by
  obtain ⟨LA, rfl⟩ := exists_liftLocalOp_orderEmbOfFin hA
  obtain ⟨LB, rfl⟩ := exists_liftLocalOp_orderEmbOfFin hB
  refine ⟨S.card, (S.orderEmbOfFin rfl).toEmbedding, LA ∘ₗ LB, ?_, (liftLocalOp_comp _ LA LB).symm⟩
  intro r hr
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hr
  exact S.orderEmbOfFin_mem rfl j

/-- Operators acting on `S` are closed under taking adjoints. -/
theorem actsOn_adjoint {n : ℕ} {S : Finset (Fin n)} {A : Qubits n →ₗ[ℂ] Qubits n}
    (hA : ActsOn S A) : ActsOn S A.adjoint := by
  obtain ⟨k, ι, L, hι, rfl⟩ := hA
  exact ⟨k, ι, L.adjoint, hι, liftLocalOp_adjoint ι L⟩

/-- `k`-locality is preserved under taking adjoints. -/
theorem isLocalOp_adjoint {n k : ℕ} {A : Qubits n →ₗ[ℂ] Qubits n}
    (hA : IsLocalOp k A) : IsLocalOp k A.adjoint := by
  obtain ⟨S, hcard, hS⟩ := hA
  exact ⟨S, hcard, actsOn_adjoint hS⟩

/-- The identity operator is a `k`-local unitary for every `k`. -/
theorem isLocalUnitary_id {n : ℕ} (k : ℕ) :
    IsLocalUnitary k (LinearMap.id : Qubits n →ₗ[ℂ] Qubits n) :=
  ⟨IsUnitaryOp.id, isLocalOp_id k⟩

/-- The adjoint of a `k`-local unitary is a `k`-local unitary. -/
theorem isLocalUnitary_adjoint {n k : ℕ} {U : Qubits n →ₗ[ℂ] Qubits n}
    (hU : IsLocalUnitary k U) : IsLocalUnitary k U.adjoint :=
  ⟨hU.1.adjoint, isLocalOp_adjoint hU.2⟩

/-- Subset support of `tensorOp A B` under `ActsOn`. -/
theorem actsOn_tensorOp {n m : ℕ} {S₁ : Finset (Fin n)} {S₂ : Finset (Fin m)}
    {A : Qubits n →ₗ[ℂ] Qubits n} {B : Qubits m →ₗ[ℂ] Qubits m}
    (hA : ActsOn S₁ A) (hB : ActsOn S₂ B) :
    ActsOn (S₁.image (Fin.castAddEmb m) ∪ S₂.image (Fin.natAddEmb n)) (tensorOp A B) := by
  obtain ⟨k₁, ι₁, L₁, hι₁, rfl⟩ := hA
  obtain ⟨k₂, ι₂, L₂, hι₂, rfl⟩ := hB
  rw [tensorOp, liftLocalOp_liftLocalOp, liftLocalOp_liftLocalOp]
  refine actsOn_comp (actsOn_mono ?_ (actsOn_liftLocalOp (ι₁.trans (Fin.castAddEmb m)) L₁))
    (actsOn_mono ?_ (actsOn_liftLocalOp (ι₂.trans (Fin.natAddEmb n)) L₂))
  · refine (Finset.Subset.trans ?_ (Finset.image_subset_image hι₁)).trans Finset.subset_union_left
    intro r hr
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  · refine (Finset.Subset.trans ?_ (Finset.image_subset_image hι₂)).trans Finset.subset_union_right
    intro r hr
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))

/-- The tensor product of a `k₁`-local operator and a `k₂`-local operator is `(k₁ + k₂)`-local. -/
theorem isLocalOp_tensorOp {n m k₁ k₂ : ℕ} {A : Qubits n →ₗ[ℂ] Qubits n}
    {B : Qubits m →ₗ[ℂ] Qubits m} (hA : IsLocalOp k₁ A) (hB : IsLocalOp k₂ B) :
    IsLocalOp (k₁ + k₂) (tensorOp A B) := by
  obtain ⟨S₁, hcard₁, hS₁⟩ := hA
  obtain ⟨S₂, hcard₂, hS₂⟩ := hB
  refine ⟨S₁.image (Fin.castAddEmb m) ∪ S₂.image (Fin.natAddEmb n), ?_, actsOn_tensorOp hS₁ hS₂⟩
  exact (Finset.card_union_le _ _).trans <|
    (add_le_add Finset.card_image_le Finset.card_image_le).trans (add_le_add hcard₁ hcard₂)

/-- Tensoring a `k`-local unitary on the left with `id` yields a `k`-local unitary. -/
theorem isLocalUnitary_tensorOp_left {n m k : ℕ} {U : Qubits n →ₗ[ℂ] Qubits n}
    (hU : IsLocalUnitary k U) :
    IsLocalUnitary k (tensorOp U (LinearMap.id : Qubits m →ₗ[ℂ] Qubits m)) :=
  ⟨tensorOp_isUnitaryOp hU.1 IsUnitaryOp.id,
   by simpa using isLocalOp_tensorOp hU.2 (isLocalOp_id 0)⟩

/-- Tensoring `id` on the left with a `k`-local unitary yields a `k`-local unitary. -/
theorem isLocalUnitary_tensorOp_right {n m k : ℕ} {V : Qubits m →ₗ[ℂ] Qubits m}
    (hV : IsLocalUnitary k V) :
    IsLocalUnitary k (tensorOp (LinearMap.id : Qubits n →ₗ[ℂ] Qubits n) V) :=
  ⟨tensorOp_isUnitaryOp IsUnitaryOp.id hV.1,
   by simpa using isLocalOp_tensorOp (isLocalOp_id 0) hV.2⟩

/-- Operators acting on disjoint qubit subsets commute. -/
theorem actsOn_commute_of_disjoint {n : ℕ} {S₁ S₂ : Finset (Fin n)}
    {A : Qubits n →ₗ[ℂ] Qubits n} {B : Qubits n →ₗ[ℂ] Qubits n}
    (hdisj : Disjoint S₁ S₂) (hA : ActsOn S₁ A) (hB : ActsOn S₂ B) : Commute A B := by
  obtain ⟨k₁, ι₁, L₁, hι₁, rfl⟩ := hA
  obtain ⟨k₂, ι₂, L₂, hι₂, rfl⟩ := hB
  exact commute_liftLocalOp_of_disjoint (hdisj.mono hι₁ hι₂) L₁ L₂

/-- The single-qubit Pauli-`X_i` operator acts on `{i}`. -/
theorem actsOn_pauliXOp {n : ℕ} (i : Fin n) : ActsOn {i} (pauliXOp i) := by
  let ι : Fin 1 ↪ Fin n := ⟨fun _ ↦ i, fun a b _ ↦ Subsingleton.elim a b⟩
  have hι0 : ι 0 = i := rfl
  refine ⟨1, ι, pauliXOp 0, fun r hr ↦ ?_, ?_⟩
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_singleton_self i
  · ext ψ x
    rw [pauliXOp_apply, liftLocalOp_apply]
    have hsum : ∑ y : Fin 1 → Bool,
          ⟪QuantumInformation.ket (x ∘ ι), pauliXOp 0 (QuantumInformation.ket y)⟫_ℂ *
            ψ.ofLp (patchBits ι x y) =
        ∑ b : Bool, ⟪QuantumInformation.ket (x ∘ ι),
            pauliXOp 0 (QuantumInformation.ket (fun _ ↦ b))⟫_ℂ *
          ψ.ofLp (patchBits ι x (fun _ ↦ b)) :=
      Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ _ fun y ↦ by
        simp [show (fun _ : Fin 1 ↦ y 0) = y from funext fun j ↦ by rw [Subsingleton.elim j 0]]
    rw [hsum, Fintype.sum_bool]
    have hket_eq : ∀ b, ⟪QuantumInformation.ket (x ∘ ι),
          pauliXOp 0 (QuantumInformation.ket (fun _ : Fin 1 ↦ b))⟫_ℂ =
        if x i = !b then 1 else 0 := fun b ↦ by
      rw [pauliXOp_ket, QuantumInformation.inner_ket_ket]
      simp [show (x ∘ ι = bitFlip 0 (fun _ : Fin 1 ↦ b)) ↔ x i = !b from
        ⟨fun h ↦ by simpa [Function.comp_apply, hι0, bitFlip_same] using congrFun h 0,
         fun h ↦ funext fun j ↦ by
           rw [Subsingleton.elim j 0, Function.comp_apply, hι0, bitFlip_same]
           exact h⟩]
    have hpatch_eq : ∀ b, patchBits ι x (fun _ : Fin 1 ↦ b) = Function.update x i b := fun b ↦ by
      ext r
      by_cases hr : r = i
      · rw [hr, ← hι0, patchBits_apply_emb, hι0, Function.update_self]
      · have hr' : r ∉ Set.range ι := by rintro ⟨_, rfl⟩; exact hr rfl
        rw [patchBits_apply_of_notMem_range ι x _ hr', Function.update_of_ne hr]
    rw [hket_eq true, hket_eq false, hpatch_eq true, hpatch_eq false]
    have hbf : bitFlip i x = Function.update x i (!x i) := funext fun j ↦ by
      by_cases hj : j = i
      · subst hj; simp
      · rw [bitFlip_ne _ hj, Function.update_of_ne hj]
    cases hx : x i <;> simp [hbf, hx]

/-- Every multi-qubit Pauli-`X_i` operator is a `1`-local unitary. -/
theorem isLocalUnitary_pauliXOp {n : ℕ} (i : Fin n) : IsLocalUnitary 1 (pauliXOp i) :=
  ⟨(isUnitaryOp_iff (pauliXOp i)).mpr fun ψ φ ↦ by
     rw [← isSymmetric_pauliXOp i (pauliXOp i ψ) φ, pauliXOp_apply_pauliXOp],
   ⟨{i}, by simp, actsOn_pauliXOp i⟩⟩

/-- Every multi-qubit Pauli-`X_i` operator is a `2`-local unitary. -/
theorem isLocalUnitary_two_pauliXOp {n : ℕ} (i : Fin n) : IsLocalUnitary 2 (pauliXOp i) :=
  ⟨(isLocalUnitary_pauliXOp i).1, (isLocalUnitary_pauliXOp i).2.mono (by omega)⟩

/-- If `A` acts on `S` and two bitstrings `x, y` differ at some coordinate outside `S`, then
`⟪ket x, A (ket y)⟫_ℂ = 0`. -/
theorem inner_ket_eq_zero_of_actsOn_of_ne {n : ℕ} {S : Finset (Fin n)}
    {A : Qubits n →ₗ[ℂ] Qubits n} (hA : ActsOn S A) {x y : Fin n → Bool}
    (hdiff : ∃ r ∉ S, x r ≠ y r) : ⟪ket x, A (ket y)⟫_ℂ = 0 := by
  obtain ⟨k, ι, L, hιS, rfl⟩ := hA
  obtain ⟨r, hrS, hxy⟩ := hdiff
  change ⟪QuantumInformation.ket x, liftLocalOp ι L (QuantumInformation.ket y)⟫_ℂ = 0
  rw [inner_ket_liftLocalOp_ket]
  simp [show patchBits ι x (y ∘ ι) ≠ y from fun h ↦
    hxy ((patchBits_apply_of_notMem_range ι x (y ∘ ι) fun ⟨j, hj⟩ ↦
      hrS (hj ▸ hιS (Finset.mem_image_of_mem _ (Finset.mem_univ j)))).symm.trans (congrFun h r))]

/-- **Hamming-Distance Matrix-Element Orthogonality**: if `A` is `k`-local and `x, y` have Hamming
distance strictly greater than `k`, then `⟪ket x, A (ket y)⟫_ℂ = 0`. -/
theorem inner_ket_eq_zero_of_isLocalOp_of_hamming_gt {n k : ℕ}
    {A : Qubits n →ₗ[ℂ] Qubits n} (hA : IsLocalOp k A) {x y : Fin n → Bool}
    (hham : k < (Finset.univ.filter fun r : Fin n ↦ x r ≠ y r).card) :
    ⟪ket x, A (ket y)⟫_ℂ = 0 := by
  obtain ⟨S, hcard, hS⟩ := hA
  refine inner_ket_eq_zero_of_actsOn_of_ne hS ?_
  by_contra! hall
  have hsub : (Finset.univ.filter fun r : Fin n ↦ x r ≠ y r) ⊆ S := fun r hr ↦ by
    by_contra hrS
    exact (Finset.mem_filter.mp hr).2 (hall r hrS)
  have hle := (Finset.card_le_card hsub).trans hcard
  omega

private theorem exists_isLocalUnitary_and_not_isLocalOp :
    ∃ U : Qubits 2 →ₗ[ℂ] Qubits 2, IsLocalUnitary 2 U ∧ ¬ IsLocalOp 1 U := by
  let U : Qubits 2 →ₗ[ℂ] Qubits 2 := pauliXOp 0 ∘ₗ pauliXOp 1
  refine ⟨U, ⟨(isLocalUnitary_pauliXOp 0).1.comp (isLocalUnitary_pauliXOp 1).1,
    ⟨Finset.univ, by decide, actsOn_comp (actsOn_mono (Finset.subset_univ _) (actsOn_pauliXOp 0))
      (actsOn_mono (Finset.subset_univ _) (actsOn_pauliXOp 1))⟩⟩, fun h1 ↦ ?_⟩
  let x0 : Fin 2 → Bool := fun _ ↦ false
  let x1 : Fin 2 → Bool := fun _ ↦ true
  have hham : 1 < (Finset.univ.filter fun r : Fin 2 ↦ x1 r ≠ x0 r).card := by decide
  have hzero := inner_ket_eq_zero_of_isLocalOp_of_hamming_gt h1 hham
  have hUx0 : U (ket x0) = ket x1 := by
    change U (QuantumInformation.ket x0) = QuantumInformation.ket x1
    simp only [U, LinearMap.comp_apply, pauliXOp_ket]
    congr 1
    ext r
    fin_cases r <;> simp [x0, x1, bitFlip_same, bitFlip_ne]
  rw [hUx0] at hzero
  exact one_ne_zero ((QuantumInformation.inner_ket_self x1).symm.trans hzero)

end Locality

end PaperLib.Quantum
