module

public import PaperLib.Computability.Quantum.TensorLocality
public import PaperLib.Computability.Quantum.Traversal

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup

/-!
# Local Hamiltonians, Ground Spaces, Layering, and `k`-Orthogonality

This module develops normalized positive semidefinite local interaction terms, multi-qubit local
Hamiltonians, `(k, l)`-interaction bounds, commuting and `a`-layered Hamiltonians, ground energies,
ground spaces, and `k`-orthogonality of multi-qubit states and subspaces under standard Lean
axioms.

## Main definitions

* `PaperLib.Quantum.LocalTerm`: normalized positive semidefinite local interaction term on
  `Qubits n` with explicit `support : Finset (Fin n)`, `ActsOn support op`, and `opNorm op ≤ 1`.
* `PaperLib.Quantum.LocalHamiltonian`: list of `LocalTerm n`s summing to `LocalHamiltonian.op`,
  with `IsKLocal`, `IsKLInteraction`, `IsCommuting`, `IsLayered`, `groundEnergy`, `IsGroundState`,
  and `groundSpace`.
* `PaperLib.Quantum.IsKOrthogonal`, `PaperLib.Quantum.IsSubspaceKOrthogonal`: `k`-orthogonality of
  vectors and subspaces relative to `{U | IsLocalUnitary k U}`.

## Main results

* `PaperLib.Quantum.apply_eq_zero_iff_inner_eq_zero_of_isPositive`: for a positive semidefinite
  operator `P`, `P ψ = 0 ↔ ⟪ψ, P ψ⟫_ℂ = 0`.
* `PaperLib.Quantum.LocalHamiltonian.isLayered_two_of_append`: concatenating two commuting local
  Hamiltonians yields a `2`-layered local Hamiltonian.
* `PaperLib.Quantum.LocalHamiltonian.exists_isGroundState`: every `LocalHamiltonian` admits a
  unit-norm ground state.
* `PaperLib.Quantum.isSubspaceKOrthogonal_of_span_ket_hamming_gt`: subspaces spanned by
  computational basis kets at pairwise Hamming distance `> k` are `k`-orthogonal.
* `PaperLib.Quantum.small_projection_lemma_local`,
  `PaperLib.Quantum.modified_traversal_lemma_local`: `k`-local Small Projection and Modified
  Traversal Lemmas.

## References

* A. Yu. Kitaev, A. H. Shen, and M. N. Vyalyi, *Classical and Quantum Computation*, Graduate
  Studies in Mathematics 47, American Mathematical Society, 2002, ISBN 978-0-8218-3229-5.
* S. Gharibian and J. Sikora, *Ground state connectivity of local Hamiltonians*, SIAM Journal on
  Computing 47(3) (2018), 950–972, doi:10.1137/16M105732X.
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

private lemma inner_ket_left_cslib {k : ℕ} (x : Fin k → Bool) (v : Qubits k) :
    ⟪ket x, v⟫_ℂ = v.ofLp x :=
  QuantumInformation.inner_ket_left x v

section PositiveKernel

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A positive semidefinite linear operator `P` on a complex inner product space annihilates a
vector `ψ` if and only if `⟪ψ, P ψ⟫_ℂ = 0`. -/
theorem apply_eq_zero_iff_inner_eq_zero_of_isPositive
    {P : H →ₗ[ℂ] H} (hP : P.IsPositive) (ψ : H) : P ψ = 0 ↔ ⟪ψ, P ψ⟫_ℂ = 0 := by
  refine ⟨fun h ↦ by rw [h, inner_zero_right], fun h0 ↦ ?_⟩
  let φ : H := P ψ
  let c : ℝ := expectationValue P φ
  have hc : 0 ≤ c := expectationValue_nonneg_of_isPositive hP φ
  have hquad : ∀ t : ℝ, 0 ≤ 2 * t * ‖φ‖ ^ 2 + t ^ 2 * c := fun t ↦ by
    have hnn := expectationValue_nonneg_of_isPositive hP (ψ + (t : ℂ) • φ)
    rw [expectationValue_apply] at hnn
    have hPφ : ⟪ψ, P φ⟫_ℂ = ((‖φ‖ ^ 2 : ℝ) : ℂ) := by
      rw [← hP.isSymmetric ψ φ, inner_self_eq_norm_sq_to_K]
      norm_cast
    have hφφ : ⟪φ, φ⟫_ℂ = ((‖φ‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    have hc_coe : ⟪φ, P φ⟫_ℂ = (c : ℂ) :=
      (coe_expectationValue_of_isSymmetric hP.isSymmetric φ).symm
    have hexp : ⟪ψ + (t : ℂ) • φ, P (ψ + (t : ℂ) • φ)⟫_ℂ =
        ((2 * t * ‖φ‖ ^ 2 + t ^ 2 * c : ℝ) : ℂ) := by
      rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
        Complex.conj_ofReal, show ⟪ψ, P ψ⟫_ℂ = 0 from h0, hPφ, hφφ, hc_coe]
      push_cast
      ring
    rwa [hexp, Complex.ofReal_re] at hnn
  have hc1 : 0 < c + 1 := by linarith
  have hmul : 0 ≤ (c + 1) ^ 2 *
      (2 * (-‖φ‖ ^ 2 / (c + 1)) * ‖φ‖ ^ 2 + (-‖φ‖ ^ 2 / (c + 1)) ^ 2 * c) :=
    mul_nonneg (sq_nonneg _) (hquad (-‖φ‖ ^ 2 / (c + 1)))
  have hsimp : (c + 1) ^ 2 *
      (2 * (-‖φ‖ ^ 2 / (c + 1)) * ‖φ‖ ^ 2 + (-‖φ‖ ^ 2 / (c + 1)) ^ 2 * c) =
      -(‖φ‖ ^ 2) ^ 2 * c - 2 * (‖φ‖ ^ 2) ^ 2 := by
    field_simp [hc1.ne']
    ring
  rw [hsimp] at hmul
  have hsq0 : ‖φ‖ ^ 2 = 0 := by
    nlinarith [sq_nonneg (‖φ‖ ^ 2), mul_nonneg (sq_nonneg (‖φ‖ ^ 2)) hc]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)

/-- For a positive semidefinite operator `P`, `expectationValue P ψ = 0` iff `P ψ = 0`. -/
theorem expectationValue_eq_zero_iff_apply_eq_zero_of_isPositive
    {P : H →ₗ[ℂ] H} (hP : P.IsPositive) (ψ : H) : expectationValue P ψ = 0 ↔ P ψ = 0 := by
  rw [apply_eq_zero_iff_inner_eq_zero_of_isPositive hP,
    ← coe_expectationValue_of_isSymmetric hP.isSymmetric ψ, Complex.ofReal_eq_zero]

section FiniteDimensionalProjection

variable [FiniteDimensional ℂ H]

/-- The expectation value of an orthogonal projection `S.starProjection` in state `ψ` equals
`‖S.starProjection ψ‖ ^ 2`. -/
theorem expectationValue_starProjection (S : Submodule ℂ H) (ψ : H) :
    expectationValue S.starProjection.toLinearMap ψ = ‖S.starProjection ψ‖ ^ 2 := by
  have hidem : S.starProjection (S.starProjection ψ) = S.starProjection ψ :=
    Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem S ψ)
  rw [expectationValue_apply]
  change (⟪ψ, S.starProjection ψ⟫_ℂ).re = _
  rw [← hidem, ← Submodule.inner_starProjection_left_eq_right S ψ (S.starProjection ψ),
    hidem, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- Every orthogonal projection `S.starProjection` onto `S ≤ H` is positive semidefinite. -/
theorem starProjection_isPositive (S : Submodule ℂ H) :
    S.starProjection.toLinearMap.IsPositive := by
  rw [isPositive_iff_isSymmetric_and_expectationValue_nonneg]
  refine ⟨fun x y ↦ Submodule.inner_starProjection_left_eq_right S x y, fun ψ ↦ ?_⟩
  rw [expectationValue_starProjection]
  exact sq_nonneg _

end FiniteDimensionalProjection

end PositiveKernel

section LocalTerm

/-- Every linear operator on `Qubits n` acts on `Finset.univ`. -/
theorem actsOn_univ {n : ℕ} (A : Qubits n →ₗ[ℂ] Qubits n) : ActsOn Finset.univ A := by
  rw [actsOn_iff]
  refine ⟨n, Function.Embedding.refl (Fin n), A, Finset.subset_univ _, ?_⟩
  ext ψ x
  rw [liftLocalOp_apply]
  have hpatch : ∀ y : Fin n → Bool, patchBits (Function.Embedding.refl (Fin n)) x y = y :=
    fun y ↦ funext fun r ↦ patchBits_apply_emb (Function.Embedding.refl (Fin n)) x y r
  have hrepr : ∑ y : Fin n → Bool, ψ.ofLp y • ket y = ψ := by
    ext z
    simp [WithLp.ofLp_sum, ket_apply]
  rw [← inner_ket_left_cslib]
  conv_lhs => rw [← hrepr]
  simp only [hpatch, map_sum, map_smul, inner_sum, inner_smul_right, mul_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

/-- A normalized positive semidefinite local interaction term on `n` qubits with explicit support
`support ⊆ Fin n`, satisfying `0 ≤ op` and `opNorm op ≤ 1`. -/
@[ext]
structure LocalTerm (n : ℕ) where
  /-- The underlying linear operator on `Qubits n`. -/
  op : Qubits n →ₗ[ℂ] Qubits n
  /-- The subset of qubits on which `op` acts nontrivially. -/
  support : Finset (Fin n)
  /-- Witness that `op` acts within `support`. -/
  actsOn : ActsOn support op
  /-- Positive semidefiniteness `0 ≤ op` in the Loewner order. -/
  isPositive : op.IsPositive
  /-- Normalization bound `opNorm op ≤ 1`. -/
  opNorm_le_one : opNorm op ≤ 1

namespace LocalTerm

/-- Every local term operator is symmetric (Hermitian). -/
theorem isSymmetric {n : ℕ} (t : LocalTerm n) : t.op.IsSymmetric :=
  t.isPositive.isSymmetric

/-- Every local term has non-negative expectation value in all states. -/
theorem expectationValue_nonneg {n : ℕ} (t : LocalTerm n) (ψ : Qubits n) :
    0 ≤ expectationValue t.op ψ :=
  expectationValue_nonneg_of_isPositive t.isPositive ψ

/-- Upper bound `⟨t.op⟩_ψ ≤ ‖ψ‖ ^ 2` from `opNorm t.op ≤ 1`. -/
theorem expectationValue_le_norm_sq {n : ℕ} (t : LocalTerm n) (ψ : Qubits n) :
    expectationValue t.op ψ ≤ ‖ψ‖ ^ 2 := by
  calc expectationValue t.op ψ = (⟪ψ, t.op ψ⟫_ℂ).re := expectationValue_apply t.op ψ
    _ ≤ ‖⟪ψ, t.op ψ⟫_ℂ‖ := Complex.re_le_norm _
    _ ≤ opNorm t.op * ‖ψ‖ * ‖ψ‖ := abs_inner_le_opNorm t.op ψ ψ
    _ ≤ 1 * ‖ψ‖ * ‖ψ‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right t.opNorm_le_one (norm_nonneg ψ)) (norm_nonneg ψ)
    _ = ‖ψ‖ ^ 2 := by ring

/-- Every local term satisfies `t.op ≤ id` in the Loewner order (`id - t.op` is positive). -/
theorem op_le_id {n : ℕ} (t : LocalTerm n) : (LinearMap.id - t.op).IsPositive := by
  rw [isPositive_iff_isSymmetric_and_expectationValue_nonneg]
  refine ⟨LinearMap.IsSymmetric.id.sub t.isSymmetric, fun ψ ↦ ?_⟩
  rw [expectationValue_sub, expectationValue_id, sub_nonneg]
  exact t.expectationValue_le_norm_sq ψ

/-- Package any positive semidefinite operator `A` on `Qubits n` with `opNorm A ≤ 1` as a
`LocalTerm n` supported on `Finset.univ`. -/
noncomputable def ofOp {n : ℕ} (A : Qubits n →ₗ[ℂ] Qubits n)
    (hpos : A.IsPositive) (hnorm : opNorm A ≤ 1) : LocalTerm n where
  op := A
  support := Finset.univ
  actsOn := actsOn_univ A
  isPositive := hpos
  opNorm_le_one := hnorm

/-- Operator of `LocalTerm.ofOp`. -/
@[simp]
theorem ofOp_op {n : ℕ} (A : Qubits n →ₗ[ℂ] Qubits n) (hpos : A.IsPositive)
    (hnorm : opNorm A ≤ 1) : (ofOp A hpos hnorm).op = A := by
  unfold ofOp
  rfl

/-- Support of `LocalTerm.ofOp`. -/
@[simp]
theorem ofOp_support {n : ℕ} (A : Qubits n →ₗ[ℂ] Qubits n) (hpos : A.IsPositive)
    (hnorm : opNorm A ≤ 1) : (ofOp A hpos hnorm).support = Finset.univ := by
  unfold ofOp
  rfl

/-- The orthogonal projection onto `S ≤ Qubits n` as a `LocalTerm n` on `Finset.univ`. -/
noncomputable def ofSubmodule {n : ℕ} (S : Submodule ℂ (Qubits n)) : LocalTerm n :=
  ofOp S.starProjection.toLinearMap (starProjection_isPositive S) (opNorm_starProjection_le_one S)

/-- Operator of `LocalTerm.ofSubmodule`. -/
@[simp]
theorem ofSubmodule_op {n : ℕ} (S : Submodule ℂ (Qubits n)) :
    (ofSubmodule S).op = S.starProjection.toLinearMap := by
  unfold ofSubmodule
  exact ofOp_op _ _ _

/-- Support of `LocalTerm.ofSubmodule`. -/
@[simp]
theorem ofSubmodule_support {n : ℕ} (S : Submodule ℂ (Qubits n)) :
    (ofSubmodule S).support = Finset.univ := by
  unfold ofSubmodule
  exact ofOp_support _ _ _

/-- Scale a `LocalTerm` by a real scalar `c ∈ [0, 1]`, preserving its `support`. -/
noncomputable def scale {n : ℕ} {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (t : LocalTerm n) :
    LocalTerm n where
  op := (c : ℂ) • t.op
  support := t.support
  actsOn := actsOn_smul (c : ℂ) t.actsOn
  isPositive := by
    rw [isPositive_iff_isSymmetric_and_expectationValue_nonneg]
    refine ⟨t.isSymmetric.smul (Complex.conj_ofReal c), fun ψ ↦ ?_⟩
    rw [expectationValue_real_smul]
    exact mul_nonneg hc0 (t.expectationValue_nonneg ψ)
  opNorm_le_one := by
    rw [opNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc0]
    exact (mul_le_mul hc1 t.opNorm_le_one (opNorm_nonneg t.op) zero_le_one).trans_eq (one_mul 1)

/-- Operator of `LocalTerm.scale`. -/
@[simp]
theorem scale_op {n : ℕ} {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (t : LocalTerm n) :
    (scale hc0 hc1 t).op = (c : ℂ) • t.op := by
  unfold scale
  rfl

/-- Support of `LocalTerm.scale`. -/
@[simp]
theorem scale_support {n : ℕ} {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (t : LocalTerm n) :
    (scale hc0 hc1 t).support = t.support := by
  unfold scale
  rfl

/-- Tensor a `LocalTerm n` on the right with `LinearMap.id` on `Qubits m`. -/
noncomputable def tensorLeft {n : ℕ} (m : ℕ) (t : LocalTerm n) : LocalTerm (n + m) where
  op := tensorOp t.op LinearMap.id
  support := t.support.map (Fin.castAddEmb m)
  actsOn := by
    simpa [Finset.map_eq_image] using actsOn_tensorOp t.actsOn (actsOn_id (∅ : Finset (Fin m)))
  isPositive := tensorOp_isPositive t.isPositive
    ((isPositive_iff_isSymmetric_and_expectationValue_nonneg _).mpr
      ⟨LinearMap.IsSymmetric.id, fun ψ ↦ by rw [expectationValue_id]; exact sq_nonneg _⟩)
  opNorm_le_one := (opNorm_tensorOp_le _ _).trans <|
    (mul_le_mul t.opNorm_le_one opNorm_id_le_one (opNorm_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- Operator of `LocalTerm.tensorLeft`. -/
@[simp]
theorem tensorLeft_op {n : ℕ} (m : ℕ) (t : LocalTerm n) :
    (tensorLeft m t).op = tensorOp t.op LinearMap.id := by
  unfold tensorLeft
  rfl

/-- Support of `LocalTerm.tensorLeft`. -/
@[simp]
theorem tensorLeft_support {n : ℕ} (m : ℕ) (t : LocalTerm n) :
    (tensorLeft m t).support = t.support.map (Fin.castAddEmb m) := by
  unfold tensorLeft
  rfl

/-- Tensor `LinearMap.id` on `Qubits n` on the left with a `LocalTerm m`. -/
noncomputable def tensorRight {m : ℕ} (n : ℕ) (t : LocalTerm m) : LocalTerm (n + m) where
  op := tensorOp LinearMap.id t.op
  support := t.support.map (Fin.natAddEmb n)
  actsOn := by
    simpa [Finset.map_eq_image] using actsOn_tensorOp (actsOn_id (∅ : Finset (Fin n))) t.actsOn
  isPositive := tensorOp_isPositive
    ((isPositive_iff_isSymmetric_and_expectationValue_nonneg _).mpr
      ⟨LinearMap.IsSymmetric.id, fun ψ ↦ by rw [expectationValue_id]; exact sq_nonneg _⟩)
    t.isPositive
  opNorm_le_one := (opNorm_tensorOp_le _ _).trans <|
    (mul_le_mul opNorm_id_le_one t.opNorm_le_one (opNorm_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- Operator of `LocalTerm.tensorRight`. -/
@[simp]
theorem tensorRight_op {m : ℕ} (n : ℕ) (t : LocalTerm m) :
    (tensorRight n t).op = tensorOp LinearMap.id t.op := by
  unfold tensorRight
  rfl

/-- Support of `LocalTerm.tensorRight`. -/
@[simp]
theorem tensorRight_support {m : ℕ} (n : ℕ) (t : LocalTerm m) :
    (tensorRight n t).support = t.support.map (Fin.natAddEmb n) := by
  unfold tensorRight
  rfl

/-- Tensor product `t₁ ⊗ t₂` of `t₁ : LocalTerm n` and `t₂ : LocalTerm m`. -/
noncomputable def tensorProd {n m : ℕ} (t₁ : LocalTerm n) (t₂ : LocalTerm m) :
    LocalTerm (n + m) where
  op := tensorOp t₁.op t₂.op
  support := t₁.support.map (Fin.castAddEmb m) ∪ t₂.support.map (Fin.natAddEmb n)
  actsOn := by simpa [Finset.map_eq_image] using actsOn_tensorOp t₁.actsOn t₂.actsOn
  isPositive := tensorOp_isPositive t₁.isPositive t₂.isPositive
  opNorm_le_one := (opNorm_tensorOp_le _ _).trans <|
    (mul_le_mul t₁.opNorm_le_one t₂.opNorm_le_one (opNorm_nonneg _) zero_le_one).trans_eq
      (one_mul 1)

/-- Operator of `LocalTerm.tensorProd`. -/
@[simp]
theorem tensorProd_op {n m : ℕ} (t₁ : LocalTerm n) (t₂ : LocalTerm m) :
    (tensorProd t₁ t₂).op = tensorOp t₁.op t₂.op := by
  unfold tensorProd
  rfl

/-- Support of `LocalTerm.tensorProd`. -/
@[simp]
theorem tensorProd_support {n m : ℕ} (t₁ : LocalTerm n) (t₂ : LocalTerm m) :
    (tensorProd t₁ t₂).support =
      t₁.support.map (Fin.castAddEmb m) ∪ t₂.support.map (Fin.natAddEmb n) := by
  unfold tensorProd
  rfl

/-- Local terms with disjoint supports commute. -/
theorem commute_of_disjoint_support {n : ℕ} {t₁ t₂ : LocalTerm n}
    (hdisj : Disjoint t₁.support t₂.support) : Commute t₁.op t₂.op :=
  actsOn_commute_of_disjoint hdisj t₁.actsOn t₂.actsOn

end LocalTerm

end LocalTerm

section LocalHamiltonian

/-- An `n`-qubit local Hamiltonian represented by an explicit list of normalized positive
semidefinite local terms. -/
@[ext]
structure LocalHamiltonian (n : ℕ) where
  /-- The ordered list of local interaction terms of the Hamiltonian. -/
  terms : List (LocalTerm n)

namespace LocalHamiltonian

/-- The total Hamiltonian operator `∑_{t ∈ terms} t.op` on `Qubits n`. -/
noncomputable def op {n : ℕ} (H : LocalHamiltonian n) : Qubits n →ₗ[ℂ] Qubits n :=
  (H.terms.map LocalTerm.op).sum

/-- Sum expansion of `LocalHamiltonian.op` over `H.terms`. -/
theorem op_eq_sum_map {n : ℕ} (H : LocalHamiltonian n) :
    H.op = (H.terms.map LocalTerm.op).sum := by
  unfold op
  rfl

/-- Operator of the empty `LocalHamiltonian`. -/
@[simp]
theorem op_nil {n : ℕ} : (⟨[]⟩ : LocalHamiltonian n).op = 0 := by
  unfold op
  rfl

/-- Operator of a cons-constructed `LocalHamiltonian`. -/
@[simp]
theorem op_cons {n : ℕ} (t : LocalTerm n) (ts : List (LocalTerm n)) :
    (⟨t :: ts⟩ : LocalHamiltonian n).op = t.op + (⟨ts⟩ : LocalHamiltonian n).op := by
  simp [op]

/-- Operator of an appended `LocalHamiltonian`. -/
@[simp]
theorem op_append {n : ℕ} (ts₁ ts₂ : List (LocalTerm n)) :
    (⟨ts₁ ++ ts₂⟩ : LocalHamiltonian n).op =
      (⟨ts₁⟩ : LocalHamiltonian n).op + (⟨ts₂⟩ : LocalHamiltonian n).op := by
  simp [op]

/-- The expectation value of `H.op` equals the sum of the term expectation values. -/
theorem expectationValue_eq_sum {n : ℕ} (H : LocalHamiltonian n) (ψ : Qubits n) :
    expectationValue H.op ψ = (H.terms.map fun t ↦ expectationValue t.op ψ).sum := by
  obtain ⟨ts⟩ := H
  induction ts with
  | nil => simp
  | cons t ts ih => rw [op_cons, expectationValue_add, List.map_cons, List.sum_cons, ih]

/-- Every `LocalHamiltonian` operator is positive semidefinite. -/
theorem isPositive {n : ℕ} (H : LocalHamiltonian n) : H.op.IsPositive := by
  rw [isPositive_iff_isSymmetric_and_expectationValue_nonneg]
  refine ⟨?_, fun ψ ↦ ?_⟩
  · obtain ⟨ts⟩ := H
    induction ts with
    | nil =>
      rw [op_nil]
      exact fun _ _ ↦ by simp
    | cons t ts ih =>
      rw [op_cons]
      exact t.isSymmetric.add ih
  · rw [H.expectationValue_eq_sum]
    exact List.sum_nonneg fun x hx ↦ by
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
      exact t.expectationValue_nonneg ψ

/-- Every `LocalHamiltonian` operator is symmetric (Hermitian). -/
theorem isSymmetric {n : ℕ} (H : LocalHamiltonian n) : H.op.IsSymmetric :=
  H.isPositive.isSymmetric

/-- Every `LocalHamiltonian` has non-negative expectation value in all states. -/
theorem expectationValue_nonneg {n : ℕ} (H : LocalHamiltonian n) (ψ : Qubits n) :
    0 ≤ expectationValue H.op ψ :=
  expectationValue_nonneg_of_isPositive H.isPositive ψ

/-- The expectation value of `H.op` in `ψ` vanishes iff every term's expectation value vanishes. -/
theorem expectationValue_eq_zero_iff {n : ℕ} (H : LocalHamiltonian n) (ψ : Qubits n) :
    expectationValue H.op ψ = 0 ↔ ∀ t ∈ H.terms, expectationValue t.op ψ = 0 := by
  obtain ⟨ts⟩ := H
  induction ts with
  | nil => simp
  | cons t ts ih =>
    rw [op_cons, expectationValue_add,
      add_eq_zero_iff_of_nonneg (t.expectationValue_nonneg ψ) (expectationValue_nonneg ⟨ts⟩ ψ),
      ih, List.forall_mem_cons]

/-- Triangle-inequality bound `opNorm H.op ≤ H.terms.length`. -/
theorem opNorm_le_length {n : ℕ} (H : LocalHamiltonian n) : opNorm H.op ≤ H.terms.length := by
  obtain ⟨ts⟩ := H
  induction ts with
  | nil => simp
  | cons t ts ih =>
    rw [op_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    exact (opNorm_add_le _ _).trans (by linarith [t.opNorm_le_one])

/-- A `LocalHamiltonian` is `k`-local if every term's support has cardinality at most `k`. -/
@[expose]
def IsKLocal {n : ℕ} (k : ℕ) (H : LocalHamiltonian n) : Prop :=
  ∀ t ∈ H.terms, t.support.card ≤ k

/-- Characterization of `IsKLocal` by term support cardinalities. -/
theorem isKLocal_iff {n : ℕ} (k : ℕ) (H : LocalHamiltonian n) :
    H.IsKLocal k ↔ ∀ t ∈ H.terms, t.support.card ≤ k :=
  Iff.rfl

/-- Locality monotonicity of `LocalHamiltonian.IsKLocal`. -/
theorem IsKLocal.mono {n k₁ k₂ : ℕ} {H : LocalHamiltonian n}
    (hk : k₁ ≤ k₂) (hH : H.IsKLocal k₁) : H.IsKLocal k₂ :=
  fun t ht ↦ (hH t ht).trans hk

/-- Every term of a `k`-local Hamiltonian satisfies `IsLocalOp k`. -/
theorem IsKLocal.isLocalOp_term {n k : ℕ} {H : LocalHamiltonian n}
    (hH : H.IsKLocal k) {t : LocalTerm n} (ht : t ∈ H.terms) : IsLocalOp k t.op :=
  (isLocalOp_iff k t.op).mpr ⟨t.support, hH t ht, t.actsOn⟩

/-- A `LocalHamiltonian` is `(k, l)`-local (`IsKLInteraction k l`) if it is `k`-local and each
qubit `j : Fin n` belongs to the support of at most `l` terms in `H.terms`. -/
@[expose]
def IsKLInteraction {n : ℕ} (k l : ℕ) (H : LocalHamiltonian n) : Prop :=
  H.IsKLocal k ∧ ∀ j : Fin n, (H.terms.filter fun t ↦ decide (j ∈ t.support)).length ≤ l

/-- Characterization of `IsKLInteraction` by term locality and per-qubit degree. -/
theorem isKLInteraction_iff {n : ℕ} (k l : ℕ) (H : LocalHamiltonian n) :
    H.IsKLInteraction k l ↔
      H.IsKLocal k ∧ ∀ j : Fin n, (H.terms.filter fun t ↦ decide (j ∈ t.support)).length ≤ l :=
  Iff.rfl

/-- Every `(k, l)`-local Hamiltonian is `k`-local. -/
theorem IsKLInteraction.isKLocal {n k l : ℕ} {H : LocalHamiltonian n}
    (hH : H.IsKLInteraction k l) : H.IsKLocal k :=
  hH.1

/-- Parameter monotonicity of `LocalHamiltonian.IsKLInteraction`. -/
theorem IsKLInteraction.mono {n k₁ k₂ l₁ l₂ : ℕ} {H : LocalHamiltonian n}
    (hk : k₁ ≤ k₂) (hl : l₁ ≤ l₂) (hH : H.IsKLInteraction k₁ l₁) : H.IsKLInteraction k₂ l₂ :=
  ⟨hH.1.mono hk, fun j ↦ (hH.2 j).trans hl⟩

/-- A `LocalHamiltonian` is commuting if all pairs of terms in `H.terms` commute. -/
@[expose]
def IsCommuting {n : ℕ} (H : LocalHamiltonian n) : Prop :=
  ∀ t₁ ∈ H.terms, ∀ t₂ ∈ H.terms, Commute t₁.op t₂.op

/-- Characterization of `IsCommuting` by pairwise term commutativity. -/
theorem isCommuting_iff {n : ℕ} (H : LocalHamiltonian n) :
    H.IsCommuting ↔ ∀ t₁ ∈ H.terms, ∀ t₂ ∈ H.terms, Commute t₁.op t₂.op :=
  Iff.rfl

/-- A `LocalHamiltonian` is `a`-layered if its indexed terms can be partitioned into `a` layers
within each of which all terms commute pairwise. -/
@[expose]
def IsLayered {n : ℕ} (a : ℕ) (H : LocalHamiltonian n) : Prop :=
  ∃ c : Fin H.terms.length → Fin a,
    ∀ i j : Fin H.terms.length, c i = c j → Commute H.terms[i].op H.terms[j].op

/-- Characterization of `IsLayered` by a coloring into commuting layers. -/
theorem isLayered_iff {n : ℕ} (a : ℕ) (H : LocalHamiltonian n) :
    H.IsLayered a ↔ ∃ c : Fin H.terms.length → Fin a,
      ∀ i j : Fin H.terms.length, c i = c j → Commute H.terms[i].op H.terms[j].op :=
  Iff.rfl

/-- Layer-count monotonicity of `LocalHamiltonian.IsLayered`. -/
theorem IsLayered.mono {n a₁ a₂ : ℕ} {H : LocalHamiltonian n}
    (ha : a₁ ≤ a₂) (hH : H.IsLayered a₁) : H.IsLayered a₂ := by
  obtain ⟨c, hc⟩ := hH
  exact ⟨fun i ↦ Fin.castLE ha (c i), fun i j hij ↦ hc i j (Fin.castLE_inj.mp hij)⟩

/-- A `LocalHamiltonian` is `1`-layered if and only if it is commuting. -/
theorem isLayered_one_iff_isCommuting {n : ℕ} (H : LocalHamiltonian n) :
    H.IsLayered 1 ↔ H.IsCommuting := by
  refine ⟨fun ⟨c, hc⟩ t₁ ht₁ t₂ ht₂ ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ht₁
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ht₂
    exact hc ⟨i, hi⟩ ⟨j, hj⟩ (Subsingleton.elim _ _)
  · exact ⟨fun _ ↦ 0, fun i j _ ↦ h _ (List.getElem_mem i.isLt) _ (List.getElem_mem j.isLt)⟩

/-- Concatenating two commuting local Hamiltonians yields a `2`-layered local Hamiltonian. -/
theorem isLayered_two_of_append {n : ℕ} {A B : LocalHamiltonian n}
    (hA : A.IsCommuting) (hB : B.IsCommuting) :
    (⟨A.terms ++ B.terms⟩ : LocalHamiltonian n).IsLayered 2 := by
  refine ⟨fun i ↦ if (i : ℕ) < A.terms.length then 0 else 1, fun i j hij ↦ ?_⟩
  by_cases hi : (i : ℕ) < A.terms.length <;> by_cases hj : (j : ℕ) < A.terms.length
  · change Commute (A.terms ++ B.terms)[(i : ℕ)].op (A.terms ++ B.terms)[(j : ℕ)].op
    rw [List.getElem_append_left hi, List.getElem_append_left hj]
    exact hA _ (List.getElem_mem hi) _ (List.getElem_mem hj)
  · simp [hi, hj] at hij
  · simp [hi, hj] at hij
  · have hi' : A.terms.length ≤ (i : ℕ) := Nat.not_lt.mp hi
    have hj' : A.terms.length ≤ (j : ℕ) := Nat.not_lt.mp hj
    have hiB : (i : ℕ) - A.terms.length < B.terms.length := by
      have : (i : ℕ) < A.terms.length + B.terms.length := by simpa using i.isLt
      omega
    have hjB : (j : ℕ) - A.terms.length < B.terms.length := by
      have : (j : ℕ) < A.terms.length + B.terms.length := by simpa using j.isLt
      omega
    change Commute (A.terms ++ B.terms)[(i : ℕ)].op (A.terms ++ B.terms)[(j : ℕ)].op
    rw [List.getElem_append_right hi', List.getElem_append_right hj']
    exact hB _ (List.getElem_mem hiB) _ (List.getElem_mem hjB)

private lemma groundEnergySet_nonempty {n : ℕ} (H : LocalHamiltonian n) :
    {e : ℝ | ∃ ψ : Qubits n, ‖ψ‖ = 1 ∧ expectationValue H.op ψ = e}.Nonempty :=
  ⟨expectationValue H.op (ket fun _ ↦ false), ⟨ket fun _ ↦ false, norm_ket _, rfl⟩⟩

private lemma groundEnergySet_bddBelow {n : ℕ} (H : LocalHamiltonian n) :
    BddBelow {e : ℝ | ∃ ψ : Qubits n, ‖ψ‖ = 1 ∧ expectationValue H.op ψ = e} :=
  ⟨0, fun _ h ↦ by obtain ⟨ψ, _, rfl⟩ := h; exact H.expectationValue_nonneg ψ⟩

/-- The ground energy of `H`: infimum of `expectationValue H.op ψ` over unit states `ψ`. -/
noncomputable def groundEnergy {n : ℕ} (H : LocalHamiltonian n) : ℝ :=
  sInf {e : ℝ | ∃ ψ : Qubits n, ‖ψ‖ = 1 ∧ expectationValue H.op ψ = e}

/-- Universal lower-bound characterization of `H.groundEnergy`. -/
theorem le_groundEnergy_iff {n : ℕ} {H : LocalHamiltonian n} {β : ℝ} :
    β ≤ H.groundEnergy ↔ ∀ ψ : Qubits n, ‖ψ‖ = 1 → β ≤ expectationValue H.op ψ := by
  rw [groundEnergy, le_csInf_iff (groundEnergySet_bddBelow H) (groundEnergySet_nonempty H)]
  exact ⟨fun h ψ hψ ↦ h _ ⟨ψ, hψ, rfl⟩,
    fun h _ hmem ↦ by obtain ⟨ψ, hψ, rfl⟩ := hmem; exact h ψ hψ⟩

/-- The ground energy of every `LocalHamiltonian` is non-negative. -/
theorem groundEnergy_nonneg {n : ℕ} (H : LocalHamiltonian n) : 0 ≤ H.groundEnergy :=
  le_groundEnergy_iff.mpr fun ψ _ ↦ H.expectationValue_nonneg ψ

/-- The expectation value of `H.op` in any unit state is at least `H.groundEnergy`. -/
theorem groundEnergy_le_expectationValue {n : ℕ} (H : LocalHamiltonian n)
    {ψ : Qubits n} (hψ : ‖ψ‖ = 1) : H.groundEnergy ≤ expectationValue H.op ψ :=
  csInf_le (groundEnergySet_bddBelow H) ⟨ψ, hψ, rfl⟩

/-- If `H` admits a unit state of zero expectation value, then `H.groundEnergy = 0`. -/
theorem groundEnergy_eq_zero_of_exists_zero {n : ℕ} {H : LocalHamiltonian n}
    (h : ∃ ψ : Qubits n, ‖ψ‖ = 1 ∧ expectationValue H.op ψ = 0) :
    H.groundEnergy = 0 := by
  obtain ⟨ψ, hψ, h0⟩ := h
  exact le_antisymm (h0 ▸ H.groundEnergy_le_expectationValue hψ) H.groundEnergy_nonneg

/-- Shifting `H.op` by its ground energy produces a positive semidefinite operator. -/
theorem sub_groundEnergy_isPositive {n : ℕ} (H : LocalHamiltonian n) :
    (H.op - (H.groundEnergy : ℂ) • LinearMap.id).IsPositive :=
  isPositive_sub_smul_id_of_forall_norm_eq_one H.isSymmetric
    fun _ hψ ↦ H.groundEnergy_le_expectationValue hψ

/-- A unit state `ψ` is a ground state of `H` when `expectationValue H.op ψ = H.groundEnergy`. -/
@[expose]
def IsGroundState {n : ℕ} (H : LocalHamiltonian n) (ψ : Qubits n) : Prop :=
  ‖ψ‖ = 1 ∧ expectationValue H.op ψ = H.groundEnergy

/-- Characterization of `IsGroundState` by unit norm and minimal energy. -/
theorem isGroundState_iff {n : ℕ} (H : LocalHamiltonian n) (ψ : Qubits n) :
    H.IsGroundState ψ ↔ ‖ψ‖ = 1 ∧ expectationValue H.op ψ = H.groundEnergy :=
  Iff.rfl

/-- The ground space of `H`, defined as `ker (H.op - H.groundEnergy • id)`. -/
noncomputable def groundSpace {n : ℕ} (H : LocalHamiltonian n) : Submodule ℂ (Qubits n) :=
  LinearMap.ker (H.op - (H.groundEnergy : ℂ) • LinearMap.id)

/-- Eigenvector characterization of membership in `H.groundSpace`. -/
theorem mem_groundSpace_iff_op_eq_smul {n : ℕ} {H : LocalHamiltonian n} {ψ : Qubits n} :
    ψ ∈ H.groundSpace ↔ H.op ψ = (H.groundEnergy : ℂ) • ψ := by
  rw [groundSpace, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, sub_eq_zero]

/-- For a unit state `ψ`, membership in `H.groundSpace` is equivalent to `H.IsGroundState ψ`. -/
theorem mem_groundSpace_iff_isGroundState {n : ℕ} {H : LocalHamiltonian n}
    {ψ : Qubits n} (hψ : ‖ψ‖ = 1) : ψ ∈ H.groundSpace ↔ H.IsGroundState ψ := by
  rw [groundSpace, LinearMap.mem_ker,
    ← expectationValue_eq_zero_iff_apply_eq_zero_of_isPositive H.sub_groundEnergy_isPositive,
    expectationValue_sub, expectationValue_ofReal_smul_id, hψ, one_pow, mul_one, sub_eq_zero,
    isGroundState_iff]
  exact ⟨fun h ↦ ⟨hψ, h⟩, fun h ↦ h.2⟩

/-- Every ground state of `H` belongs to `H.groundSpace`. -/
theorem IsGroundState.mem_groundSpace {n : ℕ} {H : LocalHamiltonian n} {ψ : Qubits n}
    (h : H.IsGroundState ψ) : ψ ∈ H.groundSpace :=
  (mem_groundSpace_iff_isGroundState h.1).mpr h

/-- Any unit state with zero expectation value for `H.op` is a ground state of `H`. -/
theorem isGroundState_of_expectationValue_eq_zero {n : ℕ} {H : LocalHamiltonian n}
    {ψ : Qubits n} (hψ : ‖ψ‖ = 1) (h0 : expectationValue H.op ψ = 0) :
    H.IsGroundState ψ :=
  ⟨hψ, h0.trans (groundEnergy_eq_zero_of_exists_zero ⟨ψ, hψ, h0⟩).symm⟩

/-- Every `LocalHamiltonian` on `Qubits n` admits at least one unit-norm ground state. -/
theorem exists_isGroundState {n : ℕ} (H : LocalHamiltonian n) :
    ∃ ψ : Qubits n, H.IsGroundState ψ := by
  let d := Module.finrank ℂ (Qubits n)
  let b := H.isSymmetric.eigenvectorBasis (rfl : Module.finrank ℂ (Qubits n) = d)
  have hnt : Nontrivial (Qubits n) :=
    ⟨0, ket fun _ ↦ false, fun h ↦ by simpa [← h] using norm_ket (fun _ : Fin n ↦ false)⟩
  have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
    ⟨⟨0, Module.finrank_pos⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image Finset.univ (H.isSymmetric.eigenvalues rfl) hne
  have hb_norm : ‖b i₀‖ = 1 := b.orthonormal.1 i₀
  have hexp_i₀ : expectationValue H.op (b i₀) = H.isSymmetric.eigenvalues rfl i₀ := by
    rw [expectationValue_apply]
    change (⟪b i₀, H.op (H.isSymmetric.eigenvectorBasis rfl i₀)⟫_ℂ).re = _
    have hself : ⟪b i₀, H.isSymmetric.eigenvectorBasis rfl i₀⟫_ℂ = 1 := by
      change ⟪b i₀, b i₀⟫_ℂ = 1
      rw [inner_self_eq_norm_sq_to_K, hb_norm]
      simp
    rw [H.isSymmetric.apply_eigenvectorBasis, inner_smul_right, hself, mul_one]
    exact Complex.ofReal_re (H.isSymmetric.eigenvalues rfl i₀)
  have hle_all : H.isSymmetric.eigenvalues rfl i₀ ≤ H.groundEnergy := by
    refine le_groundEnergy_iff.mpr fun ψ hψ ↦ ?_
    have hexp_ψ : expectationValue H.op ψ =
        ∑ i : Fin d, H.isSymmetric.eigenvalues rfl i * ‖(b.repr ψ).ofLp i‖ ^ 2 := by
      rw [expectationValue_apply, ← b.repr.inner_map_map ψ (H.op ψ), PiLp.inner_apply,
        Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [H.isSymmetric.eigenvectorBasis_apply_self_apply rfl ψ i, RCLike.inner_apply]
      change ((H.isSymmetric.eigenvalues rfl i : ℂ) * (b.repr ψ).ofLp i *
          starRingEnd ℂ ((b.repr ψ).ofLp i)).re = _
      rw [mul_assoc, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
    rw [hexp_ψ]
    calc H.isSymmetric.eigenvalues rfl i₀
        = H.isSymmetric.eigenvalues rfl i₀ * ‖ψ‖ ^ 2 := by rw [hψ, one_pow, mul_one]
      _ = H.isSymmetric.eigenvalues rfl i₀ * ∑ i : Fin d, ‖(b.repr ψ).ofLp i‖ ^ 2 := by
            rw [← b.repr.norm_map ψ, EuclideanSpace.norm_sq_eq]
      _ = ∑ i : Fin d, H.isSymmetric.eigenvalues rfl i₀ * ‖(b.repr ψ).ofLp i‖ ^ 2 :=
            Finset.mul_sum _ _ _
      _ ≤ ∑ i : Fin d, H.isSymmetric.eigenvalues rfl i * ‖(b.repr ψ).ofLp i‖ ^ 2 :=
            Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_right (hi₀ i (Finset.mem_univ i)) (sq_nonneg _)
  exact ⟨b i₀, hb_norm,
    (le_antisymm (H.groundEnergy_le_expectationValue hb_norm) (hexp_i₀ ▸ hle_all)).symm⟩

private theorem exists_isLayered_two_not_isCommuting :
    ∃ H : LocalHamiltonian 2, H.IsKLInteraction 2 2 ∧ H.IsLayered 2 ∧ ¬ H.IsCommuting := by
  let PZ : Qubits 2 →ₗ[ℂ] Qubits 2 := ((1 / 2 : ℝ) : ℂ) • (LinearMap.id + pauliZOp 0)
  let PX : Qubits 2 →ₗ[ℂ] Qubits 2 := ((1 / 2 : ℝ) : ℂ) • (LinearMap.id + pauliXOp 0)
  have hpos_half : ∀ (U : Qubits 2 →ₗ[ℂ] Qubits 2),
      U.IsSymmetric → (∀ ψ, ‖U ψ‖ = ‖ψ‖) →
      (((1 / 2 : ℝ) : ℂ) • (LinearMap.id + U)).IsPositive ∧
        opNorm (((1 / 2 : ℝ) : ℂ) • (LinearMap.id + U)) ≤ 1 := fun U hSym hIso ↦ by
    have hU_norm : opNorm U ≤ 1 := (opNorm_le_iff zero_le_one).mpr fun ψ ↦ by rw [hIso, one_mul]
    refine ⟨?_, ?_⟩
    · rw [isPositive_iff_isSymmetric_and_expectationValue_nonneg]
      refine ⟨(LinearMap.IsSymmetric.id.add hSym).smul (Complex.conj_ofReal _), fun ψ ↦ ?_⟩
      rw [expectationValue_real_smul, expectationValue_add, expectationValue_id]
      have habs : |expectationValue U ψ| ≤ ‖ψ‖ ^ 2 := by
        calc |expectationValue U ψ| = |(⟪ψ, U ψ⟫_ℂ).re| := by rw [expectationValue_apply]
          _ ≤ ‖⟪ψ, U ψ⟫_ℂ‖ := Complex.abs_re_le_norm _
          _ ≤ ‖ψ‖ * ‖U ψ‖ := norm_inner_le_norm ψ (U ψ)
          _ = ‖ψ‖ ^ 2 := by rw [hIso]; ring
      linarith [(abs_le.mp habs).1]
    · rw [opNorm_smul, Complex.norm_real]
      have hhalf : ‖(1 / 2 : ℝ)‖ = 1 / 2 := by norm_num
      rw [hhalf]
      linarith [opNorm_add_le (LinearMap.id : Qubits 2 →ₗ[ℂ] Qubits 2) U,
        opNorm_id_le_one (H := Qubits 2)]
  have hZ := hpos_half (pauliZOp 0) (isSymmetric_pauliZOp 0) (norm_pauliZOp 0)
  have hX := hpos_half (pauliXOp 0) (isSymmetric_pauliXOp 0) (norm_pauliXOp 0)
  let tZ : LocalTerm 2 := LocalTerm.ofOp PZ hZ.1 hZ.2
  let tX : LocalTerm 2 := LocalTerm.ofOp PX hX.1 hX.2
  have hcommZ : (⟨[tZ]⟩ : LocalHamiltonian 2).IsCommuting := fun _ ht₁ _ ht₂ ↦ by
    rw [List.mem_singleton.mp ht₁, List.mem_singleton.mp ht₂]
  have hcommX : (⟨[tX]⟩ : LocalHamiltonian 2).IsCommuting := fun _ ht₁ _ ht₂ ↦ by
    rw [List.mem_singleton.mp ht₁, List.mem_singleton.mp ht₂]
  refine ⟨⟨[tZ, tX]⟩, ⟨?_, fun _ ↦ (List.length_filter_le _ [tZ, tX]).trans (by simp)⟩,
    isLayered_two_of_append hcommZ hcommX, fun hcomm ↦ ?_⟩
  · intro t ht
    rcases List.mem_cons.mp ht with rfl | ht'
    · simp [tZ]
    · rcases List.mem_singleton.mp ht' with rfl
      simp [tX]
  · have hc : PZ ∘ₗ PX = PX ∘ₗ PZ := hcomm tZ (by simp) tX (by simp)
    let x0 : Fin 2 → Bool := fun _ ↦ false
    let x1 : Fin 2 → Bool := Function.update x0 0 true
    have hev := congrArg (fun M ↦ (M (ket x0)).ofLp x1) hc
    have hbit : bitFlip (0 : Fin 2) x1 = x0 := by
      ext j
      fin_cases j
      · simp [x1, x0, bitFlip_same]
      · simp [x1, x0, bitFlip_ne _ (by decide : (1 : Fin 2) ≠ 0)]
    simp only [PZ, PX, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.id_apply, PiLp.smul_apply, PiLp.add_apply, pauliZOp_apply, pauliXOp_apply,
      ket_apply] at hev
    have hx10 : x1 ≠ x0 := fun h ↦ by simpa [x0, x1] using congrFun h 0
    have hx1t : x1 0 = true := rfl
    simp [hbit, hx10, hx1t] at hev

end LocalHamiltonian

end LocalHamiltonian

section KOrthogonality

/-- Two multi-qubit vectors `ψ, φ ∈ Qubits n` are `k`-orthogonal if `⟪ψ, U φ⟫_ℂ = 0` for every
`k`-local unitary `U` on `Qubits n`. -/
@[expose]
def IsKOrthogonal {n : ℕ} (k : ℕ) (ψ φ : Qubits n) : Prop :=
  IsOrthogonalRel {U | IsLocalUnitary k U} ψ φ

/-- Characterization of `IsKOrthogonal` by vanishing inner products under `k`-local unitaries. -/
theorem isKOrthogonal_iff {n : ℕ} (k : ℕ) (ψ φ : Qubits n) :
    IsKOrthogonal k ψ φ ↔
      ∀ U : Qubits n →ₗ[ℂ] Qubits n, IsLocalUnitary k U → ⟪ψ, U φ⟫_ℂ = 0 :=
  Iff.rfl

/-- Symmetry of `IsKOrthogonal`. -/
theorem isKOrthogonal_symm {n k : ℕ} {ψ φ : Qubits n} (h : IsKOrthogonal k ψ φ) :
    IsKOrthogonal k φ ψ :=
  IsOrthogonalRel.symm_of_adjoint (fun _ hU ↦ isLocalUnitary_adjoint hU) h

/-- Every pair of `k`-orthogonal vectors is orthogonal in the standard inner product. -/
theorem isKOrthogonal_inner_eq_zero {n k : ℕ} {ψ φ : Qubits n} (h : IsKOrthogonal k ψ φ) :
    ⟪ψ, φ⟫_ℂ = 0 := by
  simpa using h LinearMap.id (isLocalUnitary_id k)

/-- Antitonicity of `IsKOrthogonal` in the locality parameter `k`. -/
theorem isKOrthogonal_anti {n k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {ψ φ : Qubits n}
    (h : IsKOrthogonal k₂ ψ φ) : IsKOrthogonal k₁ ψ φ :=
  fun U hU ↦ h U ⟨hU.1, hU.2.mono hk⟩

/-- Computational basis kets `|x⟩` and `|y⟩` with Hamming distance `> k` are `k`-orthogonal. -/
theorem isKOrthogonal_ket_of_hamming_gt {n k : ℕ} {x y : Fin n → Bool}
    (hham : k < (Finset.univ.filter fun r : Fin n ↦ x r ≠ y r).card) :
    IsKOrthogonal k (ket x) (ket y) :=
  fun _ hU ↦ inner_ket_eq_zero_of_isLocalOp_of_hamming_gt hU.2 hham

/-- The 3-qubit computational basis states `|000⟩` and `|111⟩` are `2`-orthogonal. -/
theorem isKOrthogonal_two_ket_zero_ket_one_three :
    IsKOrthogonal 2 (ket (fun _ : Fin 3 ↦ false)) (ket (fun _ : Fin 3 ↦ true)) :=
  isKOrthogonal_ket_of_hamming_gt (by decide)

/-- Two subspaces `S, T ≤ Qubits n` are `k`-orthogonal if every `ψ ∈ S` and `φ ∈ T` are
`k`-orthogonal. -/
@[expose]
def IsSubspaceKOrthogonal {n : ℕ} (k : ℕ) (S T : Submodule ℂ (Qubits n)) : Prop :=
  IsSubspaceOrthogonalRel {U | IsLocalUnitary k U} S T

/-- Characterization of `IsSubspaceKOrthogonal` by pairwise `IsKOrthogonal`. -/
theorem isSubspaceKOrthogonal_iff {n : ℕ} (k : ℕ) (S T : Submodule ℂ (Qubits n)) :
    IsSubspaceKOrthogonal k S T ↔ ∀ ψ ∈ S, ∀ φ ∈ T, IsKOrthogonal k ψ φ :=
  Iff.rfl

/-- Symmetry of `IsSubspaceKOrthogonal`. -/
theorem IsSubspaceKOrthogonal.symm {n k : ℕ}
    {S T : Submodule ℂ (Qubits n)} (h : IsSubspaceKOrthogonal k S T) :
    IsSubspaceKOrthogonal k T S :=
  IsSubspaceOrthogonalRel.symm_of_adjoint (fun _ hU ↦ isLocalUnitary_adjoint hU) h

/-- Subspaces that are `k`-orthogonal are orthogonal in the standard inner product. -/
theorem IsSubspaceKOrthogonal.inner_eq_zero {n k : ℕ}
    {S T : Submodule ℂ (Qubits n)} (h : IsSubspaceKOrthogonal k S T)
    {ψ φ : Qubits n} (hψ : ψ ∈ S) (hφ : φ ∈ T) : ⟪ψ, φ⟫_ℂ = 0 :=
  IsSubspaceOrthogonalRel.inner_eq_zero (isLocalUnitary_id k) h hψ hφ

/-- Antitonicity of `IsSubspaceKOrthogonal` in `k`. -/
theorem IsSubspaceKOrthogonal.anti {n k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {S T : Submodule ℂ (Qubits n)} (h : IsSubspaceKOrthogonal k₂ S T) :
    IsSubspaceKOrthogonal k₁ S T :=
  fun ψ hψ φ hφ ↦ isKOrthogonal_anti hk (h ψ hψ φ hφ)

/-- **Hamming-Distance Subspace `k`-Orthogonality**: if `S ≤ span (ket '' A)` and
`T ≤ span (ket '' B)` where every `x ∈ A` and `y ∈ B` differ on strictly more than `k` qubits,
then `S` and `T` are `k`-orthogonal. -/
theorem isSubspaceKOrthogonal_of_span_ket_hamming_gt {n k : ℕ}
    {S T : Submodule ℂ (Qubits n)} {A B : Set (Fin n → Bool)}
    (hS : S ≤ Submodule.span ℂ (ket '' A))
    (hT : T ≤ Submodule.span ℂ (ket '' B))
    (hham : ∀ x ∈ A, ∀ y ∈ B, k < (Finset.univ.filter fun r : Fin n ↦ x r ≠ y r).card) :
    IsSubspaceKOrthogonal k S T := by
  intro ψ hψ φ hφ U hU
  refine Submodule.span_induction (p := fun v _ ↦ ⟪v, U φ⟫_ℂ = 0) ?_ (by simp)
    (fun v₁ v₂ _ _ ih₁ ih₂ ↦ by rw [inner_add_left, ih₁, ih₂, add_zero])
    (fun c v _ ih ↦ by rw [inner_smul_left, ih, mul_zero]) (hS hψ)
  rintro _ ⟨x, hx, rfl⟩
  refine Submodule.span_induction (p := fun w _ ↦ ⟪ket x, U w⟫_ℂ = 0)
    ?_ (by simp)
    (fun w₁ w₂ _ _ ih₁ ih₂ ↦ by rw [map_add, inner_add_right, ih₁, ih₂, add_zero])
    (fun c w _ ih ↦ by rw [map_smul, inner_smul_right, ih, mul_zero]) (hT hφ)
  rintro _ ⟨y, hy, rfl⟩
  exact isKOrthogonal_ket_of_hamming_gt (hham x hx y hy) U hU

end KOrthogonality

section LocalTraversal

/-- **`k`-Local Small Projection Lemma**: for `k`-orthogonal subspaces `S, T ≤ Qubits n` and a
sequence `U` of `k`-local unitaries starting from a unit vector `ψ₀ ∈ S` whose intermediate states
leak by at most `ζ` outside `S ⊕ T`, every step `i` satisfies `‖Π_T ψ_i‖ ≤ i * ζ` and
`1 - (i + 1) * ζ ≤ ‖Π_S ψ_i‖`. -/
theorem small_projection_lemma_local {n k m : ℕ}
    {S T : Submodule ℂ (Qubits n)} (hST : IsSubspaceKOrthogonal k S T)
    {U : Fin m → (Qubits n →ₗ[ℂ] Qubits n)} (hU : ∀ j, IsLocalUnitary k (U j))
    {ψ₀ : Qubits n} (hψ₀_mem : ψ₀ ∈ S) (hψ₀_norm : ‖ψ₀‖ = 1)
    {ζ : ℝ} (hζ : 0 ≤ ζ)
    (hLeak : ∀ i : Fin m,
      ‖(ContinuousLinearMap.id ℂ (Qubits n) - S.starProjection - T.starProjection)
        (applySeq U ψ₀ i.succ)‖ ≤ ζ)
    (i : Fin (m + 1)) :
    ‖T.starProjection (applySeq U ψ₀ i)‖ ≤ (i : ℝ) * ζ ∧
      1 - ((i : ℝ) + 1) * ζ ≤ ‖S.starProjection (applySeq U ψ₀ i)‖ :=
  small_projection_lemma_of_id_mem (isLocalUnitary_id k) hST.symm
    hU (fun j v ↦ (hU j).1.norm_map v) hψ₀_mem hψ₀_norm hζ hLeak i

/-- **`k`-Local Modified Traversal Lemma**: if `S, T ≤ U` are `k`-orthogonal subspaces and `U, V`
are `k`-orthogonal subspaces on `Qubits n`, then any sequence `W` of `m` `k`-local unitaries
mapping a unit vector `ψ₀ ∈ S` within distance `ε ≤ 1` of a unit vector `φ ∈ T` with leakage at
most `δ` outside `U ⊕ V` must visit an intermediate state `ψ_{i+1}` with
`((1 - ε) / m) ^ 2 - 2 * (m + 1) * δ ≤ ‖(Π_U - (Π_S + Π_T)) ψ_{i+1}‖ ^ 2`. -/
theorem modified_traversal_lemma_local {n k m : ℕ}
    {S T U V : Submodule ℂ (Qubits n)}
    (hSU : S ≤ U) (hTU : T ≤ U)
    (hST : IsSubspaceKOrthogonal k S T) (hUV : IsSubspaceKOrthogonal k U V)
    {W : Fin m → (Qubits n →ₗ[ℂ] Qubits n)} (hW : ∀ j, IsLocalUnitary k (W j))
    {ψ₀ φ : Qubits n} (hψ₀_mem : ψ₀ ∈ S) (hψ₀_norm : ‖ψ₀‖ = 1)
    (hφ_mem : φ ∈ T) (hφ_norm : ‖φ‖ = 1)
    {ε δ : ℝ} (hε₁ : ε ≤ 1) (hδ : 0 ≤ δ)
    (hclose : ‖φ - applySeq W ψ₀ (Fin.last m)‖ ≤ ε)
    (hLeak : ∀ i : Fin m,
      ‖(ContinuousLinearMap.id ℂ (Qubits n) - U.starProjection - V.starProjection)
        (applySeq W ψ₀ i.succ)‖ ≤ δ) :
    ∃ i : Fin m,
      ((1 - ε) / (m : ℝ)) ^ 2 - 2 * ((m : ℝ) + 1) * δ ≤
        ‖(U.starProjection - (S.starProjection + T.starProjection))
          (applySeq W ψ₀ i.succ)‖ ^ 2 :=
  modified_traversal_lemma hSU hTU
    (fun _ hu _ hv ↦ hST.inner_eq_zero hu hv)
    (fun _ hu _ hv ↦ hUV.inner_eq_zero hu hv)
    hST.symm hUV.symm
    hW (fun j v ↦ (hW j).1.norm_map v) hψ₀_mem hψ₀_norm hφ_mem hφ_norm hε₁ hδ hclose hLeak

end LocalTraversal

end PaperLib.Quantum
