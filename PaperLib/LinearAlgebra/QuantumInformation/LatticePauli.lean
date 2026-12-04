module

public import PaperLib.InformationTheory.Quantum.PauliString
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Real.Sqrt
public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.LocalAlgebra

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Lattice Pauli Operators, Local Frames, and Product-State Matrix Elements

This module develops multi-qubit Pauli operators on arbitrary finite subsets $\Lambda$ of a lattice
$L$, reusing `PaperLib.QuantumInformation.SinglePauli`, `PaperLib.QuantumInformation.PauliString`,
and the local spin-algebra embeddings and conditional expectations of
`TauCeti.Analysis.CStarAlgebra.QuantumSpin.LocalAlgebra`.

It constructs the matrix representation of single-qubit and multi-qubit Pauli strings on
$\mathbb{C}^{\Lambda \to \mathrm{Fin}\,2}$, proves Hermiticity, unitarity, trace orthogonality,
unit $L^2$-operator norm, compatibility with local-algebra inclusions and conditional expectations,
and develops signed local Pauli frames (`signedPauliMatrix`, `excitationProjector`, `frameKet`,
`framePauliX`, `framePauliY`, `frameRaisingOp`), product states (`productKet`), matrix elements
(`braKet`), and the Walsh-type matrix-element formulas for ground and single-defect frame states.
All results are proved under standard Lean axioms.

## Main declarations

- `PaperLib.QuantumInformation.SinglePauli.toMatrix`, `PaperLib.QuantumInformation.PauliAxis`:
  complex $2 \times 2$ Pauli matrices, non-identity Pauli axes, Hermiticity, unitarity, trace
  orthogonality, and unit $L^2$-operator norm.
- `PaperLib.QuantumInformation.pauliSupport`, `PaperLib.QuantumInformation.pauliMatrix`,
  `PaperLib.QuantumInformation.sitePauliMatrix`, `PaperLib.QuantumInformation.siteOp`:
  multi-qubit Pauli operators on finite site sets $\Lambda \subseteq L$, support sets,
  single-site embeddings, Hermiticity, unitarity, trace orthogonality, unit $L^2$-operator norm,
  and compatibility with `TauCeti.QuantumSpin.inclusion` and `TauCeti.QuantumSpin.expectation`.
- `PaperLib.QuantumInformation.signedPauliMatrix`,
  `PaperLib.QuantumInformation.excitationProjector`,
  `PaperLib.QuantumInformation.frameKet`, `PaperLib.QuantumInformation.framePauliX`,
  `PaperLib.QuantumInformation.framePauliY`, `PaperLib.QuantumInformation.frameRaisingOp`:
  signed single-qubit Pauli frames, orthogonal excitation projectors, explicit orthonormal
  eigenbases, left-handed frame $Y$ operators ($\tau_x \tau_y = -i \tau_z$), and raising
  operators $\tau_+ = \tau_x + i \tau_y = 2|\varphi_1\rangle\langle\varphi_0|$ of norm $2$.
- `PaperLib.QuantumInformation.productKet`, `PaperLib.QuantumInformation.braKet`,
  `PaperLib.QuantumInformation.frameProductKet`, `PaperLib.QuantumInformation.frameGroundKet`,
  `PaperLib.QuantumInformation.frameDefectKet`:
  product states, matrix-element pairings, $L^2$-operator norm bounds, factorization on Pauli
  strings and single-site operators, and Walsh matrix-element formulas for ground and
  single-defect frame states.
-/

public section

namespace PaperLib.QuantumInformation

open scoped Matrix ComplexConjugate

open scoped Matrix.Norms.L2Operator in
private lemma norm_eq_one_of_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    ‖U‖ = 1 := by
  have hsq : ‖U‖ * ‖U‖ = 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self]
    have hmul : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hU
    rw [hmul]
    have hone : (1 : Matrix n n ℂ) = Matrix.diagonal (fun _ : n ↦ (1 : ℂ)) := by
      ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply]
    rw [hone, Matrix.l2_opNorm_diagonal, pi_norm_const]
    simp
  nlinarith [norm_nonneg U]

/-! ### Single-qubit Pauli matrices and axes -/

section SingleQubit

namespace SinglePauli

/-- The standard $2 \times 2$ complex Pauli matrix associated to a single-qubit Pauli letter
($I, X, Z, Y$). -/
def toMatrix : SinglePauli → Matrix (Fin 2) (Fin 2) ℂ
  | .I => 1
  | .X => Matrix.of fun i j ↦ if i = j then 0 else 1
  | .Z => Matrix.of fun i j ↦ if i = j then (if i = 0 then 1 else -1) else 0
  | .Y => Matrix.of fun i j ↦ if i = j then 0 else (if i = 0 then -Complex.I else Complex.I)

/-- Unfolding formula for `SinglePauli.toMatrix`. -/
theorem toMatrix_def (p : SinglePauli) :
    p.toMatrix =
      match p with
      | .I => 1
      | .X => Matrix.of fun i j ↦ if i = j then 0 else 1
      | .Z => Matrix.of fun i j ↦ if i = j then (if i = 0 then 1 else -1) else 0
      | .Y => Matrix.of fun i j ↦
          if i = j then 0 else (if i = 0 then -Complex.I else Complex.I) := by
  cases p <;> rfl

@[simp]
theorem toMatrix_I : SinglePauli.I.toMatrix = 1 := by rfl

@[simp]
theorem toMatrix_X_apply (i j : Fin 2) :
    SinglePauli.X.toMatrix i j = if i = j then 0 else 1 := by rfl

@[simp]
theorem toMatrix_Z_apply (i j : Fin 2) :
    SinglePauli.Z.toMatrix i j = if i = j then (if i = 0 then 1 else -1) else 0 := by rfl

@[simp]
theorem toMatrix_Y_apply (i j : Fin 2) :
    SinglePauli.Y.toMatrix i j =
      if i = j then 0 else (if i = 0 then -Complex.I else Complex.I) := by rfl

/-- Every single-qubit Pauli matrix is Hermitian. -/
theorem isHermitian_toMatrix (p : SinglePauli) : p.toMatrix.IsHermitian := by
  ext i j
  cases p <;> fin_cases i <;> fin_cases j <;> simp

@[simp]
theorem toMatrix_conjTranspose (p : SinglePauli) : p.toMatrixᴴ = p.toMatrix :=
  isHermitian_toMatrix p

/-- Every single-qubit Pauli matrix squares to the identity matrix. -/
@[simp]
theorem toMatrix_mul_self (p : SinglePauli) : p.toMatrix * p.toMatrix = 1 := by
  ext i j
  cases p <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

/-- Every single-qubit Pauli matrix belongs to the $2 \times 2$ unitary group. -/
theorem toMatrix_mem_unitaryGroup (p : SinglePauli) :
    p.toMatrix ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, toMatrix_conjTranspose,
    toMatrix_mul_self]

/-- The trace of a single-qubit Pauli matrix is $2$ for $I$ and $0$ for $X, Y, Z$. -/
theorem trace_toMatrix (p : SinglePauli) :
    p.toMatrix.trace = if p = .I then 2 else 0 := by
  cases p <;> simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]

/-- Hilbert–Schmidt orthogonality of the single-qubit Pauli matrices. -/
theorem trace_toMatrix_mul_toMatrix (p q : SinglePauli) :
    (p.toMatrix * q.toMatrix).trace = if p = q then 2 else 0 := by
  cases p <;> cases q <;>
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals norm_num

/-- Distinct non-identity single-qubit Pauli matrices anticommute. -/
theorem toMatrix_mul_eq_neg_mul_of_ne {p q : SinglePauli} (hp : p ≠ .I) (hq : q ≠ .I)
    (hpq : p ≠ q) : p.toMatrix * q.toMatrix = -(q.toMatrix * p.toMatrix) := by
  ext i j
  cases p <;> cases q <;> try exact absurd rfl hp
  all_goals try exact absurd rfl hq
  all_goals try exact absurd rfl hpq
  all_goals fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

open scoped Matrix.Norms.L2Operator in
/-- Every single-qubit Pauli matrix has $L^2$-operator norm equal to $1$. -/
@[simp]
theorem norm_toMatrix_eq_one (p : SinglePauli) : ‖p.toMatrix‖ = 1 :=
  norm_eq_one_of_mem_unitaryGroup (toMatrix_mem_unitaryGroup p)

end SinglePauli

/-- The three non-identity single-qubit Pauli axes $X, Y, Z$. -/
inductive PauliAxis : Type
  | X
  | Y
  | Z
  deriving DecidableEq, Repr

namespace PauliAxis

/-- Default Pauli axis (`Z`). -/
instance instInhabitedPauliAxis : Inhabited PauliAxis := ⟨.Z⟩

/-- Finite enumeration of the three Pauli axes. -/
instance instFintypePauliAxis : Fintype PauliAxis where
  elems := {.X, .Y, .Z}
  complete β := by cases β <;> simp

/-- There are exactly $3$ non-identity Pauli axes. -/
theorem card_pauliAxis : Fintype.card PauliAxis = 3 := by decide

/-- Embedding of a non-identity Pauli axis into `SinglePauli`. -/
def toSinglePauli : PauliAxis → SinglePauli
  | .X => .X
  | .Y => .Y
  | .Z => .Z

/-- Unfolding formula for `PauliAxis.toSinglePauli`. -/
theorem toSinglePauli_def (β : PauliAxis) :
    β.toSinglePauli = match β with | .X => .X | .Y => .Y | .Z => .Z := by
  cases β <;> rfl

@[simp]
theorem toSinglePauli_X : PauliAxis.X.toSinglePauli = .X := by rfl

@[simp]
theorem toSinglePauli_Y : PauliAxis.Y.toSinglePauli = .Y := by rfl

@[simp]
theorem toSinglePauli_Z : PauliAxis.Z.toSinglePauli = .Z := by rfl

/-- No Pauli axis maps to the identity letter `SinglePauli.I`. -/
@[simp]
theorem toSinglePauli_ne_I (β : PauliAxis) : β.toSinglePauli ≠ .I := by
  cases β <;> decide

/-- The embedding `PauliAxis.toSinglePauli` is injective. -/
theorem toSinglePauli_injective : Function.Injective PauliAxis.toSinglePauli := by
  intro a b h
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

end PauliAxis

end SingleQubit

/-! ### Multi-qubit Pauli operators on finite subsets of a lattice -/

section LatticeOperators

variable {L : Type*}

/-- The support of a Pauli string $p$ on a finite site set $\Lambda \subseteq L$, consisting of all
sites in $\Lambda$ where $p$ acts non-trivially. -/
def pauliSupport {Λ : Finset L} (p : PauliString Λ) : Finset L :=
  (Finset.univ.filter fun j : Λ ↦ p j ≠ .I).map ⟨Subtype.val, Subtype.val_injective⟩

/-- Unfolding formula for `pauliSupport`. -/
theorem pauliSupport_def {Λ : Finset L} (p : PauliString Λ) :
    pauliSupport p =
      (Finset.univ.filter fun j : Λ ↦ p j ≠ .I).map ⟨Subtype.val, Subtype.val_injective⟩ := by
  rfl

/-- A lattice site lies in `pauliSupport p` if and only if it belongs to `Λ` and `p` acts
non-trivially at that site. -/
theorem mem_pauliSupport_iff {Λ : Finset L} {p : PauliString Λ} {x : L} :
    x ∈ pauliSupport p ↔ ∃ hx : x ∈ Λ, p ⟨x, hx⟩ ≠ .I := by
  rw [pauliSupport_def, Finset.mem_map]
  constructor
  · rintro ⟨⟨y, hy⟩, hmem, rfl⟩
    exact ⟨hy, (Finset.mem_filter.mp hmem).2⟩
  · rintro ⟨hx, hne⟩
    exact ⟨⟨x, hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, rfl⟩

/-- A site `j : Λ` lies in `pauliSupport p` if and only if `p j ≠ .I`. -/
theorem mem_pauliSupport_coe_iff {Λ : Finset L} {p : PauliString Λ} (j : Λ) :
    (j : L) ∈ pauliSupport p ↔ p j ≠ .I := by
  rw [mem_pauliSupport_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨j.2, h⟩⟩

/-- The support of a Pauli string on $\Lambda$ is a subset of $\Lambda$. -/
theorem pauliSupport_subset {Λ : Finset L} (p : PauliString Λ) : pauliSupport p ⊆ Λ := by
  intro x hx
  exact (mem_pauliSupport_iff.mp hx).1

/-- A Pauli string has empty support if and only if it is the identity at every site. -/
theorem pauliSupport_eq_empty_iff {Λ : Finset L} (p : PauliString Λ) :
    pauliSupport p = ∅ ↔ ∀ j : Λ, p j = .I := by
  rw [Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h j
    by_contra hne
    exact h j.1 ((mem_pauliSupport_coe_iff j).mpr hne)
  · intro h x hx
    obtain ⟨hxΛ, hne⟩ := mem_pauliSupport_iff.mp hx
    exact hne (h ⟨x, hxΛ⟩)

/-- The tensor-product matrix realization of a Pauli string $p$ on a finite site set $\Lambda$,
acting on the configuration Hilbert space $\mathbb{C}^{\Lambda \to \mathrm{Fin}\,2}$. -/
def pauliMatrix (Λ : Finset L) (p : PauliString Λ) : Matrix (Λ → Fin 2) (Λ → Fin 2) ℂ :=
  Matrix.of fun σ τ ↦ ∏ j : Λ, (p j).toMatrix (σ j) (τ j)

/-- Unfolding formula for `pauliMatrix`. -/
theorem pauliMatrix_def (Λ : Finset L) (p : PauliString Λ) :
    pauliMatrix Λ p = Matrix.of fun σ τ ↦ ∏ j : Λ, (p j).toMatrix (σ j) (τ j) := by rfl

@[simp]
theorem pauliMatrix_apply (Λ : Finset L) (p : PauliString Λ) (σ τ : Λ → Fin 2) :
    pauliMatrix Λ p σ τ = ∏ j : Λ, (p j).toMatrix (σ j) (τ j) := by rfl

/-- The all-identity Pauli string acts as the identity matrix. -/
@[simp]
theorem pauliMatrix_one (Λ : Finset L) : pauliMatrix Λ (fun _ ↦ .I) = 1 := by
  ext σ τ
  rw [pauliMatrix_apply, Matrix.one_apply]
  by_cases h : σ = τ
  · subst h
    simp
  · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' h)]
    obtain ⟨j, hj⟩ : ∃ j : Λ, σ j ≠ τ j := Function.ne_iff.mp h
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    simp [hj]

/-- Every multi-qubit Pauli operator is Hermitian. -/
theorem isHermitian_pauliMatrix (Λ : Finset L) (p : PauliString Λ) :
    (pauliMatrix Λ p).IsHermitian := by
  ext σ τ
  simp only [Matrix.conjTranspose_apply, pauliMatrix_apply, star_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simpa [Matrix.conjTranspose_apply] using
    congr_fun (congr_fun (SinglePauli.isHermitian_toMatrix (p j)) (σ j)) (τ j)

@[simp]
theorem pauliMatrix_conjTranspose (Λ : Finset L) (p : PauliString Λ) :
    (pauliMatrix Λ p)ᴴ = pauliMatrix Λ p :=
  isHermitian_pauliMatrix Λ p

section LatticeInclusions

variable [DecidableEq L]

/-- Entrywise factorization of the product of two multi-qubit Pauli matrices. -/
theorem pauliMatrix_mul_apply (Λ : Finset L) (p q : PauliString Λ) (σ τ : Λ → Fin 2) :
    (pauliMatrix Λ p * pauliMatrix Λ q) σ τ =
      ∏ j : Λ, ((p j).toMatrix * (q j).toMatrix) (σ j) (τ j) := by
  rw [Matrix.mul_apply]
  simp only [pauliMatrix_apply, ← Finset.prod_mul_distrib, Matrix.mul_apply]
  exact (Fintype.prod_sum fun j r ↦ (p j).toMatrix (σ j) r * (q j).toMatrix r (τ j)).symm

/-- Every multi-qubit Pauli operator squares to the identity matrix. -/
@[simp]
theorem pauliMatrix_mul_self (Λ : Finset L) (p : PauliString Λ) :
    pauliMatrix Λ p * pauliMatrix Λ p = 1 := by
  ext σ τ
  rw [pauliMatrix_mul_apply]
  have h : (∏ j : Λ, ((p j).toMatrix * (p j).toMatrix) (σ j) (τ j)) =
      pauliMatrix Λ (fun _ ↦ .I) σ τ := by
    simp [pauliMatrix_apply]
  rw [h, pauliMatrix_one]

/-- Every multi-qubit Pauli operator belongs to the unitary group on
$\Lambda \to \mathrm{Fin}\,2$. -/
theorem pauliMatrix_mem_unitaryGroup (Λ : Finset L) (p : PauliString Λ) :
    pauliMatrix Λ p ∈ Matrix.unitaryGroup (Λ → Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, pauliMatrix_conjTranspose,
    pauliMatrix_mul_self]

/-- The trace of a multi-qubit Pauli operator is $2^{|\Lambda|}$ if $p = I^{\otimes \Lambda}$
and $0$ otherwise. -/
theorem trace_pauliMatrix (Λ : Finset L) (p : PauliString Λ) :
    (pauliMatrix Λ p).trace = if ∀ j : Λ, p j = .I then (2 : ℂ) ^ Λ.card else 0 := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, pauliMatrix_apply]
  rw [← Fintype.prod_sum (fun j a ↦ (p j).toMatrix a a)]
  have hterm : ∀ j : Λ, (∑ a : Fin 2, (p j).toMatrix a a) = if p j = .I then 2 else 0 := fun j ↦
    SinglePauli.trace_toMatrix (p j)
  simp_rw [hterm]
  split_ifs with hall
  · simp [hall]
  · push Not at hall
    obtain ⟨j, hj⟩ := hall
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right_iff.mpr fun h ↦ absurd h hj)

/-- Hilbert–Schmidt orthogonality of multi-qubit Pauli operators on $\Lambda$. -/
theorem trace_pauliMatrix_mul_pauliMatrix (Λ : Finset L) (p q : PauliString Λ) :
    (pauliMatrix Λ p * pauliMatrix Λ q).trace = if p = q then (2 : ℂ) ^ Λ.card else 0 := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, pauliMatrix_mul_apply]
  rw [← Fintype.prod_sum (fun j a ↦ ((p j).toMatrix * (q j).toMatrix) a a)]
  have hterm : ∀ j : Λ, (∑ a : Fin 2, ((p j).toMatrix * (q j).toMatrix) a a) =
      if p j = q j then 2 else 0 := fun j ↦
    SinglePauli.trace_toMatrix_mul_toMatrix (p j) (q j)
  simp_rw [hterm]
  split_ifs with heq
  · subst heq
    simp
  · obtain ⟨j, hj⟩ : ∃ j : Λ, p j ≠ q j := Function.ne_iff.mp heq
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right_iff.mpr fun h ↦ absurd h hj)

open scoped Matrix.Norms.L2Operator in
/-- Every multi-qubit Pauli operator has $L^2$-operator norm equal to $1$. -/
@[simp]
theorem norm_pauliMatrix (Λ : Finset L) (p : PauliString Λ) : ‖pauliMatrix Λ p‖ = 1 :=
  norm_eq_one_of_mem_unitaryGroup (pauliMatrix_mem_unitaryGroup Λ p)

/-- If the support of a Pauli string $p$ on $\Lambda$ is contained in $X \subseteq \Lambda$, then
`pauliMatrix Λ p` equals the local-algebra inclusion of the restricted Pauli matrix on $X$. -/
theorem pauliMatrix_eq_inclusion {X Λ : Finset L} (h : X ⊆ Λ) (p : PauliString Λ)
    (hp : pauliSupport p ⊆ X) :
    pauliMatrix Λ p =
      TauCeti.QuantumSpin.inclusion h (pauliMatrix X fun j ↦ p ⟨j.1, h j.2⟩) := by
  ext σ τ
  rw [pauliMatrix_apply, TauCeti.QuantumSpin.inclusion_apply]
  split_ifs with hagree
  · rw [pauliMatrix_apply,
      ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Λ ↦ (j : L) ∈ X)]
    have hout : (∏ j ∈ Finset.univ.filter (fun j : Λ ↦ (j : L) ∉ X),
        (p j).toMatrix (σ j) (τ j)) = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      have hjnot : (j : L) ∉ X := (Finset.mem_filter.mp hj).2
      have hpj : p j = .I := by
        by_contra hne
        exact hjnot (hp ((mem_pauliSupport_coe_iff j).mpr hne))
      rw [hpj, SinglePauli.toMatrix_I, hagree j hjnot, Matrix.one_apply_eq]
    rw [hout, mul_one]
    refine Finset.prod_bij (fun j hj ↦ (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : X))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ hEq ↦ Subtype.ext (Subtype.mk.inj hEq))
      (fun x _ ↦ ⟨⟨x.1, h x.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  · push Not at hagree
    obtain ⟨j, hjnot, hne⟩ := hagree
    have hpj : p j = .I := by
      by_contra hpne
      exact hjnot (hp ((mem_pauliSupport_coe_iff j).mpr hpne))
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    rw [hpj, SinglePauli.toMatrix_I, Matrix.one_apply_ne hne]

/-- The normalized conditional expectation of `pauliMatrix Λ p` onto $X \subseteq \Lambda$ is the
restricted Pauli operator on $X$ when $\mathrm{supp}(p) \subseteq X$, and $0$ otherwise. -/
theorem expectation_pauliMatrix {X Λ : Finset L} (h : X ⊆ Λ) (p : PauliString Λ) :
    TauCeti.QuantumSpin.expectation h (pauliMatrix Λ p) =
      if pauliSupport p ⊆ X then pauliMatrix X (fun j ↦ p ⟨j.1, h j.2⟩) else 0 := by
  split_ifs with hp
  · rw [pauliMatrix_eq_inclusion h p hp, TauCeti.QuantumSpin.expectation_inclusion]
  · rw [TauCeti.QuantumSpin.expectation_apply]
    have hpt : TauCeti.QuantumSpin.partialTrace h (pauliMatrix Λ p) = 0 := by
      ext σ₀ τ₀
      rw [TauCeti.QuantumSpin.partialTrace_apply, Matrix.zero_apply]
      have hfactor : ∀ ζ : {i : Λ // (i : L) ∉ X} → Fin 2,
          pauliMatrix Λ p ((TauCeti.QuantumSpin.configurationEquiv h).symm (σ₀, ζ))
            ((TauCeti.QuantumSpin.configurationEquiv h).symm (τ₀, ζ)) =
          pauliMatrix X (fun j ↦ p ⟨j.1, h j.2⟩) σ₀ τ₀ *
            ∏ i : {i : Λ // (i : L) ∉ X}, (p i.1).toMatrix (ζ i) (ζ i) := by
        intro ζ
        rw [pauliMatrix_apply,
          ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Λ ↦ (j : L) ∈ X)]
        congr 1
        · rw [pauliMatrix_apply]
          refine Finset.prod_bij (fun j hj ↦ (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : X))
            (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ hEq ↦ Subtype.ext (Subtype.mk.inj hEq))
            (fun x _ ↦ ⟨⟨x.1, h x.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩, rfl⟩)
            (fun j hj ↦ ?_)
          have hjX : (j : L) ∈ X := (Finset.mem_filter.mp hj).2
          rw [TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_mem h _ hjX,
            TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_mem h _ hjX]
        · refine Finset.prod_bij
            (fun j hj ↦ (⟨j, (Finset.mem_filter.mp hj).2⟩ : {i : Λ // (i : L) ∉ X}))
            (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ hEq ↦ congr_arg Subtype.val hEq)
            (fun x _ ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩, rfl⟩)
            (fun j hj ↦ ?_)
          have hjX : (j : L) ∉ X := (Finset.mem_filter.mp hj).2
          rw [TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_notMem h _ hjX,
            TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_notMem h _ hjX]
      simp_rw [hfactor]
      rw [← Finset.mul_sum,
        ← Fintype.prod_sum (fun (i : {i : Λ // (i : L) ∉ X}) (a : Fin 2) ↦ (p i.1).toMatrix a a)]
      obtain ⟨x, hxsupp, hxnot⟩ := Finset.not_subset.mp hp
      obtain ⟨hxΛ, hpne⟩ := mem_pauliSupport_iff.mp hxsupp
      have hzero : (∏ i : {i : Λ // (i : L) ∉ X}, ∑ a : Fin 2, (p i.1).toMatrix a a) = 0 := by
        refine Finset.prod_eq_zero
          (Finset.mem_univ (⟨⟨x, hxΛ⟩, hxnot⟩ : {i : Λ // (i : L) ∉ X})) ?_
        have ht := SinglePauli.trace_toMatrix (p ⟨x, hxΛ⟩)
        rw [ite_eq_right_iff.mpr fun hI ↦ absurd hI hpne] at ht
        exact ht
      rw [hzero, mul_zero]
    rw [hpt, smul_zero]

/-- Embedding of an arbitrary $2 \times 2$ complex operator at a single site $j \in \Lambda$,
acting as the identity on all other sites of $\Lambda$. -/
def siteOp (Λ : Finset L) (j : Λ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Λ → Fin 2) (Λ → Fin 2) ℂ :=
  Matrix.of fun σ τ ↦ if ∀ i : Λ, i ≠ j → σ i = τ i then A (σ j) (τ j) else 0

/-- Unfolding formula for `siteOp`. -/
theorem siteOp_def (Λ : Finset L) (j : Λ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    siteOp Λ j A =
      Matrix.of fun σ τ ↦ if ∀ i : Λ, i ≠ j → σ i = τ i then A (σ j) (τ j) else 0 := by rfl

@[simp]
theorem siteOp_apply (Λ : Finset L) (j : Λ) (A : Matrix (Fin 2) (Fin 2) ℂ) (σ τ : Λ → Fin 2) :
    siteOp Λ j A σ τ = if ∀ i : Λ, i ≠ j → σ i = τ i then A (σ j) (τ j) else 0 := by rfl

/-- Single-site Pauli operator acting by `P` on site $j \in \Lambda$ and $I$ elsewhere. -/
def sitePauliMatrix (Λ : Finset L) (j : Λ) (P : SinglePauli) :
    Matrix (Λ → Fin 2) (Λ → Fin 2) ℂ :=
  pauliMatrix Λ (Function.update (fun _ ↦ .I) j P)

/-- Unfolding formula for `sitePauliMatrix`. -/
theorem sitePauliMatrix_def (Λ : Finset L) (j : Λ) (P : SinglePauli) :
    sitePauliMatrix Λ j P = pauliMatrix Λ (Function.update (fun _ ↦ .I) j P) := by rfl

/-- Embedding a single-qubit Pauli matrix via `siteOp` agrees with `sitePauliMatrix`. -/
theorem siteOp_toMatrix_eq_sitePauliMatrix (Λ : Finset L) (j : Λ) (P : SinglePauli) :
    siteOp Λ j P.toMatrix = sitePauliMatrix Λ j P := by
  ext σ τ
  rw [siteOp_apply, sitePauliMatrix_def, pauliMatrix_apply]
  split_ifs with hagree
  · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    simp only [Function.update_self]
    have hrest : (∏ i ∈ Finset.univ.erase j,
        (Function.update (fun _ : Λ ↦ SinglePauli.I) j P i).toMatrix (σ i) (τ i)) = 1 := by
      refine Finset.prod_eq_one fun i hi ↦ ?_
      have hij : i ≠ j := Finset.ne_of_mem_erase hi
      rw [Function.update_of_ne hij, SinglePauli.toMatrix_I, hagree i hij, Matrix.one_apply_eq]
    rw [hrest, mul_one]
  · push Not at hagree
    obtain ⟨i, hij, hne⟩ := hagree
    refine (Finset.prod_eq_zero (Finset.mem_univ i) ?_).symm
    rw [Function.update_of_ne hij, SinglePauli.toMatrix_I, Matrix.one_apply_ne hne]

/-- `sitePauliMatrix Λ j P` equals the local-algebra inclusion from the singleton `{j.1}`. -/
theorem sitePauliMatrix_eq_inclusion (Λ : Finset L) (j : Λ) (P : SinglePauli) :
    sitePauliMatrix Λ j P =
      TauCeti.QuantumSpin.inclusion (Finset.singleton_subset_iff.mpr j.2)
        (pauliMatrix {j.1} (fun _ ↦ P)) := by
  rw [sitePauliMatrix_def]
  have hsupp : pauliSupport (Function.update (fun _ : Λ ↦ SinglePauli.I) j P) ⊆ {j.1} := by
    intro x hx
    obtain ⟨hxΛ, hne⟩ := mem_pauliSupport_iff.mp hx
    rw [Finset.mem_singleton]
    by_contra hxj
    have hsub : (⟨x, hxΛ⟩ : Λ) ≠ j := fun hEq ↦ hxj (congr_arg Subtype.val hEq)
    rw [Function.update_of_ne hsub] at hne
    exact hne rfl
  rw [pauliMatrix_eq_inclusion (Finset.singleton_subset_iff.mpr j.2) _ hsupp]
  congr 1
  ext σ τ
  simp only [pauliMatrix_apply]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hkj : (⟨k.1, Finset.singleton_subset_iff.mpr j.2 k.2⟩ : Λ) = j :=
    Subtype.ext (Finset.mem_singleton.mp k.2)
  rw [hkj, Function.update_self]

/-- Every single-site Pauli operator is Hermitian. -/
theorem isHermitian_sitePauliMatrix (Λ : Finset L) (j : Λ) (P : SinglePauli) :
    (sitePauliMatrix Λ j P).IsHermitian :=
  isHermitian_pauliMatrix Λ _

/-- Every single-site Pauli operator squares to the identity. -/
@[simp]
theorem sitePauliMatrix_mul_self (Λ : Finset L) (j : Λ) (P : SinglePauli) :
    sitePauliMatrix Λ j P * sitePauliMatrix Λ j P = 1 :=
  pauliMatrix_mul_self Λ _

open scoped Matrix.Norms.L2Operator in
/-- Every single-site Pauli operator has $L^2$-operator norm equal to $1$. -/
@[simp]
theorem norm_sitePauliMatrix (Λ : Finset L) (j : Λ) (P : SinglePauli) :
    ‖sitePauliMatrix Λ j P‖ = 1 :=
  norm_pauliMatrix Λ _

end LatticeInclusions

end LatticeOperators

/-! ### Signed local Pauli frames, eigenstates, and excitation projectors -/

section LocalFrames

/-- Signed single-qubit Pauli operator $\tau_z(s, \beta) = (-1)^s \sigma_\beta$, where `s = true`
gives sign $-1$ and `s = false` gives sign $+1$. -/
def signedPauliMatrix (s : Bool) (β : PauliAxis) : Matrix (Fin 2) (Fin 2) ℂ :=
  (if s then (-1 : ℂ) else 1) • β.toSinglePauli.toMatrix

/-- Unfolding formula for `signedPauliMatrix`. -/
theorem signedPauliMatrix_def (s : Bool) (β : PauliAxis) :
    signedPauliMatrix s β = (if s then (-1 : ℂ) else 1) • β.toSinglePauli.toMatrix := by rfl

@[simp]
theorem signedPauliMatrix_apply (s : Bool) (β : PauliAxis) (i j : Fin 2) :
    signedPauliMatrix s β i j =
      (if s then (-1 : ℂ) else 1) * β.toSinglePauli.toMatrix i j := by rfl

/-- Every signed Pauli matrix is Hermitian. -/
theorem isHermitian_signedPauliMatrix (s : Bool) (β : PauliAxis) :
    (signedPauliMatrix s β).IsHermitian := by
  ext i j
  cases s <;>
    simpa [signedPauliMatrix_def, Matrix.conjTranspose_apply] using
      congr_fun (congr_fun (SinglePauli.isHermitian_toMatrix β.toSinglePauli) i) j

@[simp]
theorem signedPauliMatrix_conjTranspose (s : Bool) (β : PauliAxis) :
    (signedPauliMatrix s β)ᴴ = signedPauliMatrix s β :=
  isHermitian_signedPauliMatrix s β

/-- Every signed Pauli matrix squares to the identity. -/
@[simp]
theorem signedPauliMatrix_mul_self (s : Bool) (β : PauliAxis) :
    signedPauliMatrix s β * signedPauliMatrix s β = 1 := by
  cases s <;> simp [signedPauliMatrix_def]

/-- Every signed Pauli matrix is unitary. -/
theorem signedPauliMatrix_mem_unitaryGroup (s : Bool) (β : PauliAxis) :
    signedPauliMatrix s β ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, signedPauliMatrix_conjTranspose,
    signedPauliMatrix_mul_self]

/-- Every signed Pauli matrix is traceless. -/
@[simp]
theorem trace_signedPauliMatrix (s : Bool) (β : PauliAxis) :
    (signedPauliMatrix s β).trace = 0 := by
  rw [signedPauliMatrix_def, Matrix.trace_smul, SinglePauli.trace_toMatrix,
    ite_eq_right_iff.mpr (fun h ↦ absurd h β.toSinglePauli_ne_I), smul_zero]

open scoped Matrix.Norms.L2Operator in
/-- Every signed Pauli matrix has $L^2$-operator norm equal to $1$. -/
@[simp]
theorem norm_signedPauliMatrix (s : Bool) (β : PauliAxis) :
    ‖signedPauliMatrix s β‖ = 1 :=
  norm_eq_one_of_mem_unitaryGroup (signedPauliMatrix_mem_unitaryGroup s β)

/-- Rank-$1$ excitation projector $Q(s, \beta) = \frac{1}{2}(I - \tau_z(s, \beta))$ onto the
$-1$ eigenspace of the signed Pauli operator $\tau_z(s, \beta)$. -/
noncomputable def excitationProjector (s : Bool) (β : PauliAxis) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • (1 - signedPauliMatrix s β)

/-- Unfolding formula for `excitationProjector`. -/
theorem excitationProjector_def (s : Bool) (β : PauliAxis) :
    excitationProjector s β = (1 / 2 : ℂ) • (1 - signedPauliMatrix s β) := by rfl

@[simp]
theorem excitationProjector_apply (s : Bool) (β : PauliAxis) (i j : Fin 2) :
    excitationProjector s β i j =
      (1 / 2 : ℂ) * ((1 : Matrix (Fin 2) (Fin 2) ℂ) i j - signedPauliMatrix s β i j) := by rfl

/-- The excitation projector is Hermitian. -/
theorem isHermitian_excitationProjector (s : Bool) (β : PauliAxis) :
    (excitationProjector s β).IsHermitian := by
  change (excitationProjector s β)ᴴ = excitationProjector s β
  rw [excitationProjector_def, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_one, signedPauliMatrix_conjTranspose]
  simp

@[simp]
theorem excitationProjector_conjTranspose (s : Bool) (β : PauliAxis) :
    (excitationProjector s β)ᴴ = excitationProjector s β :=
  isHermitian_excitationProjector s β

/-- The excitation projector is idempotent. -/
@[simp]
theorem excitationProjector_mul_self (s : Bool) (β : PauliAxis) :
    excitationProjector s β * excitationProjector s β = excitationProjector s β := by
  rw [excitationProjector_def, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul]
  have hmul : (1 - signedPauliMatrix s β) * (1 - signedPauliMatrix s β) =
      (2 : ℂ) • (1 - signedPauliMatrix s β) := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, signedPauliMatrix_mul_self]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hmul, smul_smul]
  norm_num

/-- Identity $2 Q(s, \beta) = I - \tau_z(s, \beta)$. -/
theorem two_smul_excitationProjector_eq (s : Bool) (β : PauliAxis) :
    (2 : ℂ) • excitationProjector s β = 1 - signedPauliMatrix s β := by
  rw [excitationProjector_def, smul_smul]
  norm_num

/-- The excitation projector has trace $1$. -/
@[simp]
theorem trace_excitationProjector (s : Bool) (β : PauliAxis) :
    (excitationProjector s β).trace = 1 := by
  rw [excitationProjector_def, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one,
    trace_signedPauliMatrix, Fintype.card_fin]
  norm_num

/-- Explicit orthonormal eigenbasis $|\varphi_b(s, \beta)\rangle$ ($b \in \mathrm{Fin}\,2$) of
the signed Pauli operator $\tau_z(s, \beta)$ with eigenvalues $(-1)^b$. -/
noncomputable def frameKet (s : Bool) (β : PauliAxis) (b : Fin 2) : Fin 2 → ℂ :=
  let c : Fin 2 := if s then b + 1 else b
  let invSqrt2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  match β with
  | .Z => fun i ↦ if i = c then 1 else 0
  | .X => fun i ↦ if i = 0 then invSqrt2 else (if c = 0 then invSqrt2 else -invSqrt2)
  | .Y => fun i ↦
      if i = 0 then invSqrt2
      else (if c = 0 then Complex.I * invSqrt2 else -(Complex.I * invSqrt2))

/-- Unfolding formula for `frameKet`. -/
theorem frameKet_def (s : Bool) (β : PauliAxis) (b : Fin 2) :
    frameKet s β b =
      let c : Fin 2 := if s then b + 1 else b
      let invSqrt2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
      match β with
      | .Z => fun i ↦ if i = c then 1 else 0
      | .X => fun i ↦ if i = 0 then invSqrt2 else (if c = 0 then invSqrt2 else -invSqrt2)
      | .Y => fun i ↦
          if i = 0 then invSqrt2
          else (if c = 0 then Complex.I * invSqrt2 else -(Complex.I * invSqrt2)) := by rfl

private lemma sq_sqrt_two_complex : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

/-- The frame kets $|\varphi_0(s, \beta)\rangle, |\varphi_1(s, \beta)\rangle$ form an orthonormal
basis of $\mathbb{C}^2$. -/
theorem inner_frameKet (s : Bool) (β : PauliAxis) (b b' : Fin 2) :
    ∑ i : Fin 2, star (frameKet s β b i) * frameKet s β b' i = if b = b' then 1 else 0 := by
  cases s <;> cases β <;> fin_cases b <;> fin_cases b' <;>
    simp [frameKet_def, Fin.sum_univ_two]
  all_goals
    ring_nf
    simp [sq_sqrt_two_complex, Complex.I_sq]
  all_goals norm_num

/-- Each frame ket has unit Euclidean norm. -/
@[simp]
theorem norm_frameKet (s : Bool) (β : PauliAxis) (b : Fin 2) :
    ‖WithLp.toLp 2 (frameKet s β b)‖ = 1 := by
  have hsq : ‖WithLp.toLp 2 (frameKet s β b)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hinner := inner_frameKet s β b b
    simp only [↓reduceIte] at hinner
    have hre := congr_arg Complex.re hinner
    simp only [Complex.re_sum, Complex.one_re] at hre
    refine Eq.trans ?_ hre
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.star_def, Complex.conj_mul']
    norm_cast
  nlinarith [norm_nonneg (WithLp.toLp 2 (frameKet s β b))]

/-- `frameKet s β b` is an eigenvector of `signedPauliMatrix s β` with eigenvalue $(-1)^b$. -/
theorem signedPauliMatrix_mulVec_frameKet (s : Bool) (β : PauliAxis) (b : Fin 2) :
    signedPauliMatrix s β *ᵥ frameKet s β b = ((-1 : ℂ) ^ (b : ℕ)) • frameKet s β b := by
  ext i
  cases s <;> cases β <;> fin_cases b <;> fin_cases i <;>
    simp [frameKet_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  all_goals ring_nf; simp [Complex.I_sq]

/-- The ground state `frameKet s β 0` is annihilated by the excitation projector. -/
@[simp]
theorem excitationProjector_mulVec_frameKet_zero (s : Bool) (β : PauliAxis) :
    excitationProjector s β *ᵥ frameKet s β 0 = 0 := by
  rw [excitationProjector_def, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    signedPauliMatrix_mulVec_frameKet]
  simp

/-- The excited state `frameKet s β 1` is fixed by the excitation projector. -/
@[simp]
theorem excitationProjector_mulVec_frameKet_one (s : Bool) (β : PauliAxis) :
    excitationProjector s β *ᵥ frameKet s β 1 = frameKet s β 1 := by
  rw [excitationProjector_def, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    signedPauliMatrix_mulVec_frameKet]
  ext i
  simp only [Pi.smul_apply, Pi.sub_apply, Fin.val_one, pow_one, smul_eq_mul]
  ring

/-- Action of the excitation projector on the frame eigenbasis. -/
theorem excitationProjector_mulVec_frameKet (s : Bool) (β : PauliAxis) (b : Fin 2) :
    excitationProjector s β *ᵥ frameKet s β b = if b = 0 then 0 else frameKet s β 1 := by
  fin_cases b
  · simp
  · simp

/-- Frame $X$ operator $\tau_x(s, \beta) = |\varphi_0\rangle\langle\varphi_1| +
|\varphi_1\rangle\langle\varphi_0|$. -/
noncomputable def framePauliX (s : Bool) (β : PauliAxis) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    frameKet s β 0 i * star (frameKet s β 1 j) + frameKet s β 1 i * star (frameKet s β 0 j)

/-- Unfolding formula for `framePauliX`. -/
theorem framePauliX_def (s : Bool) (β : PauliAxis) :
    framePauliX s β = Matrix.of fun i j ↦
      frameKet s β 0 i * star (frameKet s β 1 j) + frameKet s β 1 i * star (frameKet s β 0 j) := by
  rfl

@[simp]
theorem framePauliX_apply (s : Bool) (β : PauliAxis) (i j : Fin 2) :
    framePauliX s β i j =
      frameKet s β 0 i * star (frameKet s β 1 j) + frameKet s β 1 i * star (frameKet s β 0 j) := by
  rfl

/-- Frame $Y$ operator $\tau_y(s, \beta) = i|\varphi_0\rangle\langle\varphi_1| -
i|\varphi_1\rangle\langle\varphi_0|$.

Note: this uses the opposite-sign (left-handed) orientation relative to the standard Pauli $Y$
matrix, so that `framePauliY false .Z = -SinglePauli.Y.toMatrix`,
$\tau_x \tau_y = -i \tau_z$, and $\tau_x + i \tau_y = 2|\varphi_1\rangle\langle\varphi_0|$
maps $|\varphi_0\rangle$ to $|\varphi_1\rangle$. -/
noncomputable def framePauliY (s : Bool) (β : PauliAxis) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    Complex.I * (frameKet s β 0 i * star (frameKet s β 1 j)) -
      Complex.I * (frameKet s β 1 i * star (frameKet s β 0 j))

/-- Unfolding formula for `framePauliY`. -/
theorem framePauliY_def (s : Bool) (β : PauliAxis) :
    framePauliY s β = Matrix.of fun i j ↦
      Complex.I * (frameKet s β 0 i * star (frameKet s β 1 j)) -
        Complex.I * (frameKet s β 1 i * star (frameKet s β 0 j)) := by rfl

@[simp]
theorem framePauliY_apply (s : Bool) (β : PauliAxis) (i j : Fin 2) :
    framePauliY s β i j =
      Complex.I * (frameKet s β 0 i * star (frameKet s β 1 j)) -
        Complex.I * (frameKet s β 1 i * star (frameKet s β 0 j)) := by rfl

/-- Frame raising operator $\tau_+(s, \beta) = 2 |\varphi_1\rangle\langle\varphi_0|$.

Note: this carries a factor-of-$2$ normalization (operator norm $2$, twice the unit-norm ladder
operator $|\varphi_1\rangle\langle\varphi_0|$) so that $\tau_+ = \tau_x + i \tau_y$ without a
leading $1/2$ factor (see `frameRaisingOp_eq_add`). -/
noncomputable def frameRaisingOp (s : Bool) (β : PauliAxis) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ (2 : ℂ) * (frameKet s β 1 i * star (frameKet s β 0 j))

/-- Unfolding formula for `frameRaisingOp`. -/
theorem frameRaisingOp_def (s : Bool) (β : PauliAxis) :
    frameRaisingOp s β = Matrix.of fun i j ↦
      (2 : ℂ) * (frameKet s β 1 i * star (frameKet s β 0 j)) := by rfl

@[simp]
theorem frameRaisingOp_apply (s : Bool) (β : PauliAxis) (i j : Fin 2) :
    frameRaisingOp s β i j = (2 : ℂ) * (frameKet s β 1 i * star (frameKet s β 0 j)) := by rfl

/-- `framePauliX s β` is Hermitian. -/
theorem isHermitian_framePauliX (s : Bool) (β : PauliAxis) :
    (framePauliX s β).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, mul_comm, add_comm]

/-- `framePauliY s β` is Hermitian. -/
theorem isHermitian_framePauliY (s : Bool) (β : PauliAxis) :
    (framePauliY s β).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, framePauliY_apply, star_sub, star_mul, star_star]
  rw [Complex.star_def, Complex.conj_I]
  ring

/-- The raising operator equals $\tau_x + i \tau_y$. -/
theorem frameRaisingOp_eq_add (s : Bool) (β : PauliAxis) :
    frameRaisingOp s β = framePauliX s β + Complex.I • framePauliY s β := by
  ext i j
  simp only [frameRaisingOp_apply, Matrix.add_apply, framePauliX_apply, Matrix.smul_apply,
    framePauliY_apply, smul_eq_mul]
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma outer_mulVec_frameKet (s : Bool) (β : PauliAxis) (a b c : Fin 2) (i : Fin 2) :
    ∑ j : Fin 2, frameKet s β a i * star (frameKet s β b j) * frameKet s β c j =
      if b = c then frameKet s β a i else 0 := by
  have h : ∑ j : Fin 2, frameKet s β a i * star (frameKet s β b j) * frameKet s β c j =
      frameKet s β a i * ∑ j : Fin 2, star (frameKet s β b j) * frameKet s β c j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h, inner_frameKet]
  split_ifs <;> simp

/-- `framePauliX s β` maps $|\varphi_0\rangle$ to $|\varphi_1\rangle$. -/
@[simp]
theorem framePauliX_mulVec_zero (s : Bool) (β : PauliAxis) :
    framePauliX s β *ᵥ frameKet s β 0 = frameKet s β 1 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, framePauliX_apply, add_mul, Finset.sum_add_distrib,
    outer_mulVec_frameKet]
  simp

/-- `framePauliX s β` maps $|\varphi_1\rangle$ to $|\varphi_0\rangle$. -/
@[simp]
theorem framePauliX_mulVec_one (s : Bool) (β : PauliAxis) :
    framePauliX s β *ᵥ frameKet s β 1 = frameKet s β 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, framePauliX_apply, add_mul, Finset.sum_add_distrib,
    outer_mulVec_frameKet]
  simp

/-- `frameRaisingOp s β` maps $|\varphi_0\rangle$ to $2|\varphi_1\rangle$. -/
@[simp]
theorem frameRaisingOp_mulVec_zero (s : Bool) (β : PauliAxis) :
    frameRaisingOp s β *ᵥ frameKet s β 0 = (2 : ℂ) • frameKet s β 1 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, frameRaisingOp_apply, Pi.smul_apply, smul_eq_mul]
  have h : ∑ j : Fin 2, 2 * (frameKet s β 1 i * star (frameKet s β 0 j)) * frameKet s β 0 j =
      2 * ∑ j : Fin 2, frameKet s β 1 i * star (frameKet s β 0 j) * frameKet s β 0 j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h, outer_mulVec_frameKet]
  simp

/-- `frameRaisingOp s β` annihilates $|\varphi_1\rangle$. -/
@[simp]
theorem frameRaisingOp_mulVec_one (s : Bool) (β : PauliAxis) :
    frameRaisingOp s β *ᵥ frameKet s β 1 = 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, frameRaisingOp_apply, Pi.zero_apply]
  have h : ∑ j : Fin 2, 2 * (frameKet s β 1 i * star (frameKet s β 0 j)) * frameKet s β 1 j =
      2 * ∑ j : Fin 2, frameKet s β 1 i * star (frameKet s β 0 j) * frameKet s β 1 j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h, outer_mulVec_frameKet]
  simp

open scoped Matrix.Norms.L2Operator in
/-- The raising operator `frameRaisingOp s β` has $L^2$-operator norm equal to $2$. -/
@[simp]
theorem norm_frameRaisingOp (s : Bool) (β : PauliAxis) : ‖frameRaisingOp s β‖ = 2 := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
    have hvec : Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (frameRaisingOp s β) x =
        ((2 : ℂ) * @inner ℂ (EuclideanSpace ℂ (Fin 2)) _ (WithLp.toLp 2 (frameKet s β 0)) x) •
          WithLp.toLp 2 (frameKet s β 1) := by
      ext i
      simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, frameRaisingOp_apply,
        WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Complex.star_def]
      ring
    rw [hvec, norm_smul, norm_frameKet, mul_one, norm_mul, Complex.norm_ofNat]
    have hcs := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 (frameKet s β 0)) x
    rw [norm_frameKet, one_mul] at hcs
    linarith
  · have hle := ContinuousLinearMap.le_opNorm
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (frameRaisingOp s β))
      (WithLp.toLp 2 (frameKet s β 0))
    rw [Matrix.toEuclideanCLM_toLp, frameRaisingOp_mulVec_zero, norm_frameKet, mul_one] at hle
    have htwo : WithLp.toLp 2 ((2 : ℂ) • frameKet s β 1) =
        (2 : ℂ) • WithLp.toLp 2 (frameKet s β 1) := rfl
    rw [htwo, norm_smul, norm_frameKet, Complex.norm_ofNat, mul_one] at hle
    exact hle

end LocalFrames

/-! ### Product states, matrix elements, and Walsh formulas -/

section ProductStates

/-- Matrix element $\langle \psi_1 | W | \psi_2 \rangle = \sum_{\sigma, \tau}
\overline{\psi_1(\sigma)} W_{\sigma, \tau} \psi_2(\tau)$ on a finite configuration space. -/
def braKet {ι : Type*} [Fintype ι] (ψ₁ ψ₂ : ι → ℂ) (W : Matrix ι ι ℂ) : ℂ :=
  ∑ σ : ι, ∑ τ : ι, star (ψ₁ σ) * W σ τ * ψ₂ τ

/-- Unfolding formula for `braKet`. -/
theorem braKet_def {ι : Type*} [Fintype ι] (ψ₁ ψ₂ : ι → ℂ) (W : Matrix ι ι ℂ) :
    braKet ψ₁ ψ₂ W = ∑ σ : ι, ∑ τ : ι, star (ψ₁ σ) * W σ τ * ψ₂ τ := by rfl

/-- `braKet ψ₁ ψ₂ W` equals `dotProduct (star ψ₁) (W *ᵥ ψ₂)`. -/
theorem braKet_eq_dotProduct {ι : Type*} [Fintype ι] (ψ₁ ψ₂ : ι → ℂ) (W : Matrix ι ι ℂ) :
    braKet ψ₁ ψ₂ W = dotProduct (star ψ₁) (W *ᵥ ψ₂) := by
  rw [braKet_def, dotProduct]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [Pi.star_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  ring

/-- `braKet ψ₁ ψ₂ W` coincides with the Euclidean inner product
$\langle \psi_1, W \psi_2 \rangle$ on `EuclideanSpace ℂ ι`. -/
theorem braKet_eq_inner {ι : Type*} [Fintype ι] [DecidableEq ι] (ψ₁ ψ₂ : ι → ℂ)
    (W : Matrix ι ι ℂ) :
    braKet ψ₁ ψ₂ W =
      @inner ℂ (EuclideanSpace ℂ ι) _ (WithLp.toLp 2 ψ₁)
        (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) W (WithLp.toLp 2 ψ₂)) := by
  rw [braKet_eq_dotProduct, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [Pi.star_apply, RCLike.inner_apply, Matrix.toEuclideanCLM_toLp, WithLp.ofLp_toLp,
    Complex.star_def]
  ring

open scoped Matrix.Norms.L2Operator in
/-- Cauchy–Schwarz and operator-norm bound on `braKet`. -/
theorem norm_braKet_le_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (ψ₁ ψ₂ : ι → ℂ)
    (W : Matrix ι ι ℂ) :
    ‖braKet ψ₁ ψ₂ W‖ ≤ ‖WithLp.toLp 2 ψ₁‖ * ‖W‖ * ‖WithLp.toLp 2 ψ₂‖ := by
  rw [braKet_eq_inner]
  calc
    ‖@inner ℂ (EuclideanSpace ℂ ι) _ (WithLp.toLp 2 ψ₁)
        (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) W (WithLp.toLp 2 ψ₂))‖
      ≤ ‖WithLp.toLp 2 ψ₁‖ *
          ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) W (WithLp.toLp 2 ψ₂)‖ :=
        norm_inner_le_norm _ _
    _ ≤ ‖WithLp.toLp 2 ψ₁‖ *
          (‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) W‖ * ‖WithLp.toLp 2 ψ₂‖) := by
        gcongr
        exact ContinuousLinearMap.le_opNorm _ _
    _ = ‖WithLp.toLp 2 ψ₁‖ * ‖W‖ * ‖WithLp.toLp 2 ψ₂‖ := by
        rw [Matrix.l2_opNorm_toEuclideanCLM, mul_assoc]

open scoped Matrix.Norms.L2Operator in
/-- For unit vectors $\psi_1, \psi_2$, $|\langle \psi_1 | W | \psi_2 \rangle| \le \|W\|$. -/
theorem norm_braKet_le {ι : Type*} [Fintype ι] [DecidableEq ι] {ψ₁ ψ₂ : ι → ℂ}
    (h₁ : ‖WithLp.toLp 2 ψ₁‖ = 1) (h₂ : ‖WithLp.toLp 2 ψ₂‖ = 1) (W : Matrix ι ι ℂ) :
    ‖braKet ψ₁ ψ₂ W‖ ≤ ‖W‖ := by
  have h := norm_braKet_le_mul ψ₁ ψ₂ W
  rw [h₁, h₂, one_mul, mul_one] at h
  exact h

/-- Single-qubit diagonal matrix element of a Pauli matrix in a local frame eigenstate. -/
theorem braKet_frameKet_toMatrix (s : Bool) (β : PauliAxis) (b : Fin 2) (p : SinglePauli) :
    braKet (frameKet s β b) (frameKet s β b) p.toMatrix =
      if p = .I then 1
      else if p = β.toSinglePauli then (if s then (-1 : ℂ) else 1) * (-1 : ℂ) ^ (b : ℕ)
      else 0 := by
  rw [braKet_eq_dotProduct]
  by_cases hI : p = .I
  · subst hI
    simp only [↓reduceIte, SinglePauli.toMatrix_I, Matrix.one_mulVec]
    simpa [dotProduct, Pi.star_apply] using inner_frameKet s β b b
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hI]
    by_cases hβ : p = β.toSinglePauli
    · subst hβ
      simp only [↓reduceIte]
      have hscale : β.toSinglePauli.toMatrix =
          (if s then (-1 : ℂ) else 1) • signedPauliMatrix s β := by
        cases s <;> simp [signedPauliMatrix_def]
      rw [hscale, Matrix.smul_mulVec, signedPauliMatrix_mulVec_frameKet, smul_smul,
        dotProduct_smul, smul_eq_mul]
      have hinner : dotProduct (star (frameKet s β b)) (frameKet s β b) = 1 := by
        simpa [dotProduct, Pi.star_apply] using inner_frameKet s β b b
      rw [hinner, mul_one]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hβ]
      have hanti : p.toMatrix * signedPauliMatrix s β =
          -(signedPauliMatrix s β * p.toMatrix) := by
        have h0 := SinglePauli.toMatrix_mul_eq_neg_mul_of_ne hI β.toSinglePauli_ne_I hβ
        cases s <;> simp [signedPauliMatrix_def, h0]
      have hself : dotProduct (star (frameKet s β b)) (p.toMatrix *ᵥ frameKet s β b) =
          -dotProduct (star (frameKet s β b)) (p.toMatrix *ᵥ frameKet s β b) := by
        set v := frameKet s β b
        set ε : ℂ := (-1 : ℂ) ^ (b : ℕ)
        have hε : ε * ε = 1 := by fin_cases b <;> simp [ε]
        have hεstar : star ε = ε := by fin_cases b <;> simp [ε]
        have hv : signedPauliMatrix s β *ᵥ v = ε • v := signedPauliMatrix_mulVec_frameKet s β b
        have h1 : dotProduct (star v) (p.toMatrix *ᵥ (signedPauliMatrix s β *ᵥ v)) =
            ε * dotProduct (star v) (p.toMatrix *ᵥ v) := by
          rw [hv, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
        have h2 : dotProduct (star v) (p.toMatrix *ᵥ (signedPauliMatrix s β *ᵥ v)) =
            -(ε * dotProduct (star v) (p.toMatrix *ᵥ v)) := by
          rw [Matrix.mulVec_mulVec, hanti, Matrix.neg_mulVec, dotProduct_neg,
            ← Matrix.mulVec_mulVec]
          have hadj : ∀ w : Fin 2 → ℂ,
              dotProduct (star v) (signedPauliMatrix s β *ᵥ w) =
                dotProduct (star (signedPauliMatrix s β *ᵥ v)) w := by
            intro w
            simp only [dotProduct, Pi.star_apply, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul,
              star_sum, star_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            have hh : star (signedPauliMatrix s β i j) = signedPauliMatrix s β j i := by
              simpa [Matrix.conjTranspose_apply] using
                congr_fun (congr_fun (signedPauliMatrix_conjTranspose s β) j) i
            rw [hh]
            ring
          rw [hadj (p.toMatrix *ᵥ v), hv, star_smul, hεstar, smul_dotProduct, smul_eq_mul]
        have h3 : ε * dotProduct (star v) (p.toMatrix *ᵥ v) =
            -(ε * dotProduct (star v) (p.toMatrix *ᵥ v)) := h1.symm.trans h2
        have h4 := congr_arg (ε * ·) h3
        simp only [mul_neg, ← mul_assoc, hε, one_mul] at h4
        exact h4
      have htwo :
          (2 : ℂ) * dotProduct (star (frameKet s β b)) (p.toMatrix *ᵥ frameKet s β b) = 0 := by
        linear_combination hself
      exact (mul_eq_zero.mp htwo).resolve_left (by norm_num)

variable {L : Type*}

/-- Product state $|\Phi\rangle = \bigotimes_{j \in \Lambda} |\varphi_j\rangle$ on the finite
site set $\Lambda$. -/
def productKet (Λ : Finset L) (φ : Λ → Fin 2 → ℂ) : (Λ → Fin 2) → ℂ :=
  fun σ ↦ ∏ j : Λ, φ j (σ j)

/-- Unfolding formula for `productKet`. -/
theorem productKet_def (Λ : Finset L) (φ : Λ → Fin 2 → ℂ) :
    productKet Λ φ = fun σ ↦ ∏ j : Λ, φ j (σ j) := by rfl

@[simp]
theorem productKet_apply (Λ : Finset L) (φ : Λ → Fin 2 → ℂ) (σ : Λ → Fin 2) :
    productKet Λ φ σ = ∏ j : Λ, φ j (σ j) := by rfl

/-- Local-frame product basis state $|\Phi_b(s, \beta)\rangle =
\bigotimes_{j \in \Lambda} |\varphi_{b(j)}(s_j, \beta_j)\rangle$. -/
noncomputable def frameProductKet (Λ : Finset L) (s : L → Bool) (β : L → PauliAxis)
    (b : Λ → Fin 2) : (Λ → Fin 2) → ℂ :=
  productKet Λ fun j ↦ frameKet (s j.1) (β j.1) (b j)

/-- Unfolding formula for `frameProductKet`. -/
theorem frameProductKet_def (Λ : Finset L) (s : L → Bool) (β : L → PauliAxis) (b : Λ → Fin 2) :
    frameProductKet Λ s β b = productKet Λ fun j ↦ frameKet (s j.1) (β j.1) (b j) := by rfl

@[simp]
theorem frameProductKet_apply (Λ : Finset L) (s : L → Bool) (β : L → PauliAxis)
    (b : Λ → Fin 2) (σ : Λ → Fin 2) :
    frameProductKet Λ s β b σ = ∏ j : Λ, frameKet (s j.1) (β j.1) (b j) (σ j) := by rfl

/-- Ground product state $|\Phi_0(s, \beta)\rangle = \bigotimes_{j \in \Lambda}
|\varphi_0(s_j, \beta_j)\rangle$ of the local Pauli frame $(s, \beta)$. -/
noncomputable def frameGroundKet (Λ : Finset L) (s : L → Bool) (β : L → PauliAxis) :
    (Λ → Fin 2) → ℂ :=
  frameProductKet Λ s β (fun _ ↦ 0)

/-- Unfolding formula for `frameGroundKet`. -/
theorem frameGroundKet_def (Λ : Finset L) (s : L → Bool) (β : L → PauliAxis) :
    frameGroundKet Λ s β = frameProductKet Λ s β (fun _ ↦ 0) := by rfl

section DefectAndSiteOp

variable [DecidableEq L]

/-- The inner product of two product states factorizes over sites. -/
theorem inner_productKet (Λ : Finset L) (φ₁ φ₂ : Λ → Fin 2 → ℂ) :
    ∑ σ : Λ → Fin 2, star (productKet Λ φ₁ σ) * productKet Λ φ₂ σ =
      ∏ j : Λ, ∑ a : Fin 2, star (φ₁ j a) * φ₂ j a := by
  simp only [productKet_apply, star_prod, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun j a ↦ star (φ₁ j a) * φ₂ j a).symm

/-- A product of unit single-qubit kets has unit Euclidean norm. -/
theorem norm_productKet {Λ : Finset L} {φ : Λ → Fin 2 → ℂ}
    (hφ : ∀ j : Λ, ∑ a : Fin 2, star (φ j a) * φ j a = 1) :
    ‖WithLp.toLp 2 (productKet Λ φ)‖ = 1 := by
  have hsq : ‖WithLp.toLp 2 (productKet Λ φ)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hinner := inner_productKet Λ φ φ
    simp_rw [hφ, Finset.prod_const_one] at hinner
    have hre := congr_arg Complex.re hinner
    simp only [Complex.re_sum, Complex.one_re] at hre
    refine Eq.trans ?_ hre
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Complex.star_def, Complex.conj_mul']
    norm_cast
  nlinarith [norm_nonneg (WithLp.toLp 2 (productKet Λ φ))]

/-- Factorization of a multi-qubit Pauli matrix element between two product states. -/
theorem braKet_pauliMatrix_productKet (Λ : Finset L) (φ₁ φ₂ : Λ → Fin 2 → ℂ)
    (p : PauliString Λ) :
    braKet (productKet Λ φ₁) (productKet Λ φ₂) (pauliMatrix Λ p) =
      ∏ j : Λ, ∑ a : Fin 2, ∑ b : Fin 2, star (φ₁ j a) * (p j).toMatrix a b * φ₂ j b := by
  rw [braKet_def]
  simp only [productKet_apply, pauliMatrix_apply, star_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.sum_prod_type']
  let e : (Λ → Fin 2) × (Λ → Fin 2) ≃ (Λ → Fin 2 × Fin 2) :=
    { toFun := fun x j ↦ (x.1 j, x.2 j)
      invFun := fun f ↦ (fun j ↦ (f j).1, fun j ↦ (f j).2)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have heq : (∑ x : (Λ → Fin 2) × (Λ → Fin 2),
      ∏ j : Λ, star (φ₁ j (x.1 j)) * (p j).toMatrix (x.1 j) (x.2 j) * φ₂ j (x.2 j)) =
      ∑ f : Λ → Fin 2 × Fin 2,
      ∏ j : Λ, star (φ₁ j (f j).1) * (p j).toMatrix (f j).1 (f j).2 * φ₂ j (f j).2 :=
    Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
  rw [heq, ← Fintype.prod_sum (fun (j : Λ) (ab : Fin 2 × Fin 2) ↦
    star (φ₁ j ab.1) * (p j).toMatrix ab.1 ab.2 * φ₂ j ab.2)]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Fintype.sum_prod_type]

/-- Every local-frame product state has unit Euclidean norm. -/
@[simp]
theorem norm_frameProductKet (Λ : Finset L) (s : L → Bool) (β : L → PauliAxis) (b : Λ → Fin 2) :
    ‖WithLp.toLp 2 (frameProductKet Λ s β b)‖ = 1 := by
  refine norm_productKet fun j ↦ ?_
  simpa using inner_frameKet (s j.1) (β j.1) (b j) (b j)

/-- General Walsh matrix-element formula for a Pauli string in any local-frame product basis
state $|\Phi_b(s, \beta)\rangle$. -/
theorem braKet_pauliMatrix_frameProductKet (Λ : Finset L) (s : L → Bool) (β : L → PauliAxis)
    (b : Λ → Fin 2) (p : PauliString Λ) :
    braKet (frameProductKet Λ s β b) (frameProductKet Λ s β b) (pauliMatrix Λ p) =
      if ∀ j : Λ, p j = .I ∨ p j = (β j.1).toSinglePauli then
        ∏ j : Λ, if p j = .I then 1 else (if s j.1 then (-1 : ℂ) else 1) * (-1 : ℂ) ^ (b j : ℕ)
      else 0 := by
  rw [frameProductKet_def, braKet_pauliMatrix_productKet]
  have hsite : ∀ j : Λ,
      (∑ x : Fin 2, ∑ y : Fin 2,
        star (frameKet (s j.1) (β j.1) (b j) x) * (p j).toMatrix x y *
          frameKet (s j.1) (β j.1) (b j) y) =
      if p j = .I then 1
      else if p j = (β j.1).toSinglePauli then
        (if s j.1 then (-1 : ℂ) else 1) * (-1 : ℂ) ^ (b j : ℕ)
      else 0 := fun j ↦ braKet_frameKet_toMatrix (s j.1) (β j.1) (b j) (p j)
  simp_rw [hsite]
  split_ifs with halign
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    rcases halign j with hI | hβ
    · simp [hI]
    · simp [hβ, PauliAxis.toSinglePauli_ne_I]
  · push Not at halign
    obtain ⟨j, hneI, hneβ⟩ := halign
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    simp [hneI, hneβ]

/-- Walsh matrix-element formula for the local-frame ground state $|\Phi_0(s, \beta)\rangle$:
$\langle \Phi_0 | P | \Phi_0 \rangle$ vanishes unless $p_j \in \{I, \beta_j\}$ for all
$j \in \Lambda$, in which case it equals $\prod_{x \in \mathrm{supp}(p)} (-1)^{s_x}$. -/
theorem braKet_pauliMatrix_frameGroundKet (Λ : Finset L) (s : L → Bool) (β : L → PauliAxis)
    (p : PauliString Λ) :
    braKet (frameGroundKet Λ s β) (frameGroundKet Λ s β) (pauliMatrix Λ p) =
      if ∀ j : Λ, p j = .I ∨ p j = (β j.1).toSinglePauli then
        ∏ x ∈ pauliSupport p, (if s x then (-1 : ℂ) else 1)
      else 0 := by
  rw [frameGroundKet_def, braKet_pauliMatrix_frameProductKet]
  split_ifs with halign
  · simp only [Fin.val_zero, pow_zero, mul_one]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Λ ↦ p j ≠ .I)]
    have hone : (∏ j ∈ Finset.univ.filter (fun j : Λ ↦ ¬p j ≠ .I),
        if p j = .I then (1 : ℂ) else if s j.1 then -1 else 1) = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      have hI : p j = .I := not_not.mp (Finset.mem_filter.mp hj).2
      simp [hI]
    rw [hone, mul_one, pauliSupport_def, Finset.prod_map]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hne : p j ≠ .I := (Finset.mem_filter.mp hj).2
    simp [hne]
  · rfl

/-- Matrix element of a single-site operator `siteOp Λ j A` between two product states. -/
theorem braKet_siteOp (Λ : Finset L) (j : Λ) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (φ₁ φ₂ : Λ → Fin 2 → ℂ) :
    braKet (productKet Λ φ₁) (productKet Λ φ₂) (siteOp Λ j A) =
      braKet (φ₁ j) (φ₂ j) A *
        ∏ i ∈ Finset.univ.erase j, ∑ a : Fin 2, star (φ₁ i a) * φ₂ i a := by
  rw [braKet_def]
  have hterm : ∀ σ τ : Λ → Fin 2,
      star (productKet Λ φ₁ σ) * siteOp Λ j A σ τ * productKet Λ φ₂ τ =
      if ∀ i : Λ, i ≠ j → σ i = τ i then
        (star (φ₁ j (σ j)) * A (σ j) (τ j) * φ₂ j (τ j)) *
          ∏ i ∈ Finset.univ.erase j, star (φ₁ i (σ i)) * φ₂ i (τ i)
      else 0 := by
    intro σ τ
    rw [siteOp_apply]
    split_ifs with h
    · rw [productKet_apply, productKet_apply,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
        star_mul, star_prod, Finset.prod_mul_distrib]
      ring
    · simp
  simp_rw [hterm]
  let e : ((Λ → Fin 2) × (Λ → Fin 2)) ≃
      ((Fin 2 × Fin 2) × (({i : Λ // i ≠ j} → Fin 2) × ({i : Λ // i ≠ j} → Fin 2))) :=
    { toFun := fun p ↦ ((p.1 j, p.2 j), (fun i ↦ p.1 i.1, fun i ↦ p.2 i.1))
      invFun := fun q ↦
        (fun i ↦ if h : i = j then q.1.1 else q.2.1 ⟨i, h⟩,
         fun i ↦ if h : i = j then q.1.2 else q.2.2 ⟨i, h⟩)
      left_inv := by
        rintro ⟨σ, τ⟩
        refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
        · by_cases h : i = j <;> simp [h]
        · by_cases h : i = j <;> simp [h]
      right_inv := by
        rintro ⟨⟨a, b⟩, ⟨u, v⟩⟩
        refine Prod.ext (Prod.ext (by simp) (by simp))
          (Prod.ext (funext fun i ↦ by simp [i.2]) (funext fun i ↦ by simp [i.2])) }
  rw [← Fintype.sum_prod_type']
  have hrew : (∑ x : (Λ → Fin 2) × (Λ → Fin 2),
      if ∀ i : Λ, i ≠ j → x.1 i = x.2 i then
        (star (φ₁ j (x.1 j)) * A (x.1 j) (x.2 j) * φ₂ j (x.2 j)) *
          ∏ i ∈ Finset.univ.erase j, star (φ₁ i (x.1 i)) * φ₂ i (x.2 i)
      else 0) =
      ∑ q : (Fin 2 × Fin 2) × (({i : Λ // i ≠ j} → Fin 2) × ({i : Λ // i ≠ j} → Fin 2)),
      if q.2.1 = q.2.2 then
        (star (φ₁ j q.1.1) * A q.1.1 q.1.2 * φ₂ j q.1.2) *
          ∏ i : {i : Λ // i ≠ j}, star (φ₁ i.1 (q.2.1 i)) * φ₂ i.1 (q.2.2 i)
      else 0 := by
    refine Fintype.sum_equiv e _ _ fun ⟨σ, τ⟩ ↦ ?_
    have hcond : (∀ i : Λ, i ≠ j → σ i = τ i) ↔
        (fun i : {i : Λ // i ≠ j} ↦ σ i.1) = (fun i : {i : Λ // i ≠ j} ↦ τ i.1) := by
      constructor
      · intro h; exact funext fun i ↦ h i.1 i.2
      · intro h i hi; exact congr_fun h ⟨i, hi⟩
    simp only [e, Equiv.coe_fn_mk, hcond]
    split_ifs
    · congr 1
      refine Finset.prod_bij (fun i hi ↦ (⟨i, Finset.ne_of_mem_erase hi⟩ : {i : Λ // i ≠ j}))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ hEq ↦ congr_arg Subtype.val hEq)
        (fun x _ ↦ ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    · rfl
  rw [hrew, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hsum : (∑ a : Fin 2, ∑ b : Fin 2, ∑ u : {i : Λ // i ≠ j} → Fin 2,
      star (φ₁ j a) * A a b * φ₂ j b *
        ∏ i : {i : Λ // i ≠ j}, star (φ₁ i.1 (u i)) * φ₂ i.1 (u i)) =
      (∑ a : Fin 2, ∑ b : Fin 2, star (φ₁ j a) * A a b * φ₂ j b) *
        (∑ u : {i : Λ // i ≠ j} → Fin 2,
          ∏ i : {i : Λ // i ≠ j}, star (φ₁ i.1 (u i)) * φ₂ i.1 (u i)) := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
  rw [hsum, ← braKet_def,
    ← Fintype.prod_sum (fun (i : {i : Λ // i ≠ j}) (a : Fin 2) ↦ star (φ₁ i.1 a) * φ₂ i.1 a)]
  congr 1
  refine Finset.prod_bij (fun x _ ↦ x.1)
    (fun x _ ↦ Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩)
    (fun _ _ _ _ hEq ↦ Subtype.ext hEq)
    (fun i hi ↦ ⟨⟨i, Finset.ne_of_mem_erase hi⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

/-- Single-defect excited product state $|\Phi_1^{(k)}(s, \beta)\rangle$ differing from
`frameGroundKet Λ s β` only at site $k \in \Lambda$. -/
noncomputable def frameDefectKet (Λ : Finset L) (s : L → Bool) (β : L → PauliAxis) (k : Λ) :
    (Λ → Fin 2) → ℂ :=
  frameProductKet Λ s β (Function.update (fun _ ↦ 0) k 1)

/-- Unfolding formula for `frameDefectKet`. -/
theorem frameDefectKet_def (Λ : Finset L) (s : L → Bool) (β : L → PauliAxis) (k : Λ) :
    frameDefectKet Λ s β k = frameProductKet Λ s β (Function.update (fun _ ↦ 0) k 1) := by rfl

/-- Single-defect Walsh difference formula: for $|\Phi_1^{(k)}\rangle$ differing from
$|\Phi_0\rangle$ only at defect site $k \in \Lambda$,
$\frac{1}{2}(\langle \Phi_1^{(k)} | P | \Phi_1^{(k)} \rangle -
\langle \Phi_0 | P | \Phi_0 \rangle)$ equals
$-\mathbf{1}_{k \in \mathrm{supp}(p)} \mathbf{1}_{p \sim \beta}
\prod_{x \in \mathrm{supp}(p)} (-1)^{s_x}$. -/
theorem half_sub_braKet_pauliMatrix_frameDefectKet (Λ : Finset L) (s : L → Bool)
    (β : L → PauliAxis) (k : Λ) (p : PauliString Λ) :
    (1 / 2 : ℂ) *
        (braKet (frameDefectKet Λ s β k) (frameDefectKet Λ s β k) (pauliMatrix Λ p) -
          braKet (frameGroundKet Λ s β) (frameGroundKet Λ s β) (pauliMatrix Λ p)) =
      if (k : L) ∈ pauliSupport p ∧ ∀ j : Λ, p j = .I ∨ p j = (β j.1).toSinglePauli then
        -(∏ x ∈ pauliSupport p, (if s x then (-1 : ℂ) else 1))
      else 0 := by
  have h0 := braKet_pauliMatrix_frameGroundKet Λ s β p
  by_cases halign : ∀ j : Λ, p j = .I ∨ p j = (β j.1).toSinglePauli
  · have h1 : braKet (frameDefectKet Λ s β k) (frameDefectKet Λ s β k) (pauliMatrix Λ p) =
        (if (k : L) ∈ pauliSupport p then (-1 : ℂ) else 1) *
          braKet (frameGroundKet Λ s β) (frameGroundKet Λ s β) (pauliMatrix Λ p) := by
      rw [frameDefectKet_def, frameGroundKet_def,
        braKet_pauliMatrix_frameProductKet, braKet_pauliMatrix_frameProductKet,
        ite_eq_left_iff.mpr (fun h ↦ absurd halign h),
        ite_eq_left_iff.mpr (fun h ↦ absurd halign h)]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
      have hrest : (∏ j ∈ Finset.univ.erase k,
          if p j = .I then (1 : ℂ)
          else (if s j.1 then -1 else 1) *
            (-1 : ℂ) ^ ((Function.update (fun _ : Λ ↦ (0 : Fin 2)) k 1 j) : ℕ)) =
        ∏ j ∈ Finset.univ.erase k,
          if p j = .I then (1 : ℂ)
          else (if s j.1 then -1 else 1) * (-1 : ℂ) ^ ((0 : Fin 2) : ℕ) := by
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hrest, Function.update_self]
      simp only [mem_pauliSupport_coe_iff]
      by_cases hpk : p k = .I
      · simp [hpk]
      · simp only [hpk, ne_eq, not_false_eq_true, ↓reduceIte, Fin.val_one, pow_one, Fin.val_zero,
          pow_zero, mul_one]
        ring
    rw [h1, h0, ite_eq_left_iff.mpr (fun h ↦ absurd halign h)]
    by_cases hk : (k : L) ∈ pauliSupport p
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h),
        ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hk, halign⟩ h)]
      ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk),
        ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hk)]
      ring
  · have h1 : braKet (frameDefectKet Λ s β k) (frameDefectKet Λ s β k) (pauliMatrix Λ p) = 0 := by
      rw [frameDefectKet_def, braKet_pauliMatrix_frameProductKet,
        ite_eq_right_iff.mpr (fun h ↦ absurd h halign)]
    rw [h1, h0, ite_eq_right_iff.mpr (fun h ↦ absurd h halign),
      ite_eq_right_iff.mpr (fun h ↦ absurd h.2 halign)]
    ring

end DefectAndSiteOp

end ProductStates

/-! ### Non-vacuity witness on a two-site lattice -/

section NonVacuity

open scoped Matrix.Norms.L2Operator in
/-- Concrete non-vacuity witness on the two-site lattice `Fin 2`: the Pauli string $X_0 Z_1$ has
full support, unit operator norm, vanishing conditional expectation onto $\{0\}$, ground-state
expectation $-1$, and single-defect Walsh difference $+1$ at site $0$. -/
example :
    let Λ : Finset (Fin 2) := Finset.univ
    let p : PauliString Λ := fun j ↦ if j.1 = 0 then .X else .Z
    let s : Fin 2 → Bool := fun i ↦ decide (i = 0)
    let β : Fin 2 → PauliAxis := fun i ↦ if i = 0 then .X else .Z
    pauliSupport p = Finset.univ ∧
      ‖pauliMatrix Λ p‖ = 1 ∧
      TauCeti.QuantumSpin.expectation (Finset.subset_univ ({0} : Finset (Fin 2)))
        (pauliMatrix Λ p) = 0 ∧
      braKet (frameGroundKet Λ s β) (frameGroundKet Λ s β) (pauliMatrix Λ p) = -1 ∧
      (1 / 2 : ℂ) *
        (braKet (frameDefectKet Λ s β ⟨0, Finset.mem_univ 0⟩)
            (frameDefectKet Λ s β ⟨0, Finset.mem_univ 0⟩) (pauliMatrix Λ p) -
          braKet (frameGroundKet Λ s β) (frameGroundKet Λ s β) (pauliMatrix Λ p)) = 1 := by
  intro Λ p s β
  have hsupp : pauliSupport p = Finset.univ := by
    ext x
    fin_cases x <;> simp [mem_pauliSupport_iff, p, Λ]
  have halign : ∀ j : Λ, p j = .I ∨ p j = (β j.1).toSinglePauli := by
    rintro ⟨x, _⟩
    fin_cases x <;> simp [p, β]
  refine ⟨hsupp, norm_pauliMatrix Λ p, ?_, ?_, ?_⟩
  · rw [expectation_pauliMatrix, hsupp, ite_eq_right_iff.mpr]
    intro hsub
    have h1 : (1 : Fin 2) ∈ ({0} : Finset (Fin 2)) := hsub (Finset.mem_univ 1)
    simp at h1
  · rw [braKet_pauliMatrix_frameGroundKet, ite_eq_left_iff.mpr (fun h ↦ absurd halign h), hsupp]
    simp [s]
  · rw [half_sub_braKet_pauliMatrix_frameDefectKet, hsupp]
    simp [halign, s]

end NonVacuity

end PaperLib.QuantumInformation

end
