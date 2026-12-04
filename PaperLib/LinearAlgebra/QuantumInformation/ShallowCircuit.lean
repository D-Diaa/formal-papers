module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shallow Quantum Circuits, Geometric Locality, and Lightcone Bounds

This module formalizes shallow quantum circuits on an arbitrary finite qubit register `V : Type*`,
operator support predicates on computational-basis matrices `Matrix (V → Bool) (V → Bool) ℂ`,
geometric locality relative to an interaction graph `G : SimpleGraph V`, lightcone cardinality
bounds, and the Heisenberg causal lightcone theorem:
1. Two-qubit gates (`TwoQubitGate`), their two-element support (`TwoQubitGate.support`), special
   unitarity (`TwoQubitGate.IsSU4`), and full-register unitary embedding (`TwoQubitGate.embed`),
   including unitarity and commutativity of disjointly supported gates.
2. Computational-basis matrix support (`IsQubitSupportedOn`), closure under monotonicity, identity,
   linear combinations, multiplication, conjugate transpose, and conjugation by two-qubit gates.
3. Parallel circuit layers (`CircuitLayer`), quantum circuits (`QuantumCircuit`), depth, gate-set
   membership (`QuantumCircuit.IsOverGateSet`), $\mathrm{SU}(4)$ circuits
   (`QuantumCircuit.IsSU4Circuit`), and ancilla-assisted implementation (`ImplementsWithAncilla`).
4. Geometric locality (`IsGeoLocal`), graph-distance lightcones (`lightcone`, `lightconeFinset`),
   the exponential ball bound `card_lightconeFinset_le`, the Heisenberg causal lightcone bound
   `QuantumCircuit.conj_isQubitSupportedOn_lightcone`, the extended ancilla graph
   `extendedGraph`, the $k$-dimensional lattice graph `latticeGraph`, and a concrete non-trivial
   $\mathrm{SU}(4)$ circuit witness on a $1$-dimensional lattice.

All results are proved under standard Lean axioms.

## Main declarations

- `QuantumInformation.TwoQubitGate`, `QuantumInformation.TwoQubitGate.support`,
  `QuantumInformation.TwoQubitGate.IsSU4`, `QuantumInformation.TwoQubitGate.embed`,
  `QuantumInformation.TwoQubitGate.embed_mem_unitaryGroup`,
  `QuantumInformation.TwoQubitGate.embed_mul_comm_of_disjoint`,
  `QuantumInformation.TwoQubitGate.embed_conj_eq_self_of_disjoint`,
  `QuantumInformation.TwoQubitGate.embed_conj_isQubitSupportedOn`.
- `QuantumInformation.IsQubitSupportedOn`, `QuantumInformation.isQubitSupportedOn_iff`,
  `QuantumInformation.isQubitSupportedOn_mono`, `QuantumInformation.isQubitSupportedOn_one`,
  `QuantumInformation.isQubitSupportedOn_add`, `QuantumInformation.isQubitSupportedOn_smul`,
  `QuantumInformation.isQubitSupportedOn_mul`,
  `QuantumInformation.isQubitSupportedOn_conjTranspose`,
  `QuantumInformation.isQubitSupportedOn_embed`.
- `QuantumInformation.CircuitLayer`, `QuantumInformation.CircuitLayer.unitary`,
  `QuantumInformation.CircuitLayer.unitary_mem_unitaryGroup`,
  `QuantumInformation.QuantumCircuit`, `QuantumInformation.QuantumCircuit.depth`,
  `QuantumInformation.QuantumCircuit.unitary`,
  `QuantumInformation.QuantumCircuit.unitary_mem_unitaryGroup`,
  `QuantumInformation.QuantumCircuit.IsOverGateSet`,
  `QuantumInformation.QuantumCircuit.IsSU4Circuit`,
  `QuantumInformation.ImplementsWithAncilla`.
- `QuantumInformation.TwoQubitGate.IsGeoLocal`, `QuantumInformation.CircuitLayer.IsGeoLocal`,
  `QuantumInformation.QuantumCircuit.IsGeoLocal`, `QuantumInformation.lightcone`,
  `QuantumInformation.lightconeFinset`, `QuantumInformation.card_lightconeFinset_le`,
  `QuantumInformation.CircuitLayer.conj_isQubitSupportedOn_step`,
  `QuantumInformation.QuantumCircuit.conj_isQubitSupportedOn_lightcone`.
- `QuantumInformation.extendedGraph`, `QuantumInformation.extendedGraph_adj_iff`,
  `QuantumInformation.degree_extendedGraph_le`, `QuantumInformation.latticeGraph`,
  `QuantumInformation.latticeGraph_adj_iff`, `QuantumInformation.degree_latticeGraph_le`,
  `QuantumInformation.nonTrivialSU4LatticeCircuit`.
-/

public section

namespace QuantumInformation

open Matrix
open scoped Matrix

/-! ### Two-qubit gates and operator support -/

/-- A two-qubit unitary gate acting on two distinct qubits `q₁` and `q₂` of a register `V`. -/
structure TwoQubitGate (V : Type*) where
  /-- The first qubit index on which the gate acts. -/
  q₁ : V
  /-- The second qubit index on which the gate acts. -/
  q₂ : V
  /-- The two target qubits are distinct. -/
  hne : q₁ ≠ q₂
  /-- The $4 \times 4$ unitary matrix defining the action on `(q₁, q₂)`. -/
  unitary : Matrix.unitaryGroup (Bool × Bool) ℂ

/-- The two-element qubit support `{g.q₁, g.q₂}` of a two-qubit gate `g`. -/
def TwoQubitGate.support {V : Type*} [DecidableEq V] (g : TwoQubitGate V) : Finset V :=
  {g.q₁, g.q₂}

/-- Unfolding lemma for `TwoQubitGate.support`. -/
theorem TwoQubitGate.support_def {V : Type*} [DecidableEq V] (g : TwoQubitGate V) :
    g.support = {g.q₁, g.q₂} := by rfl

/-- Membership characterization for `TwoQubitGate.support`. -/
@[simp]
theorem TwoQubitGate.mem_support_iff {V : Type*} [DecidableEq V] (g : TwoQubitGate V) (v : V) :
    v ∈ g.support ↔ v = g.q₁ ∨ v = g.q₂ := by
  simp [TwoQubitGate.support_def]

/-- Every two-qubit gate has support of cardinality `2`. -/
@[simp]
theorem TwoQubitGate.card_support {V : Type*} [DecidableEq V] (g : TwoQubitGate V) :
    g.support.card = 2 := by
  rw [TwoQubitGate.support_def, Finset.card_pair g.hne]

/-- Predicate asserting that the underlying $4 \times 4$ unitary of `g` lies in $\mathrm{SU}(4)$. -/
def TwoQubitGate.IsSU4 {V : Type*} (g : TwoQubitGate V) : Prop :=
  (g.unitary : Matrix (Bool × Bool) (Bool × Bool) ℂ).det = 1

/-- Unfolding equivalence for `TwoQubitGate.IsSU4`. -/
@[simp]
theorem TwoQubitGate.isSU4_iff {V : Type*} (g : TwoQubitGate V) :
    g.IsSU4 ↔ (g.unitary : Matrix (Bool × Bool) (Bool × Bool) ℂ).det = 1 := by
  rfl

/-- Embedding of a two-qubit gate `g` as a full-register matrix on `V → Bool`, acting by
`g.unitary` on `(g.q₁, g.q₂)` and as the identity on all other qubits. -/
noncomputable def TwoQubitGate.embed {V : Type*} [DecidableEq V] (g : TwoQubitGate V) :
    Matrix (V → Bool) (V → Bool) ℂ :=
  Matrix.of fun x y ↦
    @ite _ (∀ v, v ∉ g.support → x v = y v) (Classical.dec _)
      ((g.unitary : Matrix (Bool × Bool) (Bool × Bool) ℂ) (x g.q₁, x g.q₂) (y g.q₁, y g.q₂)) 0

/-- Unfolding lemma for `TwoQubitGate.embed`. -/
theorem TwoQubitGate.embed_def {V : Type*} [DecidableEq V] (g : TwoQubitGate V) :
    g.embed = Matrix.of fun x y ↦
      @ite _ (∀ v, v ∉ g.support → x v = y v) (Classical.dec _)
        ((g.unitary : Matrix (Bool × Bool) (Bool × Bool) ℂ) (x g.q₁, x g.q₂) (y g.q₁, y g.q₂))
        0 := by rfl

/-- Entrywise evaluation of `TwoQubitGate.embed` when `x` and `y` agree outside `{g.q₁, g.q₂}`. -/
theorem TwoQubitGate.embed_apply_of_agree {V : Type*} [DecidableEq V] (g : TwoQubitGate V)
    {x y : V → Bool} (h : ∀ v, v ≠ g.q₁ → v ≠ g.q₂ → x v = y v) :
    g.embed x y =
      (g.unitary : Matrix (Bool × Bool) (Bool × Bool) ℂ) (x g.q₁, x g.q₂) (y g.q₁, y g.q₂) := by
  have h' : ∀ v, v ∉ g.support → x v = y v := fun v hv ↦ by
    rw [TwoQubitGate.mem_support_iff, not_or] at hv
    exact h v hv.1 hv.2
  rw [TwoQubitGate.embed_def, Matrix.of_apply]
  simp only [eq_true h', ↓reduceIte]

/-- Entrywise evaluation of `TwoQubitGate.embed` when `x` and `y` disagree outside
`{g.q₁, g.q₂}`. -/
theorem TwoQubitGate.embed_apply_of_not_agree {V : Type*} [DecidableEq V] (g : TwoQubitGate V)
    {x y : V → Bool} (h : ¬ ∀ v, v ≠ g.q₁ → v ≠ g.q₂ → x v = y v) :
    g.embed x y = 0 := by
  have h' : ¬ ∀ v, v ∉ g.support → x v = y v := fun hs ↦ h fun v h1 h2 ↦ hs v (by simp [h1, h2])
  rw [TwoQubitGate.embed_def, Matrix.of_apply]
  simp only [h', ↓reduceIte]

/-- Entrywise evaluation of `TwoQubitGate.embed` on a finite register. -/
@[simp]
theorem TwoQubitGate.embed_apply {V : Type*} [Fintype V] [DecidableEq V] (g : TwoQubitGate V)
    (x y : V → Bool) :
    g.embed x y =
      if ∀ v, v ≠ g.q₁ → v ≠ g.q₂ → x v = y v then
        (g.unitary : Matrix (Bool × Bool) (Bool × Bool) ℂ) (x g.q₁, x g.q₂) (y g.q₁, y g.q₂)
      else 0 := by
  by_cases h : ∀ v, v ≠ g.q₁ → v ≠ g.q₂ → x v = y v
  · rw [g.embed_apply_of_agree h]; simp only [eq_true h, ↓reduceIte]
  · rw [g.embed_apply_of_not_agree h]; simp only [h, ↓reduceIte]

/-- Entrywise evaluation of the conjugate transpose of `TwoQubitGate.embed`. -/
theorem TwoQubitGate.embed_conjTranspose_apply {V : Type*} [Fintype V] [DecidableEq V]
    (g : TwoQubitGate V) (x y : V → Bool) :
    g.embedᴴ x y =
      if ∀ v, v ≠ g.q₁ → v ≠ g.q₂ → x v = y v then
        (g.unitary : Matrix (Bool × Bool) (Bool × Bool) ℂ)ᴴ (x g.q₁, x g.q₂) (y g.q₁, y g.q₂)
      else 0 := by
  rw [Matrix.conjTranspose_apply, TwoQubitGate.embed_apply]
  have hsym :
      (∀ v, v ≠ g.q₁ → v ≠ g.q₂ → y v = x v) ↔ (∀ v, v ≠ g.q₁ → v ≠ g.q₂ → x v = y v) :=
    ⟨fun h v h1 h2 ↦ (h v h1 h2).symm, fun h v h1 h2 ↦ (h v h1 h2).symm⟩
  by_cases h : ∀ v, v ≠ g.q₁ → v ≠ g.q₂ → x v = y v
  · simp only [eq_true h, eq_true (hsym.mpr h), ↓reduceIte, Matrix.conjTranspose_apply]
  · have h' : ¬ ∀ v, v ≠ g.q₁ → v ≠ g.q₂ → y v = x v := fun hy ↦ h (hsym.mp hy)
    simp [h, h']

/-- Predicate asserting that a qubit operator `A` acts trivially (as the identity) outside `S`. -/
def IsQubitSupportedOn {V : Type*} (S : Finset V)
    (A : Matrix (V → Bool) (V → Bool) ℂ) : Prop :=
  ∃ B : Matrix (S → Bool) (S → Bool) ℂ,
    (∀ x y : V → Bool, (∀ v, v ∉ S → x v = y v) →
      A x y = B (fun v ↦ x v.1) (fun v ↦ y v.1)) ∧
    (∀ x y : V → Bool, ¬ (∀ v, v ∉ S → x v = y v) → A x y = 0)

/-- Unfolding equivalence for `IsQubitSupportedOn`. -/
theorem isQubitSupportedOn_iff {V : Type*} (S : Finset V)
    (A : Matrix (V → Bool) (V → Bool) ℂ) :
    IsQubitSupportedOn S A ↔
      ∃ B : Matrix (S → Bool) (S → Bool) ℂ,
        (∀ x y : V → Bool, (∀ v, v ∉ S → x v = y v) →
          A x y = B (fun v ↦ x v.1) (fun v ↦ y v.1)) ∧
        (∀ x y : V → Bool, ¬ (∀ v, v ∉ S → x v = y v) → A x y = 0) := by
  rfl

/-- Patching a bitstring `x` on a finite set `S` with values given by `b : S → Bool`. -/
private def patchSet {V : Type*} [DecidableEq V] (S : Finset V) (x : V → Bool)
    (b : S → Bool) : V → Bool :=
  fun v ↦ if hv : v ∈ S then b ⟨v, hv⟩ else x v

private theorem patchSet_injective {V : Type*} [DecidableEq V] (S : Finset V) (x : V → Bool) :
    Function.Injective (patchSet S x) := fun _ _ h ↦
  funext fun v ↦ by simpa [patchSet, v.2] using congr_fun h v.1

private theorem patchSet_eq_self_of_agree {V : Type*} [DecidableEq V] (S : Finset V)
    {x z : V → Bool} (h : ∀ v, v ∉ S → x v = z v) :
    patchSet S x (fun v ↦ z v.1) = z := by
  funext v; by_cases hv : v ∈ S <;> simp [patchSet, hv, h]

/-- Support monotonicity: an operator supported on `S₁` is supported on any superset `S₂`. -/
theorem isQubitSupportedOn_mono {V : Type*} {S₁ S₂ : Finset V} (h : S₁ ⊆ S₂)
    {A : Matrix (V → Bool) (V → Bool) ℂ} (hA : IsQubitSupportedOn S₁ A) :
    IsQubitSupportedOn S₂ A := by
  classical
  rcases hA with ⟨B, hBp, hBn⟩
  refine ⟨Matrix.of fun x₂ y₂ ↦
    if ∀ v : S₂, v.1 ∉ S₁ → x₂ v = y₂ v then
      B (fun v ↦ x₂ ⟨v.1, h v.2⟩) (fun v ↦ y₂ ⟨v.1, h v.2⟩)
    else 0, fun x y hxy ↦ ?_, fun x y hxy ↦ ?_⟩
  · rw [Matrix.of_apply]
    by_cases h₁ : ∀ v, v ∉ S₁ → x v = y v
    · have h₃ : ∀ v : S₂, v.1 ∉ S₁ → x v.1 = y v.1 := fun v hv ↦ h₁ v.1 hv
      rw [hBp x y h₁]; simp only [eq_true h₃, ↓reduceIte]
    · have h₃ : ¬ ∀ v : S₂, v.1 ∉ S₁ → x v.1 = y v.1 := fun hc ↦
        h₁ fun v hv ↦ if hv₂ : v ∈ S₂ then hc ⟨v, hv₂⟩ hv else hxy v hv₂
      rw [hBn x y h₁]; simp only [h₃, ↓reduceIte]
  · exact hBn x y fun h₁ ↦ hxy fun v hv ↦ h₁ v fun hv₁ ↦ hv (h hv₁)

/-- The zero operator is supported on every subset `S`. -/
@[simp]
theorem isQubitSupportedOn_zero {V : Type*} (S : Finset V) :
    IsQubitSupportedOn S (0 : Matrix (V → Bool) (V → Bool) ℂ) :=
  ⟨0, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- The identity operator is supported on every subset `S`. -/
@[simp]
theorem isQubitSupportedOn_one {V : Type*} [Fintype V] (S : Finset V) :
    IsQubitSupportedOn S (1 : Matrix (V → Bool) (V → Bool) ℂ) := by
  classical
  refine ⟨1, fun x y hxy ↦ ?_, fun x y hxy ↦ ?_⟩
  · by_cases heq : x = y
    · subst heq; simp
    · rw [Matrix.one_apply_ne heq]
      exact (Matrix.one_apply_ne fun hS ↦ heq <| funext fun v ↦
        if hv : v ∈ S then congr_fun hS ⟨v, hv⟩ else hxy v hv).symm
  · exact Matrix.one_apply_ne fun heq ↦ hxy (by subst heq; intro _ _; rfl)

/-- Operators supported on `S` are closed under addition. -/
theorem isQubitSupportedOn_add {V : Type*} {S : Finset V}
    {A₁ A₂ : Matrix (V → Bool) (V → Bool) ℂ}
    (h₁ : IsQubitSupportedOn S A₁) (h₂ : IsQubitSupportedOn S A₂) :
    IsQubitSupportedOn S (A₁ + A₂) := by
  rcases h₁ with ⟨B₁, h1p, h1n⟩; rcases h₂ with ⟨B₂, h2p, h2n⟩
  refine ⟨B₁ + B₂, fun x y h ↦ ?_, fun x y h ↦ ?_⟩
  · simp [h1p x y h, h2p x y h]
  · simp [h1n x y h, h2n x y h]

/-- Operators supported on `S` are closed under scalar multiplication. -/
theorem isQubitSupportedOn_smul {V : Type*} {S : Finset V} (c : ℂ)
    {A : Matrix (V → Bool) (V → Bool) ℂ} (hA : IsQubitSupportedOn S A) :
    IsQubitSupportedOn S (c • A) := by
  rcases hA with ⟨B, hBp, hBn⟩
  refine ⟨c • B, fun x y h ↦ ?_, fun x y h ↦ ?_⟩
  · simp [hBp x y h]
  · simp [hBn x y h]

/-- Operators supported on `S` are closed under conjugate transpose. -/
theorem isQubitSupportedOn_conjTranspose {V : Type*} {S : Finset V}
    {A : Matrix (V → Bool) (V → Bool) ℂ} (hA : IsQubitSupportedOn S A) :
    IsQubitSupportedOn S Aᴴ := by
  rcases hA with ⟨B, hBp, hBn⟩
  refine ⟨Bᴴ, fun x y h ↦ ?_, fun x y h ↦ ?_⟩
  · simp [Matrix.conjTranspose_apply, hBp y x fun v hv ↦ (h v hv).symm]
  · have h' : ¬ ∀ v, v ∉ S → y v = x v := fun hy ↦ h fun v hv ↦ (hy v hv).symm
    simp [Matrix.conjTranspose_apply, hBn y x h']

/-- Operators supported on `S` are closed under matrix multiplication. -/
theorem isQubitSupportedOn_mul {V : Type*} [Fintype V] [DecidableEq V] {S : Finset V}
    {A₁ A₂ : Matrix (V → Bool) (V → Bool) ℂ}
    (h₁ : IsQubitSupportedOn S A₁) (h₂ : IsQubitSupportedOn S A₂) :
    IsQubitSupportedOn S (A₁ * A₂) := by
  classical
  rcases h₁ with ⟨B₁, h1p, h1n⟩; rcases h₂ with ⟨B₂, h2p, h2n⟩
  refine ⟨B₁ * B₂, fun x y hxy ↦ ?_, fun x y hxy ↦ ?_⟩
  · rw [Matrix.mul_apply, Matrix.mul_apply]
    let f : (S → Bool) → (V → Bool) := patchSet S x
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
    · rw [Finset.sum_image (fun _ _ _ _ hab ↦ patchSet_injective S x hab)]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hxb : ∀ v, v ∉ S → x v = f b v := fun v hv ↦ by simp [f, patchSet, hv]
      have hby : ∀ v, v ∉ S → f b v = y v := fun v hv ↦ by simp [f, patchSet, hv, hxy v hv]
      rw [h1p x (f b) hxb, h2p (f b) y hby]
      have hfb : (fun v : S ↦ f b v.1) = b := funext fun v ↦ by simp [f, patchSet, v.2]
      rw [hfb]
    · intro z _ hz
      by_cases hxz : ∀ v, v ∉ S → x v = z v
      · exact (hz (Finset.mem_image.mpr
          ⟨fun v ↦ z v.1, Finset.mem_univ _, patchSet_eq_self_of_agree S hxz⟩)).elim
      · rw [h1n x z hxz, zero_mul]
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    by_cases hxz : ∀ v, v ∉ S → x v = z v
    · have hzy : ¬ (∀ v, v ∉ S → z v = y v) := fun h ↦
        hxy fun v hv ↦ (hxz v hv).trans (h v hv)
      rw [h2n z y hzy, mul_zero]
    · rw [h1n x z hxz, zero_mul]

/-- The embedded two-qubit gate `g.embed` is supported on `g.support`. -/
theorem isQubitSupportedOn_embed {V : Type*} [DecidableEq V] (g : TwoQubitGate V) :
    IsQubitSupportedOn g.support g.embed := by
  have hq₁ : g.q₁ ∈ g.support := by simp
  have hq₂ : g.q₂ ∈ g.support := by simp
  refine ⟨Matrix.of fun a b ↦
    (g.unitary : Matrix (Bool × Bool) (Bool × Bool) ℂ)
      (a ⟨g.q₁, hq₁⟩, a ⟨g.q₂, hq₂⟩) (b ⟨g.q₁, hq₁⟩, b ⟨g.q₂, hq₂⟩),
    fun x y h ↦ ?_, fun x y h ↦ ?_⟩
  · rw [TwoQubitGate.embed_def, Matrix.of_apply, Matrix.of_apply]
    simp only [eq_true h, ↓reduceIte]
  · rw [TwoQubitGate.embed_def, Matrix.of_apply]
    simp only [h, ↓reduceIte]

/-- The embedding `g.embed` of any two-qubit gate is a unitary matrix on `V → Bool`. -/
theorem TwoQubitGate.embed_mem_unitaryGroup {V : Type*} [Fintype V] [DecidableEq V]
    (g : TwoQubitGate V) :
    g.embed ∈ Matrix.unitaryGroup (V → Bool) ℂ := by
  classical
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext x y
  rw [Matrix.mul_apply]
  have hU : (g.unitary : Matrix (Bool × Bool) (Bool × Bool) ℂ)ᴴ *
      (g.unitary : Matrix (Bool × Bool) (Bool × Bool) ℂ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp g.unitary.2
  by_cases hxy : ∀ v, v ≠ g.q₁ → v ≠ g.q₂ → x v = y v
  · let patch2 : (Bool × Bool) → (V → Bool) := fun b v ↦
      if v = g.q₁ then b.1 else if v = g.q₂ then b.2 else x v
    have hpatch_inj : Function.Injective patch2 := fun b₁ b₂ h ↦ by
      have h1 := congr_fun h g.q₁; have h2 := congr_fun h g.q₂
      simp only [patch2, ↓reduceIte, g.hne.symm] at h1 h2; exact Prod.ext h1 h2
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image patch2))]
    · rw [Finset.sum_image (fun _ _ _ _ hab ↦ hpatch_inj hab)]
      have hsum :
          ∑ b : Bool × Bool, g.embedᴴ x (patch2 b) * g.embed (patch2 b) y =
            ((g.unitary : Matrix (Bool × Bool) (Bool × Bool) ℂ)ᴴ *
              (g.unitary : Matrix (Bool × Bool) (Bool × Bool) ℂ))
              (x g.q₁, x g.q₂) (y g.q₁, y g.q₂) := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        have hxb : ∀ v, v ≠ g.q₁ → v ≠ g.q₂ → x v = patch2 b v := fun v h1 h2 ↦ by
          simp [patch2, h1, h2]
        have hby : ∀ v, v ≠ g.q₁ → v ≠ g.q₂ → patch2 b v = y v := fun v h1 h2 ↦ by
          simp [patch2, h1, h2, hxy v h1 h2]
        rw [TwoQubitGate.embed_conjTranspose_apply, TwoQubitGate.embed_apply]
        simp only [eq_true hxb, eq_true hby, ↓reduceIte]
        simp [patch2, g.hne.symm]
      rw [hsum, hU]
      by_cases heq : x = y
      · subst heq; simp
      · rw [Matrix.one_apply_ne heq]
        refine Matrix.one_apply_ne fun hp ↦ heq <| funext fun v ↦ ?_
        by_cases h1 : v = g.q₁
        · subst h1; exact congr_arg Prod.fst hp
        · by_cases h2 : v = g.q₂
          · subst h2; exact congr_arg Prod.snd hp
          · exact hxy v h1 h2
    · intro z _ hz
      by_cases hxz : ∀ v, v ≠ g.q₁ → v ≠ g.q₂ → x v = z v
      · exfalso; apply hz
        refine Finset.mem_image.mpr ⟨(z g.q₁, z g.q₂), Finset.mem_univ _, funext fun v ↦ ?_⟩
        by_cases h1 : v = g.q₁
        · subst h1; simp [patch2]
        · by_cases h2 : v = g.q₂
          · subst h2; simp [patch2, g.hne.symm]
          · simp [patch2, h1, h2, hxz v h1 h2]
      · rw [TwoQubitGate.embed_conjTranspose_apply]; simp [hxz]
  · have hne : x ≠ y := fun h ↦ hxy (by subst h; intro v _ _; rfl)
    rw [Matrix.one_apply_ne hne]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    by_cases hxz : ∀ v, v ≠ g.q₁ → v ≠ g.q₂ → x v = z v
    · have hzy : ¬ (∀ v, v ≠ g.q₁ → v ≠ g.q₂ → z v = y v) := fun h ↦
        hxy fun v h1 h2 ↦ (hxz v h1 h2).trans (h v h1 h2)
      rw [TwoQubitGate.embed_apply]; simp [hzy]
    · rw [TwoQubitGate.embed_conjTranspose_apply]; simp [hxz]

/-- Entrywise formula for the product of two operators with disjoint supports. -/
private theorem mul_apply_of_disjoint_support {V : Type*} [Fintype V] [DecidableEq V]
    {S₁ S₂ : Finset V} {A₁ A₂ : Matrix (V → Bool) (V → Bool) ℂ}
    {B₁ : Matrix (S₁ → Bool) (S₁ → Bool) ℂ} {B₂ : Matrix (S₂ → Bool) (S₂ → Bool) ℂ}
    (hB₁_pos : ∀ x y, (∀ v, v ∉ S₁ → x v = y v) →
      A₁ x y = B₁ (fun v ↦ x v.1) (fun v ↦ y v.1))
    (hB₁_neg : ∀ x y, ¬ (∀ v, v ∉ S₁ → x v = y v) → A₁ x y = 0)
    (hB₂_pos : ∀ x y, (∀ v, v ∉ S₂ → x v = y v) →
      A₂ x y = B₂ (fun v ↦ x v.1) (fun v ↦ y v.1))
    (hB₂_neg : ∀ x y, ¬ (∀ v, v ∉ S₂ → x v = y v) → A₂ x y = 0)
    (hdisj : Disjoint S₁ S₂) (x y : V → Bool) :
    ((∀ v, v ∉ S₁ → v ∉ S₂ → x v = y v) →
      (A₁ * A₂) x y =
        B₁ (fun v ↦ x v.1) (fun v ↦ y v.1) * B₂ (fun v ↦ x v.1) (fun v ↦ y v.1)) ∧
    (¬ (∀ v, v ∉ S₁ → v ∉ S₂ → x v = y v) → (A₁ * A₂) x y = 0) := by
  classical
  constructor
  · intro hxy
    rw [Matrix.mul_apply]
    let z₀ : V → Bool := fun v ↦ if v ∈ S₁ then y v else x v
    rw [Finset.sum_eq_single z₀]
    · have hx : ∀ v, v ∉ S₁ → x v = z₀ v := fun v hv ↦ by simp [z₀, hv]
      have hy : ∀ v, v ∉ S₂ → z₀ v = y v := fun v hv₂ ↦ by
        by_cases hv₁ : v ∈ S₁
        · simp [z₀, hv₁]
        · simp [z₀, hv₁, hxy v hv₁ hv₂]
      rw [hB₁_pos x z₀ hx, hB₂_pos z₀ y hy]
      have h1 : (fun v : S₁ ↦ z₀ v.1) = fun v : S₁ ↦ y v.1 := funext fun v ↦ by simp [z₀, v.2]
      have h2 : (fun v : S₂ ↦ z₀ v.1) = fun v : S₂ ↦ x v.1 :=
        funext fun v ↦ by simp [z₀, Finset.disjoint_right.mp hdisj v.2]
      rw [h1, h2]
    · intro z _ hne
      by_cases hx : ∀ v, v ∉ S₁ → x v = z v
      · by_cases hy : ∀ v, v ∉ S₂ → z v = y v
        · exfalso; apply hne; funext v
          by_cases hv₁ : v ∈ S₁
          · simp [z₀, hv₁, hy v (Finset.disjoint_left.mp hdisj hv₁)]
          · simp [z₀, hv₁, (hx v hv₁).symm]
        · rw [hB₂_neg z y hy, mul_zero]
      · rw [hB₁_neg x z hx, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro hxy
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    by_cases hx : ∀ v, v ∉ S₁ → x v = z v
    · have hy : ¬ (∀ v, v ∉ S₂ → z v = y v) := fun h ↦
        hxy fun v hv₁ hv₂ ↦ (hx v hv₁).trans (h v hv₂)
      rw [hB₂_neg z y hy, mul_zero]
    · rw [hB₁_neg x z hx, zero_mul]

/-- Two operators supported on disjoint qubit subsets commute. -/
private theorem mul_comm_of_disjoint_support {V : Type*} [Fintype V] [DecidableEq V]
    {S₁ S₂ : Finset V} {A₁ A₂ : Matrix (V → Bool) (V → Bool) ℂ}
    (h₁ : IsQubitSupportedOn S₁ A₁) (h₂ : IsQubitSupportedOn S₂ A₂)
    (hdisj : Disjoint S₁ S₂) :
    A₁ * A₂ = A₂ * A₁ := by
  classical
  rcases h₁ with ⟨B₁, h1p, h1n⟩; rcases h₂ with ⟨B₂, h2p, h2n⟩
  ext x y
  have hf := mul_apply_of_disjoint_support h1p h1n h2p h2n hdisj x y
  have hg := mul_apply_of_disjoint_support h2p h2n h1p h1n hdisj.symm x y
  by_cases hxy : ∀ v, v ∉ S₁ → v ∉ S₂ → x v = y v
  · have hxy' : ∀ v, v ∉ S₂ → v ∉ S₁ → x v = y v := fun v h2 h1 ↦ hxy v h1 h2
    rw [hf.1 hxy, hg.1 hxy', mul_comm]
  · have hxy' : ¬ (∀ v, v ∉ S₂ → v ∉ S₁ → x v = y v) := fun h ↦ hxy fun v h1 h2 ↦ h v h2 h1
    rw [hf.2 hxy, hg.2 hxy']

/-- Embedded two-qubit gates with disjoint supports commute. -/
theorem TwoQubitGate.embed_mul_comm_of_disjoint {V : Type*} [Fintype V] [DecidableEq V]
    {g₁ g₂ : TwoQubitGate V} (h : Disjoint g₁.support g₂.support) :
    g₁.embed * g₂.embed = g₂.embed * g₁.embed :=
  mul_comm_of_disjoint_support (isQubitSupportedOn_embed g₁) (isQubitSupportedOn_embed g₂) h

/-- Conjugation by a two-qubit gate fixes any operator supported on a disjoint qubit subset. -/
theorem TwoQubitGate.embed_conj_eq_self_of_disjoint {V : Type*} [Fintype V] [DecidableEq V]
    {g : TwoQubitGate V} {S : Finset V} {A : Matrix (V → Bool) (V → Bool) ℂ}
    (hA : IsQubitSupportedOn S A) (hdisj : Disjoint g.support S) :
    g.embedᴴ * A * g.embed = A := by
  have hcomm : g.embed * A = A * g.embed :=
    mul_comm_of_disjoint_support (isQubitSupportedOn_embed g) hA hdisj
  have hunit : g.embedᴴ * g.embed = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp g.embed_mem_unitaryGroup
  calc g.embedᴴ * A * g.embed = g.embedᴴ * (A * g.embed) := by rw [Matrix.mul_assoc]
    _ = g.embedᴴ * (g.embed * A) := by rw [hcomm]
    _ = (g.embedᴴ * g.embed) * A := by rw [Matrix.mul_assoc]
    _ = A := by rw [hunit, Matrix.one_mul]

/-- Conjugating an operator supported on `S` by a two-qubit gate `g` produces an operator
supported on `S ∪ g.support`. -/
theorem TwoQubitGate.embed_conj_isQubitSupportedOn {V : Type*} [Fintype V] [DecidableEq V]
    {g : TwoQubitGate V} {S : Finset V} {A : Matrix (V → Bool) (V → Bool) ℂ}
    (hA : IsQubitSupportedOn S A) :
    IsQubitSupportedOn (S ∪ g.support) (g.embedᴴ * A * g.embed) := by
  have hg : IsQubitSupportedOn (S ∪ g.support) g.embed :=
    isQubitSupportedOn_mono Finset.subset_union_right (isQubitSupportedOn_embed g)
  exact isQubitSupportedOn_mul
    (isQubitSupportedOn_mul (isQubitSupportedOn_conjTranspose hg)
      (isQubitSupportedOn_mono Finset.subset_union_left hA)) hg

/-! ### Circuit layers, quantum circuits, and ancilla implementation -/

/-- A parallel layer of two-qubit gates acting on pairwise disjoint supports. -/
structure CircuitLayer (V : Type*) [DecidableEq V] where
  /-- The list of two-qubit gates in the layer. -/
  gates : List (TwoQubitGate V)
  /-- Pairwise disjointness of gate supports within the layer. -/
  pairwise_disjoint : gates.Pairwise (fun g₁ g₂ ↦ Disjoint g₁.support g₂.support)

/-- The unitary matrix implemented by a single circuit layer. -/
noncomputable def CircuitLayer.unitary {V : Type*} [Fintype V] [DecidableEq V]
    (L : CircuitLayer V) : Matrix (V → Bool) (V → Bool) ℂ :=
  (L.gates.map TwoQubitGate.embed).prod

/-- Unfolding lemma for `CircuitLayer.unitary`. -/
theorem CircuitLayer.unitary_def {V : Type*} [Fintype V] [DecidableEq V]
    (L : CircuitLayer V) :
    L.unitary = (L.gates.map TwoQubitGate.embed).prod := by rfl

/-- The empty circuit layer implements the identity matrix. -/
@[simp]
theorem CircuitLayer.unitary_nil {V : Type*} [Fintype V] [DecidableEq V] :
    (CircuitLayer.mk ([] : List (TwoQubitGate V)) List.Pairwise.nil).unitary = 1 := by
  simp [CircuitLayer.unitary_def]

/-- Every circuit layer implements a unitary matrix. -/
theorem CircuitLayer.unitary_mem_unitaryGroup {V : Type*} [Fintype V] [DecidableEq V]
    (L : CircuitLayer V) :
    L.unitary ∈ Matrix.unitaryGroup (V → Bool) ℂ := by
  rw [CircuitLayer.unitary_def]
  refine Submonoid.list_prod_mem (Matrix.unitaryGroup (V → Bool) ℂ) fun M hM ↦ ?_
  rcases List.mem_map.mp hM with ⟨g, _, rfl⟩
  exact g.embed_mem_unitaryGroup

/-- A layered quantum circuit built from a finite sequence of parallel two-qubit gate layers. -/
structure QuantumCircuit (V : Type*) [DecidableEq V] where
  /-- The list of layers composing the circuit. -/
  layers : List (CircuitLayer V)

/-- The depth of a quantum circuit, defined as its number of layers. -/
def QuantumCircuit.depth {V : Type*} [DecidableEq V] (C : QuantumCircuit V) : ℕ :=
  C.layers.length

/-- Unfolding lemma for `QuantumCircuit.depth`. -/
theorem QuantumCircuit.depth_def {V : Type*} [DecidableEq V] (C : QuantumCircuit V) :
    C.depth = C.layers.length := by rfl

/-- The total unitary matrix implemented by a quantum circuit. -/
noncomputable def QuantumCircuit.unitary {V : Type*} [Fintype V] [DecidableEq V]
    (C : QuantumCircuit V) : Matrix (V → Bool) (V → Bool) ℂ :=
  (C.layers.map CircuitLayer.unitary).prod

/-- Unfolding lemma for `QuantumCircuit.unitary`. -/
theorem QuantumCircuit.unitary_def {V : Type*} [Fintype V] [DecidableEq V]
    (C : QuantumCircuit V) :
    C.unitary = (C.layers.map CircuitLayer.unitary).prod := by rfl

/-- The empty quantum circuit implements the identity matrix. -/
@[simp]
theorem QuantumCircuit.unitary_nil {V : Type*} [Fintype V] [DecidableEq V] :
    (QuantumCircuit.mk ([] : List (CircuitLayer V))).unitary = 1 := by
  simp [QuantumCircuit.unitary_def]

/-- Every quantum circuit implements a unitary matrix. -/
theorem QuantumCircuit.unitary_mem_unitaryGroup {V : Type*} [Fintype V] [DecidableEq V]
    (C : QuantumCircuit V) :
    C.unitary ∈ Matrix.unitaryGroup (V → Bool) ℂ := by
  rw [QuantumCircuit.unitary_def]
  refine Submonoid.list_prod_mem (Matrix.unitaryGroup (V → Bool) ℂ) fun M hM ↦ ?_
  rcases List.mem_map.mp hM with ⟨L, _, rfl⟩
  exact L.unitary_mem_unitaryGroup

/-- Predicate asserting that every gate of `C` is drawn from the two-qubit gate set `𝒢`. -/
def QuantumCircuit.IsOverGateSet {V : Type*} [DecidableEq V]
    (𝒢 : Set (Matrix.unitaryGroup (Bool × Bool) ℂ)) (C : QuantumCircuit V) : Prop :=
  ∀ L ∈ C.layers, ∀ g ∈ L.gates, g.unitary ∈ 𝒢

/-- Unfolding equivalence for `QuantumCircuit.IsOverGateSet`. -/
@[simp]
theorem QuantumCircuit.isOverGateSet_iff {V : Type*} [DecidableEq V]
    (𝒢 : Set (Matrix.unitaryGroup (Bool × Bool) ℂ)) (C : QuantumCircuit V) :
    C.IsOverGateSet 𝒢 ↔ ∀ L ∈ C.layers, ∀ g ∈ L.gates, g.unitary ∈ 𝒢 := by
  rfl

/-- Predicate asserting that every two-qubit gate in `C` belongs to $\mathrm{SU}(4)$. -/
def QuantumCircuit.IsSU4Circuit {V : Type*} [DecidableEq V] (C : QuantumCircuit V) : Prop :=
  ∀ L ∈ C.layers, ∀ g ∈ L.gates, g.IsSU4

/-- Unfolding equivalence for `QuantumCircuit.IsSU4Circuit`. -/
@[simp]
theorem QuantumCircuit.isSU4Circuit_iff {V : Type*} [DecidableEq V] (C : QuantumCircuit V) :
    C.IsSU4Circuit ↔ ∀ L ∈ C.layers, ∀ g ∈ L.gates, g.IsSU4 := by
  rfl

/-- Predicate expressing that a circuit `C` on `V ⊕ W` implements the unitary `U` on `V` with
clean ancillas `W` initialized to and returned to the all-zero state `fun _ ↦ false`. -/
def ImplementsWithAncilla {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    (C : QuantumCircuit (V ⊕ W)) (U : Matrix (V → Bool) (V → Bool) ℂ) : Prop :=
  (∀ x y : V → Bool,
    C.unitary (Sum.elim x (fun _ ↦ false)) (Sum.elim y (fun _ ↦ false)) = U x y) ∧
  (∀ (x y : V → Bool) (z : W → Bool), z ≠ (fun _ ↦ false) →
    C.unitary (Sum.elim x z) (Sum.elim y (fun _ ↦ false)) = 0)

/-- Unfolding equivalence for `ImplementsWithAncilla`. -/
@[simp]
theorem implementsWithAncilla_iff {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    (C : QuantumCircuit (V ⊕ W)) (U : Matrix (V → Bool) (V → Bool) ℂ) :
    ImplementsWithAncilla C U ↔
      (∀ x y : V → Bool,
        C.unitary (Sum.elim x (fun _ ↦ false)) (Sum.elim y (fun _ ↦ false)) = U x y) ∧
      (∀ (x y : V → Bool) (z : W → Bool), z ≠ (fun _ ↦ false) →
        C.unitary (Sum.elim x z) (Sum.elim y (fun _ ↦ false)) = 0) := by
  rfl

/-! ### Geometric locality, lightcones, and Heisenberg causal bound -/

/-- A two-qubit gate `g` is geometrically local with respect to `G` if its qubits are adjacent. -/
def TwoQubitGate.IsGeoLocal {V : Type*} (G : SimpleGraph V) (g : TwoQubitGate V) : Prop :=
  G.Adj g.q₁ g.q₂

/-- Unfolding equivalence for `TwoQubitGate.IsGeoLocal`. -/
@[simp]
theorem TwoQubitGate.isGeoLocal_iff {V : Type*} (G : SimpleGraph V) (g : TwoQubitGate V) :
    g.IsGeoLocal G ↔ G.Adj g.q₁ g.q₂ := by
  rfl

/-- A circuit layer is geometrically local with respect to `G` if all its gates are. -/
def CircuitLayer.IsGeoLocal {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (L : CircuitLayer V) : Prop :=
  ∀ g ∈ L.gates, g.IsGeoLocal G

/-- Unfolding equivalence for `CircuitLayer.IsGeoLocal`. -/
@[simp]
theorem CircuitLayer.isGeoLocal_iff {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (L : CircuitLayer V) :
    L.IsGeoLocal G ↔ ∀ g ∈ L.gates, g.IsGeoLocal G := by
  rfl

/-- A quantum circuit is geometrically local with respect to `G` if all its layers are. -/
def QuantumCircuit.IsGeoLocal {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (C : QuantumCircuit V) : Prop :=
  ∀ L ∈ C.layers, L.IsGeoLocal G

/-- Unfolding equivalence for `QuantumCircuit.IsGeoLocal`. -/
@[simp]
theorem QuantumCircuit.isGeoLocal_iff {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (C : QuantumCircuit V) :
    C.IsGeoLocal G ↔ ∀ L ∈ C.layers, L.IsGeoLocal G := by
  rfl

/-- The radius-`d` lightcone (closed graph ball) around a vertex `v` in `G`. -/
def lightcone {V : Type*} (G : SimpleGraph V) (d : ℕ) (v : V) : Set V :=
  {w : V | G.edist v w ≤ d}

/-- Unfolding lemma for `lightcone`. -/
theorem lightcone_def {V : Type*} (G : SimpleGraph V) (d : ℕ) (v : V) :
    lightcone G d v = {w : V | G.edist v w ≤ d} := by rfl

/-- Membership characterization for `lightcone`. -/
@[simp]
theorem mem_lightcone_iff {V : Type*} (G : SimpleGraph V) (d : ℕ) (v w : V) :
    w ∈ lightcone G d v ↔ G.edist v w ≤ d := by
  rfl

/-- Every vertex belongs to its own lightcone of any radius `d`. -/
theorem self_mem_lightcone {V : Type*} (G : SimpleGraph V) (d : ℕ) (v : V) :
    v ∈ lightcone G d v := by
  simp [mem_lightcone_iff]

/-- The radius-`0` lightcone of `v` is the singleton `{v}`. -/
@[simp]
theorem lightcone_zero {V : Type*} (G : SimpleGraph V) (v : V) :
    lightcone G 0 v = {v} := by
  ext w
  rw [mem_lightcone_iff, Nat.cast_zero, nonpos_iff_eq_zero, SimpleGraph.edist_eq_zero_iff]
  simp [eq_comm]

/-- Lightcones are monotone in the radius `d`. -/
theorem lightcone_mono {V : Type*} (G : SimpleGraph V) {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) (v : V) :
    lightcone G d₁ v ⊆ lightcone G d₂ v := by
  intro w hw
  rw [mem_lightcone_iff] at hw ⊢
  exact le_trans hw (Nat.cast_le.mpr h)

/-- The radius-`d` lightcone around `v` as a `Finset V` when `V` is finite. -/
noncomputable def lightconeFinset {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ)
    (v : V) : Finset V :=
  @Finset.filter _ (fun w ↦ G.edist v w ≤ d) (Classical.decPred _) Finset.univ

/-- Unfolding lemma for `lightconeFinset`. -/
theorem lightconeFinset_def {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ) (v : V) :
    lightconeFinset G d v =
      @Finset.filter _ (fun w ↦ G.edist v w ≤ d) (Classical.decPred _) Finset.univ := by rfl

/-- Membership characterization for `lightconeFinset`. -/
@[simp]
theorem mem_lightconeFinset_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ) (v w : V) :
    w ∈ lightconeFinset G d v ↔ G.edist v w ≤ d := by
  simp [lightconeFinset_def]

/-- Standard exponential ball bound: in a graph of maximum degree at most `κ`, the radius-`d`
lightcone around any vertex `v` has cardinality at most `(κ + 1) ^ d`. -/
theorem card_lightconeFinset_le {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {κ : ℕ} (hκ : ∀ u, G.degree u ≤ κ) (d : ℕ) (v : V) :
    (lightconeFinset G d v).card ≤ (κ + 1) ^ d := by
  classical
  induction d with
  | zero =>
    have hzero : lightconeFinset G 0 v = {v} := by
      ext w
      rw [mem_lightconeFinset_iff, Nat.cast_zero, nonpos_iff_eq_zero,
        SimpleGraph.edist_eq_zero_iff, Finset.mem_singleton, eq_comm]
    rw [hzero, Finset.card_singleton, pow_zero]
  | succ d ih =>
    let B := lightconeFinset G d v
    have hsub :
        lightconeFinset G (d + 1) v ⊆ B ∪ B.biUnion fun u ↦ G.neighborFinset u := by
      intro w hw
      rw [mem_lightconeFinset_iff] at hw
      have hne : G.edist v w ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top (d + 1)) hw
      rcases G.exists_walk_of_edist_ne_top hne with ⟨p, hp⟩
      have hlen : p.length ≤ d + 1 := Nat.cast_le.mp (hp ▸ hw)
      by_cases hle : p.length ≤ d
      · exact Finset.mem_union_left _
          ((mem_lightconeFinset_iff G d v w).mpr (le_trans (G.edist_le p) (Nat.cast_le.mpr hle)))
      · refine Finset.mem_union_right _ ?_
        have hrev_len : p.reverse.length = d + 1 := by
          rw [SimpleGraph.Walk.length_reverse]; omega
        cases hrev : p.reverse with
        | nil => rw [hrev] at hrev_len; simp at hrev_len
        | @cons _ u _ hadj q =>
          rw [hrev, SimpleGraph.Walk.length_cons] at hrev_len
          refine Finset.mem_biUnion.mpr ⟨u, ?_, (G.mem_neighborFinset u w).mpr hadj.symm⟩
          rw [mem_lightconeFinset_iff]
          have hqrev : q.reverse.length = d := by rw [SimpleGraph.Walk.length_reverse]; omega
          exact le_trans (G.edist_le q.reverse) (by rw [hqrev])
    calc (lightconeFinset G (d + 1) v).card
        ≤ (B ∪ B.biUnion fun u ↦ G.neighborFinset u).card := Finset.card_le_card hsub
      _ ≤ B.card + (B.biUnion fun u ↦ G.neighborFinset u).card := Finset.card_union_le _ _
      _ ≤ B.card + ∑ u ∈ B, (G.neighborFinset u).card :=
          Nat.add_le_add_left Finset.card_biUnion_le _
      _ ≤ B.card + ∑ _u ∈ B, κ := Nat.add_le_add_left
          (Finset.sum_le_sum fun u _ ↦ by
            simpa [SimpleGraph.card_neighborFinset_eq_degree] using hκ u) _
      _ = (κ + 1) * B.card := by rw [Finset.sum_const, smul_eq_mul]; ring
      _ ≤ (κ + 1) * (κ + 1) ^ d := Nat.mul_le_mul_left _ ih
      _ = (κ + 1) ^ (d + 1) := by ring

/-- Inductive step helper for conjugation by a pairwise disjoint list of `G`-local gates. -/
private theorem list_conj_isQubitSupportedOn_step {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) (gs : List (TwoQubitGate V))
    (hdisj : gs.Pairwise (fun g₁ g₂ ↦ Disjoint g₁.support g₂.support))
    (hloc : ∀ g ∈ gs, g.IsGeoLocal G) :
    ∀ {T : Finset V} {A : Matrix (V → Bool) (V → Bool) ℂ},
      IsQubitSupportedOn T A →
      T ⊆ S.biUnion (lightconeFinset G 1) →
      (∀ g ∈ gs, Disjoint g.support (T \ S)) →
      IsQubitSupportedOn (S.biUnion (lightconeFinset G 1))
        ((gs.map TwoQubitGate.embed).prodᴴ * A * (gs.map TwoQubitGate.embed).prod) := by
  induction gs with
  | nil => intro T A hA hT _; simpa using isQubitSupportedOn_mono hT hA
  | cons g gs ih =>
    intro T A hA hT hdisjT
    rw [List.pairwise_cons] at hdisj
    have hg_loc : G.Adj g.q₁ g.q₂ := hloc g (List.mem_cons_self ..)
    have hgs_loc : ∀ g' ∈ gs, g'.IsGeoLocal G := fun g' hg' ↦
      hloc g' (List.mem_cons_of_mem _ hg')
    have hprod :
        ((g :: gs).map TwoQubitGate.embed).prodᴴ * A * ((g :: gs).map TwoQubitGate.embed).prod =
          (gs.map TwoQubitGate.embed).prodᴴ * (g.embedᴴ * A * g.embed) *
            (gs.map TwoQubitGate.embed).prod := by
      simp [List.map_cons, List.prod_cons, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hprod]
    by_cases hgS : Disjoint g.support S
    · have hgT : Disjoint g.support T := by
        have hsub : T ⊆ S ∪ (T \ S) := fun v hv ↦
          if hvS : v ∈ S then Finset.mem_union_left _ hvS
          else Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hv, hvS⟩)
        exact (Finset.disjoint_union_right.mpr
          ⟨hgS, hdisjT g (List.mem_cons_self ..)⟩).mono_right hsub
      rw [TwoQubitGate.embed_conj_eq_self_of_disjoint hA hgT]
      exact ih hdisj.2 hgs_loc hA hT fun g' hg' ↦ hdisjT g' (List.mem_cons_of_mem _ hg')
    · rw [Finset.not_disjoint_iff] at hgS
      rcases hgS with ⟨u, hu_g, hu_S⟩
      have hgsub : g.support ⊆ S.biUnion (lightconeFinset G 1) := by
        intro w hw
        refine Finset.mem_biUnion.mpr ⟨u, hu_S, (mem_lightconeFinset_iff G 1 u w).mpr ?_⟩
        rw [TwoQubitGate.mem_support_iff] at hu_g hw
        rcases hu_g with rfl | rfl <;> rcases hw with rfl | rfl
        · simp
        · exact le_trans (G.edist_le (SimpleGraph.Walk.cons hg_loc .nil)) (by simp)
        · exact le_trans (G.edist_le (SimpleGraph.Walk.cons hg_loc.symm .nil)) (by simp)
        · simp
      have hdisjT' : ∀ g' ∈ gs, Disjoint g'.support ((T ∪ g.support) \ S) := fun g' hg' ↦ by
        have hsub : (T ∪ g.support) \ S ⊆ (T \ S) ∪ g.support := fun v hv ↦ by
          rw [Finset.mem_sdiff, Finset.mem_union] at hv
          rcases hv.1 with hvT | hvg
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hvT, hv.2⟩)
          · exact Finset.mem_union_right _ hvg
        exact (Finset.disjoint_union_right.mpr
          ⟨hdisjT g' (List.mem_cons_of_mem _ hg'), (hdisj.1 g' hg').symm⟩).mono_right hsub
      exact ih hdisj.2 hgs_loc (TwoQubitGate.embed_conj_isQubitSupportedOn hA)
        (Finset.union_subset hT hgsub) hdisjT'

/-- One-layer Heisenberg lightcone expansion: conjugating an operator supported on `S` by a
`G`-local circuit layer yields an operator supported on the radius-`1` lightcone of `S`. -/
theorem CircuitLayer.conj_isQubitSupportedOn_step {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {L : CircuitLayer V} (hL : L.IsGeoLocal G)
    {S : Finset V} {A : Matrix (V → Bool) (V → Bool) ℂ} (hA : IsQubitSupportedOn S A) :
    IsQubitSupportedOn (S.biUnion (lightconeFinset G 1)) (L.unitaryᴴ * A * L.unitary) := by
  rw [CircuitLayer.unitary_def]
  exact list_conj_isQubitSupportedOn_step G S L.gates L.pairwise_disjoint hL hA
    (fun v hv ↦ Finset.mem_biUnion.mpr ⟨v, hv, by simp⟩) (fun _ _ ↦ by simp)

/-- Heisenberg causal lightcone bound: conjugating an operator supported on `S` by a `G`-local
quantum circuit `C` of depth `C.depth` yields an operator supported on the radius-`C.depth`
lightcone of `S`. -/
theorem QuantumCircuit.conj_isQubitSupportedOn_lightcone {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {C : QuantumCircuit V} (hC : C.IsGeoLocal G)
    {S : Finset V} {A : Matrix (V → Bool) (V → Bool) ℂ} (hA : IsQubitSupportedOn S A) :
    IsQubitSupportedOn (S.biUnion (lightconeFinset G C.depth))
      (C.unitaryᴴ * A * C.unitary) := by
  rcases C with ⟨layers⟩
  revert hC
  induction layers generalizing S A with
  | nil =>
    intro _
    have hSsub : S ⊆ S.biUnion (lightconeFinset G 0) := fun v hv ↦
      Finset.mem_biUnion.mpr ⟨v, hv, by simp⟩
    simpa [QuantumCircuit.depth_def, QuantumCircuit.unitary_def] using
      isQubitSupportedOn_mono hSsub hA
  | cons L Ls ih =>
    intro hC
    have hL : L.IsGeoLocal G := hC L (List.mem_cons_self ..)
    have hLs : (QuantumCircuit.mk Ls).IsGeoLocal G := fun L' hL' ↦
      hC L' (List.mem_cons_of_mem _ hL')
    have hrec := ih (CircuitLayer.conj_isQubitSupportedOn_step G hL hA) hLs
    have hprod :
        (QuantumCircuit.mk (L :: Ls)).unitaryᴴ * A * (QuantumCircuit.mk (L :: Ls)).unitary =
          (QuantumCircuit.mk Ls).unitaryᴴ * (L.unitaryᴴ * A * L.unitary) *
            (QuantumCircuit.mk Ls).unitary := by
      simp [QuantumCircuit.unitary_def, List.map_cons, List.prod_cons,
        Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hprod]
    have hsub :
        (S.biUnion (lightconeFinset G 1)).biUnion
            (lightconeFinset G (QuantumCircuit.mk Ls).depth) ⊆
          S.biUnion (lightconeFinset G (QuantumCircuit.mk (L :: Ls)).depth) := by
      intro w hw
      rcases Finset.mem_biUnion.mp hw with ⟨u, hu, hwu⟩
      rcases Finset.mem_biUnion.mp hu with ⟨v, hv, huv⟩
      refine Finset.mem_biUnion.mpr ⟨v, hv, ?_⟩
      rw [mem_lightconeFinset_iff] at huv hwu ⊢
      calc G.edist v w ≤ G.edist v u + G.edist u w := G.edist_triangle
        _ ≤ (1 : ℕ) + ((QuantumCircuit.mk Ls).depth : ℕ) := add_le_add huv hwu
        _ = ((QuantumCircuit.mk (L :: Ls)).depth : ℕ) := by
          norm_cast; simp [QuantumCircuit.depth_def, Nat.add_comm]
    exact isQubitSupportedOn_mono hsub hrec

/-! ### Extended ancilla graph and $k$-dimensional lattice graph -/

/-- The extended doubled graph on `V ⊕ V` obtained from `G` by attaching each ancilla vertex
`Sum.inr v` solely to its corresponding system vertex `Sum.inl v`. -/
def extendedGraph {V : Type*} (G : SimpleGraph V) : SimpleGraph (V ⊕ V) where
  Adj w₁ w₂ :=
    match w₁, w₂ with
    | Sum.inl u, Sum.inl v => G.Adj u v
    | Sum.inl u, Sum.inr v => u = v
    | Sum.inr u, Sum.inl v => u = v
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨by
    rintro (u | u) (v | v) h
    · exact h.symm
    · exact h.symm
    · exact h.symm
    · exact h⟩
  loopless := ⟨by
    rintro (u | u) h
    · exact G.loopless.irrefl u h
    · exact h⟩

/-- Adjacency characterization for `extendedGraph`. -/
@[simp]
theorem extendedGraph_adj_iff {V : Type*} (G : SimpleGraph V) (w₁ w₂ : V ⊕ V) :
    (extendedGraph G).Adj w₁ w₂ ↔
      (∃ u v, w₁ = Sum.inl u ∧ w₂ = Sum.inl v ∧ G.Adj u v) ∨
      (∃ v, w₁ = Sum.inl v ∧ w₂ = Sum.inr v) ∨
      (∃ v, w₁ = Sum.inr v ∧ w₂ = Sum.inl v) := by
  rcases w₁ with u | u <;> rcases w₂ with v | v <;> simp [extendedGraph, eq_comm]

/-- Decidability of adjacency in `extendedGraph G`. -/
instance instDecidableRelExtendedGraphAdj {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : DecidableRel (extendedGraph G).Adj := by
  intro w₁ w₂
  rcases w₁ with u | u <;> rcases w₂ with v | v
  · exact inferInstanceAs (Decidable (G.Adj u v))
  · exact inferInstanceAs (Decidable (u = v))
  · exact inferInstanceAs (Decidable (u = v))
  · exact inferInstanceAs (Decidable False)

/-- Each system vertex `Sum.inl u` in `extendedGraph G` has degree `G.degree u + 1`. -/
theorem degree_extendedGraph_inl {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) :
    (extendedGraph G).degree (Sum.inl u) = G.degree u + 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  have hset :
      (extendedGraph G).neighborFinset (Sum.inl u) =
        (G.neighborFinset u).map ⟨Sum.inl, Sum.inl_injective⟩ ∪ {Sum.inr u} := by
    ext w
    rcases w with v | v <;> simp [extendedGraph_adj_iff, eq_comm]
  rw [hset, Finset.card_union_of_disjoint (by simp), Finset.card_map, Finset.card_singleton]

/-- Each ancilla vertex `Sum.inr u` in `extendedGraph G` has degree `1`. -/
theorem degree_extendedGraph_inr {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) :
    (extendedGraph G).degree (Sum.inr u) = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hset : (extendedGraph G).neighborFinset (Sum.inr u) = {Sum.inl u} := by
    ext w
    rcases w with v | v <;> simp [extendedGraph_adj_iff, eq_comm]
  rw [hset, Finset.card_singleton]

/-- Maximum-degree bound for `extendedGraph G`: if `G` has maximum degree at most `κ`, then
`extendedGraph G` has maximum degree at most `κ + 1`. -/
theorem degree_extendedGraph_le {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {κ : ℕ} (hκ : ∀ u, G.degree u ≤ κ) (w : V ⊕ V) :
    (extendedGraph G).degree w ≤ κ + 1 := by
  rcases w with u | u
  · rw [degree_extendedGraph_inl]; exact Nat.add_le_add_right (hκ u) 1
  · rw [degree_extendedGraph_inr]; exact Nat.le_add_left 1 κ

/-- The finite `k`-dimensional rectangular lattice graph with side lengths `L : Fin k → ℕ`,
where two sites are adjacent iff they differ by `±1` in a unique coordinate. -/
def latticeGraph (k : ℕ) (L : Fin k → ℕ) : SimpleGraph (∀ j : Fin k, Fin (L j)) where
  Adj x y :=
    ∃ j₀ : Fin k,
      ((x j₀ : ℤ) - (y j₀ : ℤ) = 1 ∨ (y j₀ : ℤ) - (x j₀ : ℤ) = 1) ∧
      ∀ j : Fin k, j ≠ j₀ → x j = y j
  symm := ⟨by
    rintro x y ⟨j₀, hdiff, heq⟩
    exact ⟨j₀, hdiff.symm, fun j hj ↦ (heq j hj).symm⟩⟩
  loopless := ⟨by
    rintro x ⟨j₀, hdiff, _⟩
    rcases hdiff with h | h <;> linarith⟩

/-- Adjacency characterization for `latticeGraph`. -/
@[simp]
theorem latticeGraph_adj_iff (k : ℕ) (L : Fin k → ℕ) (x y : ∀ j : Fin k, Fin (L j)) :
    (latticeGraph k L).Adj x y ↔
      ∃ j₀ : Fin k,
        ((x j₀ : ℤ) - (y j₀ : ℤ) = 1 ∨ (y j₀ : ℤ) - (x j₀ : ℤ) = 1) ∧
        ∀ j : Fin k, j ≠ j₀ → x j = y j := by
  rfl

/-- Decidability of adjacency in `latticeGraph k L`. -/
instance instDecidableRelLatticeGraphAdj (k : ℕ) (L : Fin k → ℕ) :
    DecidableRel (latticeGraph k L).Adj :=
  fun x y ↦ decidable_of_iff _ (latticeGraph_adj_iff k L x y).symm

/-- Every vertex of the `k`-dimensional lattice graph `latticeGraph k L` has degree at most
`2 * k`. -/
theorem degree_latticeGraph_le (k : ℕ) (L : Fin k → ℕ) (x : ∀ j : Fin k, Fin (L j)) :
    (latticeGraph k L).degree x ≤ 2 * k := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let nbr := (latticeGraph k L).neighborFinset x
  rw [← Fintype.card_coe nbr]
  let f : {y // y ∈ nbr} → Fin k × Bool := fun y ↦
    let h := (SimpleGraph.mem_neighborFinset _ _ _).mp y.2
    let j₀ := h.choose
    (j₀, decide ((x j₀ : ℤ) - (y.1 j₀ : ℤ) = 1))
  have hf : Function.Injective f := by
    intro y₁ y₂ heq
    have h₁ := ((SimpleGraph.mem_neighborFinset _ _ _).mp y₁.2).choose_spec
    have h₂ := ((SimpleGraph.mem_neighborFinset _ _ _).mp y₂.2).choose_spec
    have hj : ((SimpleGraph.mem_neighborFinset _ _ _).mp y₁.2).choose =
        ((SimpleGraph.mem_neighborFinset _ _ _).mp y₂.2).choose := congr_arg Prod.fst heq
    have hb : decide ((x ((SimpleGraph.mem_neighborFinset _ _ _).mp y₁.2).choose : ℤ) -
          (y₁.1 ((SimpleGraph.mem_neighborFinset _ _ _).mp y₁.2).choose : ℤ) = 1) =
        decide ((x ((SimpleGraph.mem_neighborFinset _ _ _).mp y₂.2).choose : ℤ) -
          (y₂.1 ((SimpleGraph.mem_neighborFinset _ _ _).mp y₂.2).choose : ℤ) = 1) :=
      congr_arg Prod.snd heq
    rw [hj] at h₁ hb
    set j₀ := ((SimpleGraph.mem_neighborFinset _ _ _).mp y₂.2).choose
    apply Subtype.ext
    funext j
    by_cases hjj : j = j₀
    · subst hjj
      by_cases hpos : (x j₀ : ℤ) - (y₁.1 j₀ : ℤ) = 1
      · have hpos₂ : (x j₀ : ℤ) - (y₂.1 j₀ : ℤ) = 1 := by simpa [hpos] using hb.symm
        exact Fin.ext (Int.natCast_inj.mp (by linarith))
      · have hneg₁ : (y₁.1 j₀ : ℤ) - (x j₀ : ℤ) = 1 := h₁.1.resolve_left hpos
        have hpos₂ : ¬ ((x j₀ : ℤ) - (y₂.1 j₀ : ℤ) = 1) := by simpa [hpos] using hb.symm
        have hneg₂ : (y₂.1 j₀ : ℤ) - (x j₀ : ℤ) = 1 := h₂.1.resolve_left hpos₂
        exact Fin.ext (Int.natCast_inj.mp (by linarith))
    · exact (h₁.2 j hjj).symm.trans (h₂.2 j hjj)
  calc Fintype.card {y // y ∈ nbr}
      ≤ Fintype.card (Fin k × Bool) := Fintype.card_le_of_injective f hf
    _ = 2 * k := by simp [Fintype.card_prod, Nat.mul_comm]

/-! ### Non-vacuity witness on a 1-dimensional lattice -/

/-- The Pauli $Z \otimes Z$ two-qubit diagonal gate in $\mathrm{SU}(4)$. -/
private def pauliZZMatrix : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  Matrix.diagonal fun p ↦ if p.1 = p.2 then (1 : ℂ) else -1

private theorem pauliZZMatrix_mem_unitaryGroup :
    pauliZZMatrix ∈ Matrix.unitaryGroup (Bool × Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext a b
  rw [pauliZZMatrix, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  by_cases hab : a = b
  · subst hab
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    by_cases h : a.1 = a.2 <;> simp [h]
  · simp [Matrix.diagonal_apply_ne _ hab, Matrix.one_apply_ne hab]

private theorem pauliZZMatrix_det : pauliZZMatrix.det = 1 := by
  rw [pauliZZMatrix, Matrix.det_diagonal]
  simp [Fintype.prod_prod_type]

/-- A concrete non-trivial depth-`1`, geometrically local $\mathrm{SU}(4)$ quantum circuit on the
2-site 1-dimensional lattice `latticeGraph 1 ![2]`. -/
def nonTrivialSU4LatticeCircuit :
    QuantumCircuit (∀ j : Fin 1, Fin ((![2] : Fin 1 → ℕ) j)) :=
  let v₀ : ∀ j : Fin 1, Fin ((![2] : Fin 1 → ℕ) j) := fun j ↦ ⟨0, by fin_cases j; decide⟩
  let v₁ : ∀ j : Fin 1, Fin ((![2] : Fin 1 → ℕ) j) := fun j ↦ ⟨1, by fin_cases j; decide⟩
  let hne : v₀ ≠ v₁ := fun h ↦ by
    have := congr_fun h 0
    simp [v₀, v₁] at this
  let g : TwoQubitGate (∀ j : Fin 1, Fin ((![2] : Fin 1 → ℕ) j)) :=
    ⟨v₀, v₁, hne, ⟨pauliZZMatrix, pauliZZMatrix_mem_unitaryGroup⟩⟩
  ⟨[⟨[g], List.pairwise_singleton _ _⟩]⟩

/-- The witness circuit `nonTrivialSU4LatticeCircuit` has depth `1`, is geometrically local on
`latticeGraph 1 ![2]`, consists solely of $\mathrm{SU}(4)$ gates, and implements a non-identity
unitary. -/
theorem nonTrivialSU4LatticeCircuit_spec :
    nonTrivialSU4LatticeCircuit.depth = 1 ∧
    nonTrivialSU4LatticeCircuit.IsGeoLocal (latticeGraph 1 ![2]) ∧
    nonTrivialSU4LatticeCircuit.IsSU4Circuit ∧
    nonTrivialSU4LatticeCircuit.unitary ≠ 1 := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro L hL g hg
    simp only [nonTrivialSU4LatticeCircuit, List.mem_singleton] at hL
    subst hL
    simp only [List.mem_singleton] at hg
    subst hg
    rw [TwoQubitGate.isGeoLocal_iff, latticeGraph_adj_iff]
    exact ⟨0, Or.inr (by norm_num), fun j hj ↦ (hj (Subsingleton.elim j 0)).elim⟩
  · intro L hL g hg
    simp only [nonTrivialSU4LatticeCircuit, List.mem_singleton] at hL
    subst hL
    simp only [List.mem_singleton] at hg
    subst hg
    exact pauliZZMatrix_det
  · intro h1
    let v₀ : ∀ j : Fin 1, Fin ((![2] : Fin 1 → ℕ) j) := fun j ↦ ⟨0, by fin_cases j; decide⟩
    let v₁ : ∀ j : Fin 1, Fin ((![2] : Fin 1 → ℕ) j) := fun j ↦ ⟨1, by fin_cases j; decide⟩
    let x : (∀ j : Fin 1, Fin ((![2] : Fin 1 → ℕ) j)) → Bool := fun v ↦ decide (v = v₁)
    have hentry := congr_fun (congr_fun h1 x) x
    simp only [nonTrivialSU4LatticeCircuit, QuantumCircuit.unitary_def, CircuitLayer.unitary_def,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      TwoQubitGate.embed_apply, Matrix.one_apply_eq] at hentry
    simp only [implies_true, ↓reduceIte] at hentry
    have hx₀ : x v₀ = false := by
      refine decide_eq_false fun h ↦ ?_
      have h0 := congr_fun h 0
      simp [v₀, v₁] at h0
    have hx₁ : x v₁ = true := by simp [x]
    rw [hx₀, hx₁] at hentry
    norm_num [pauliZZMatrix] at hentry

end QuantumInformation
