module

public import PaperLib.InformationTheory.QuantumEntropy.QuantumChannels
public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import Mathlib.Data.Nat.Log
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Finite-Register Quantum Circuits and Clean-Ancilla Channel Semantics

Finite-register quantum circuits over arbitrary heterogeneous wire dimensions, CPTP superoperator
channel semantics via `Matrix.IsQuantumChannel`, qubit gate-list compilation, injective wire
embeddings, and clean-ancilla unitary realization.

## Main declarations

- `QuantumInformation.piSplitTwo`, `QuantumInformation.twoSiteLift`,
  `QuantumInformation.ancillaInitIsometry`, `QuantumInformation.ancillaInitChannel`,
  `QuantumInformation.discardKraus`, `QuantumInformation.discardChannel`: two-site subsystem
  lifting, ancilla initialization in `|a₀⟩⟨a₀|`, and wire partial-trace channels.
- `QuantumInformation.RegIdx`, `QuantumInformation.qubitDims`, `QuantumInformation.QuantumGate`,
  `QuantumInformation.ChannelCircuit`, `QuantumInformation.ChannelCircuit.numGates`,
  `QuantumInformation.ChannelCircuit.evalChannel`,
  `QuantumInformation.ChannelCircuit.isQuantumChannel_evalChannel`,
  `QuantumInformation.IsQubitGate`, `QuantumInformation.IsQubitCircuit`: finite-register gate and
  circuit inductive syntax, channel semantics, and qubit specialization.
- `QuantumInformation.QubitUnitaryGate`, `QuantumInformation.toChannelCircuit`,
  `QuantumInformation.evalUnitaryList`, `QuantumInformation.evalChannel_toChannelCircuit`,
  `QuantumInformation.liftQubitMatrix`, `QuantumInformation.liftQubitGates`,
  `QuantumInformation.evalUnitaryList_liftQubitGates`,
  `QuantumInformation.initAncillasCircuit`, `QuantumInformation.discardAncillasCircuit`,
  `QuantumInformation.withCleanAncillas`, `QuantumInformation.ancInitBlockIsometry`,
  `QuantumInformation.evalChannel_withCleanAncillas`: qubit gate-list realization, wire lifting,
  and clean-ancilla unitary implementation.
- `QuantumInformation.qubitCircuit_cleanAncilla_bitFlip_witness`: non-vacuity witness on a
  two-qubit ancilla-assisted bit-flip circuit.

Following standard quantum circuit semantics (M. A. Nielsen and
I. L. Chuang, *Quantum Computation and Quantum Information*, 10th anniv. ed., Cambridge University
Press, 2010, Ch. 4):
- `\label{def:qc-circuit-register}`: `QuantumInformation.piSplitTwo`,
  `QuantumInformation.twoSiteLift`, `QuantumInformation.ancillaInitIsometry`,
  `QuantumInformation.ancillaInitChannel`, `QuantumInformation.discardKraus`,
  `QuantumInformation.discardChannel`.
- `\label{thm:qc-circuit-ancilla-discard}`: `QuantumInformation.twoSiteLift_mem_unitaryGroup`,
  `QuantumInformation.subsystemLift_mem_unitaryGroup`,
  `QuantumInformation.isQuantumChannel_ancillaInitChannel`,
  `QuantumInformation.discardChannel_eq_partialTraceRight`,
  `QuantumInformation.isQuantumChannel_discardChannel`,
  `QuantumInformation.discardChannel_ancillaInitChannel`,
  `QuantumInformation.discardChannel_unitary_ancillaInitChannel`.
- `\label{def:qc-circuit-gate}`: `QuantumInformation.RegIdx`, `QuantumInformation.qubitDims`,
  `QuantumInformation.QuantumGate`, `QuantumInformation.ChannelCircuit`,
  `QuantumInformation.ChannelCircuit.id`, `QuantumInformation.ChannelCircuit.step`,
  `QuantumInformation.ChannelCircuit.numGates`, `QuantumInformation.ChannelCircuit.append`,
  `QuantumInformation.ChannelCircuit.comp`, `QuantumInformation.IsQubitGate`,
  `QuantumInformation.IsQubitCircuit`.
- `\label{thm:qc-circuit-channel}`: `QuantumInformation.QuantumGate.evalChannel`,
  `QuantumInformation.QuantumGate.isQuantumChannel_evalChannel`,
  `QuantumInformation.ChannelCircuit.numGates_append`,
  `QuantumInformation.ChannelCircuit.evalChannel_append`,
  `QuantumInformation.ChannelCircuit.evalChannel`,
  `QuantumInformation.ChannelCircuit.isQuantumChannel_evalChannel`,
  `QuantumInformation.ChannelCircuit.evalChannel_isDensityMatrix`.
- `\label{thm:qc-circuit-qubit-clean}`: `QuantumInformation.QubitUnitaryGate`,
  `QuantumInformation.toChannelCircuit`, `QuantumInformation.evalUnitaryList`,
  `QuantumInformation.evalChannel_toChannelCircuit`, `QuantumInformation.liftQubitMatrix`,
  `QuantumInformation.liftQubitGates`, `QuantumInformation.evalUnitaryList_liftQubitGates`,
  `QuantumInformation.withCleanAncillas`, `QuantumInformation.ancInitBlockIsometry`,
  `QuantumInformation.evalChannel_withCleanAncillas`.
- `\label{prop:qc-circuit-witness}`: `QuantumInformation.qubitCircuit_cleanAncilla_bitFlip_witness`.
-/

public section

noncomputable section

open scoped ComplexOrder Kronecker Matrix

namespace QuantumInformation

/-! ### 1. Two-Site Subsystem Lifts, Ancilla Initialization, and Wire Partial Trace -/

section MultipartiteCircuitOps

/-- Split a dependent family `∀ k : ι, α k` at two distinct indices `i ≠ j` into the
complement coordinates `{k : ι // k ≠ i ∧ k ≠ j}` and the pair `α i × α j`. -/
def piSplitTwo {ι : Type*} [DecidableEq ι] (i j : ι) (hij : i ≠ j) (α : ι → Type*) :
    (∀ k, α k) ≃ (∀ k : {k : ι // k ≠ i ∧ k ≠ j}, α k) × (α i × α j) where
  toFun σ := (fun k ↦ σ k.1, (σ i, σ j))
  invFun p k :=
    if hki : k = i then hki ▸ p.2.1
    else if hkj : k = j then hkj ▸ p.2.2
    else p.1 ⟨k, hki, hkj⟩
  left_inv σ := by
    ext k
    by_cases hki : k = i
    · subst hki; simp
    · by_cases hkj : k = j
      · subst hkj; simp [hki]
      · simp [hki, hkj]
  right_inv p := by
    ext k
    · simp only [k.2.1, ↓reduceDIte, k.2.2]
    · simp
    · simp [hij.symm]

/-- Definitional expansion of `QuantumInformation.piSplitTwo`. -/
theorem piSplitTwo_def {ι : Type*} [DecidableEq ι] (i j : ι) (hij : i ≠ j) (α : ι → Type*) :
    piSplitTwo i j hij α =
      { toFun := fun σ ↦ (fun k ↦ σ k.1, (σ i, σ j))
        invFun := fun p k ↦
          if hki : k = i then hki ▸ p.2.1
          else if hkj : k = j then hkj ▸ p.2.2
          else p.1 ⟨k, hki, hkj⟩
        left_inv := fun σ ↦ by
          ext k
          by_cases hki : k = i
          · subst hki; simp
          · by_cases hkj : k = j
            · subst hkj; simp [hki]
            · simp [hki, hkj]
        right_inv := fun p ↦ by
          ext k
          · simp only [k.2.1, ↓reduceDIte, k.2.2]
          · simp
          · simp [hij.symm] } := by rfl

@[simp, grind =]
theorem piSplitTwo_apply_fst {ι : Type*} [DecidableEq ι] (i j : ι) (hij : i ≠ j)
    (α : ι → Type*) (σ : ∀ k, α k) :
    (piSplitTwo i j hij α σ).1 = fun k : {k : ι // k ≠ i ∧ k ≠ j} ↦ σ k.1 := by rfl

@[simp, grind =]
theorem piSplitTwo_apply_snd {ι : Type*} [DecidableEq ι] (i j : ι) (hij : i ≠ j)
    (α : ι → Type*) (σ : ∀ k, α k) :
    (piSplitTwo i j hij α σ).2 = (σ i, σ j) := by rfl

@[simp, grind =]
theorem piSplitTwo_symm_apply_fst {ι : Type*} [DecidableEq ι] (i j : ι) (hij : i ≠ j)
    (α : ι → Type*) (τ : ∀ k : {k : ι // k ≠ i ∧ k ≠ j}, α k) (p : α i × α j) :
    (piSplitTwo i j hij α).symm (τ, p) i = p.1 := by
  simp [piSplitTwo_def]

@[simp, grind =]
theorem piSplitTwo_symm_apply_snd {ι : Type*} [DecidableEq ι] (i j : ι) (hij : i ≠ j)
    (α : ι → Type*) (τ : ∀ k : {k : ι // k ≠ i ∧ k ≠ j}, α k) (p : α i × α j) :
    (piSplitTwo i j hij α).symm (τ, p) j = p.2 := by
  simp [piSplitTwo_def, hij.symm]

@[simp, grind =]
theorem piSplitTwo_symm_apply_ne {ι : Type*} [DecidableEq ι] {i j k : ι} (hij : i ≠ j)
    (hki : k ≠ i) (hkj : k ≠ j) (α : ι → Type*)
    (τ : ∀ r : {r : ι // r ≠ i ∧ r ≠ j}, α r) (p : α i × α j) :
    (piSplitTwo i j hij α).symm (τ, p) k = τ ⟨k, hki, hkj⟩ := by
  simp [piSplitTwo_def, hki, hkj]

/-- Lift a two-site matrix `A` on sites `(i, j)` (`i ≠ j`) to the full multipartite index space
`∀ k, α k` by tensoring with the identity on all other coordinates. -/
def twoSiteLift {ι R : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ k, DecidableEq (α k)] [MulZeroOneClass R] (i j : ι) (hij : i ≠ j)
    (A : Matrix (α i × α j) (α i × α j) R) : Matrix (∀ k, α k) (∀ k, α k) R :=
  ((1 : Matrix (∀ k : {k : ι // k ≠ i ∧ k ≠ j}, α k)
    (∀ k : {k : ι // k ≠ i ∧ k ≠ j}, α k) R) ⊗ₖ A).submatrix
      (piSplitTwo i j hij α) (piSplitTwo i j hij α)

/-- Definitional expansion of `QuantumInformation.twoSiteLift`. -/
theorem twoSiteLift_def {ι R : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ k, DecidableEq (α k)] [MulZeroOneClass R] (i j : ι) (hij : i ≠ j)
    (A : Matrix (α i × α j) (α i × α j) R) :
    twoSiteLift i j hij A =
      ((1 : Matrix (∀ k : {k : ι // k ≠ i ∧ k ≠ j}, α k)
        (∀ k : {k : ι // k ≠ i ∧ k ≠ j}, α k) R) ⊗ₖ A).submatrix
          (piSplitTwo i j hij α) (piSplitTwo i j hij α) := by rfl

@[simp, grind =]
theorem twoSiteLift_apply {ι R : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ k, DecidableEq (α k)] [MulZeroOneClass R] (i j : ι) (hij : i ≠ j)
    (A : Matrix (α i × α j) (α i × α j) R) (σ τ : ∀ k, α k) :
    twoSiteLift i j hij A σ τ =
      if ∀ k, k ≠ i → k ≠ j → σ k = τ k then A (σ i, σ j) (τ i, τ j) else 0 := by
  classical
  have hfun : ((fun k : {k : ι // k ≠ i ∧ k ≠ j} ↦ σ k.1) =
      (fun k : {k : ι // k ≠ i ∧ k ≠ j} ↦ τ k.1)) ↔
      ∀ k, k ≠ i → k ≠ j → σ k = τ k := by
    simp [funext_iff]
  simp [twoSiteLift_def, Matrix.one_apply, hfun]

@[simp]
theorem twoSiteLift_one {ι R : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ k, DecidableEq (α k)] [MulZeroOneClass R] (i j : ι) (hij : i ≠ j) :
    twoSiteLift i j hij (1 : Matrix (α i × α j) (α i × α j) R) = 1 := by
  classical
  ext σ τ
  simp only [twoSiteLift_apply, Matrix.one_apply]
  by_cases h : ∀ k, k ≠ i → k ≠ j → σ k = τ k
  · by_cases hijp : (σ i, σ j) = (τ i, τ j)
    · have hi : σ i = τ i := congrArg Prod.fst hijp
      have hj : σ j = τ j := congrArg Prod.snd hijp
      have hst : σ = τ := funext fun k ↦
        if hki : k = i then hki.symm ▸ hi
        else if hkj : k = j then hkj.symm ▸ hj
        else h k hki hkj
      subst hst
      simp
    · have hne : σ ≠ τ := fun heq ↦ hijp (by rw [heq])
      simp [hijp, hne]
  · have hne : σ ≠ τ := fun heq ↦ h fun k _ _ ↦ congrFun heq k
    simp [h, hne]

@[simp]
theorem twoSiteLift_mul {ι R : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ k, Fintype (α k)] [∀ k, DecidableEq (α k)] [Semiring R] (i j : ι) (hij : i ≠ j)
    (A B : Matrix (α i × α j) (α i × α j) R) :
    twoSiteLift i j hij (A * B) = twoSiteLift i j hij A * twoSiteLift i j hij B := by
  let e := piSplitTwo i j hij α
  have hsub : ∀ X : Matrix (α i × α j) (α i × α j) R,
      (twoSiteLift i j hij X).submatrix e.symm e.symm =
        (1 : Matrix (∀ k : {k : ι // k ≠ i ∧ k ≠ j}, α k)
          (∀ k : {k : ι // k ≠ i ∧ k ≠ j}, α k) R) ⊗ₖ X := fun X ↦ by
    ext p q
    simp [twoSiteLift_def, e]
  apply Matrix.submatrix_injective e.symm.surjective e.symm.surjective
  change (twoSiteLift i j hij (A * B)).submatrix e.symm e.symm =
    (twoSiteLift i j hij A * twoSiteLift i j hij B).submatrix e.symm e.symm
  rw [show (twoSiteLift i j hij A * twoSiteLift i j hij B).submatrix e.symm e.symm =
      (twoSiteLift i j hij A).submatrix e.symm e.symm *
        (twoSiteLift i j hij B).submatrix e.symm e.symm by
    ext p q
    simp only [Matrix.submatrix_apply, Matrix.mul_apply]
    exact (Equiv.sum_comp e.symm _).symm]
  rw [hsub, hsub, hsub]
  ext ⟨p₁, a₁⟩ ⟨p₂, a₂⟩
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
  by_cases hp : p₁ = p₂
  · subst hp
    rw [Finset.sum_eq_single p₁]
    · simp only [↓reduceIte, one_mul]
    · intro p _ hpne
      exact Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hpne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · simp only [hp, ↓reduceIte, zero_mul]
    symm
    refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hp1 : p₁ = p
    · subst hp1; simp [hp]
    · simp [hp1]

@[simp]
theorem twoSiteLift_conjTranspose {ι R : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ k, DecidableEq (α k)] [NonAssocSemiring R] [StarRing R] (i j : ι) (hij : i ≠ j)
    (A : Matrix (α i × α j) (α i × α j) R) :
    twoSiteLift i j hij Aᴴ = (twoSiteLift i j hij A)ᴴ := by
  classical
  ext σ τ
  simp only [twoSiteLift_apply, Matrix.conjTranspose_apply]
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact absurd (fun k hki hkj ↦ (h₁ k hki hkj).symm) h₂
  · exact absurd (fun k hki hkj ↦ (h₂ k hki hkj).symm) h₁
  · simp

/-- Single-site lifting preserves membership in `Matrix.unitaryGroup`. -/
theorem subsystemLift_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ k, Fintype (α k)] [∀ k, DecidableEq (α k)] (i : ι) {U : Matrix (α i) (α i) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (α i) ℂ) :
    Matrix.subsystemLift i U ∈ Matrix.unitaryGroup (∀ k, α k) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    ← Matrix.subsystemLift_conjTranspose, ← Matrix.subsystemLift_mul,
    ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.mp hU,
    Matrix.subsystemLift_one]

/-- Two-site lifting preserves membership in `Matrix.unitaryGroup`. -/
theorem twoSiteLift_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ k, Fintype (α k)] [∀ k, DecidableEq (α k)] (i j : ι) (hij : i ≠ j)
    {U : Matrix (α i × α j) (α i × α j) ℂ} (hU : U ∈ Matrix.unitaryGroup (α i × α j) ℂ) :
    twoSiteLift i j hij U ∈ Matrix.unitaryGroup (∀ k, α k) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    ← twoSiteLift_conjTranspose, ← twoSiteLift_mul, ← Matrix.star_eq_conjTranspose,
    Matrix.mem_unitaryGroup_iff.mp hU, twoSiteLift_one]

/-- Isometric coordinate-insertion matrix inserting coordinate `a₀ : α i` at site `i` of a
finite `(n + 1)`-wire register. -/
def ancillaInitIsometry {n : ℕ} {α : Fin (n + 1) → Type*} [∀ k, DecidableEq (α k)]
    (i : Fin (n + 1)) (a₀ : α i) :
    Matrix (∀ k, α k) (∀ j : Fin n, α (i.succAbove j)) ℂ :=
  Matrix.of fun τ σ ↦ if τ = Fin.insertNth i a₀ σ then 1 else 0

/-- Definitional expansion of `QuantumInformation.ancillaInitIsometry`. -/
theorem ancillaInitIsometry_def {n : ℕ} {α : Fin (n + 1) → Type*} [∀ k, DecidableEq (α k)]
    (i : Fin (n + 1)) (a₀ : α i) :
    ancillaInitIsometry i a₀ = Matrix.of fun τ σ ↦ if τ = Fin.insertNth i a₀ σ then 1 else 0 := by
  rfl

@[simp, grind =]
theorem ancillaInitIsometry_apply {n : ℕ} {α : Fin (n + 1) → Type*} [∀ k, DecidableEq (α k)]
    (i : Fin (n + 1)) (a₀ : α i) (τ : ∀ k, α k) (σ : ∀ j : Fin n, α (i.succAbove j)) :
    ancillaInitIsometry i a₀ τ σ = if τ = Fin.insertNth i a₀ σ then 1 else 0 := by rfl

/-- `ancillaInitIsometry i a₀` is an isometry: `Vᴴ * V = 1`. -/
theorem conjTranspose_ancillaInitIsometry_mul_self {n : ℕ} {α : Fin (n + 1) → Type*}
    [∀ k, Fintype (α k)] [∀ k, DecidableEq (α k)] (i : Fin (n + 1)) (a₀ : α i) :
    (ancillaInitIsometry i a₀)ᴴ * ancillaInitIsometry i a₀ = 1 := by
  ext σ₁ σ₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, ancillaInitIsometry_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (Fin.insertNth i a₀ σ₂)]
  · simp only [↓reduceIte, mul_one, apply_ite star, star_one, star_zero]
    by_cases h : σ₁ = σ₂
    · subst h; simp
    · have hne : Fin.insertNth i a₀ σ₂ ≠ Fin.insertNth i a₀ σ₁ :=
        fun heq ↦ h (Fin.insertNth_right_injective a₀ heq).symm
      simp [h, hne]
  · intro τ _ hτ
    simp [hτ]
  · simp

/-- Channel inserting an ancilla wire at site `i` initialized in the pure state `|a₀⟩⟨a₀|`. -/
def ancillaInitChannel {n : ℕ} {α : Fin (n + 1) → Type*} [∀ k, Fintype (α k)]
    [∀ k, DecidableEq (α k)] (i : Fin (n + 1)) (a₀ : α i) :
    Matrix (∀ j : Fin n, α (i.succAbove j)) (∀ j : Fin n, α (i.succAbove j)) ℂ →ₗ[ℂ]
      Matrix (∀ k, α k) (∀ k, α k) ℂ :=
  Matrix.unitaryChannel (ancillaInitIsometry i a₀)

/-- Definitional expansion of `QuantumInformation.ancillaInitChannel`. -/
theorem ancillaInitChannel_def {n : ℕ} {α : Fin (n + 1) → Type*} [∀ k, Fintype (α k)]
    [∀ k, DecidableEq (α k)] (i : Fin (n + 1)) (a₀ : α i) :
    ancillaInitChannel i a₀ = Matrix.unitaryChannel (ancillaInitIsometry i a₀) := by rfl

@[simp, grind =]
theorem ancillaInitChannel_apply {n : ℕ} {α : Fin (n + 1) → Type*} [∀ k, Fintype (α k)]
    [∀ k, DecidableEq (α k)] (i : Fin (n + 1)) (a₀ : α i)
    (X : Matrix (∀ j : Fin n, α (i.succAbove j)) (∀ j : Fin n, α (i.succAbove j)) ℂ)
    (τ₁ τ₂ : ∀ k, α k) :
    ancillaInitChannel i a₀ X τ₁ τ₂ =
      if τ₁ i = a₀ ∧ τ₂ i = a₀ then
        X (fun j ↦ τ₁ (i.succAbove j)) (fun j ↦ τ₂ (i.succAbove j))
      else 0 := by
  simp only [ancillaInitChannel_def, Matrix.unitaryChannel_apply]
  rw [Matrix.mul_apply]
  have hL (σ : ∀ j : Fin n, α (i.succAbove j)) :
      (ancillaInitIsometry i a₀ * X) τ₁ σ =
        if τ₁ = Fin.insertNth i a₀ (fun j ↦ τ₁ (i.succAbove j)) then
          X (fun j ↦ τ₁ (i.succAbove j)) σ
        else 0 := by
    rw [Matrix.mul_apply]
    by_cases h1 : τ₁ i = a₀
    · have hτ : τ₁ = Fin.insertNth i a₀ (fun j ↦ τ₁ (i.succAbove j)) := by
        ext k
        refine Fin.succAboveCases i ?_ ?_ k
        · simp [h1]
        · intro j; simp
      rw [Finset.sum_eq_single (fun j ↦ τ₁ (i.succAbove j))]
      · simp [← hτ]
      · intro r _ hr
        have hne : τ₁ ≠ Fin.insertNth i a₀ r := fun heq ↦
          hr (funext fun j ↦ by simpa using congrFun heq.symm (i.succAbove j))
        simp [hne]
      · simp
    · have hne : ∀ r, τ₁ ≠ Fin.insertNth i a₀ r := fun r heq ↦
        h1 (by simpa using congrFun heq i)
      simp [hne]
  simp_rw [hL, Matrix.conjTranspose_apply, ancillaInitIsometry_apply]
  by_cases h1 : τ₁ i = a₀
  · have hτ₁ : τ₁ = Fin.insertNth i a₀ (fun j ↦ τ₁ (i.succAbove j)) := by
      ext k
      refine Fin.succAboveCases i ?_ ?_ k <;> simp [h1]
    by_cases h2 : τ₂ i = a₀
    · have hτ₂ : τ₂ = Fin.insertNth i a₀ (fun j ↦ τ₂ (i.succAbove j)) := by
        ext k
        refine Fin.succAboveCases i ?_ ?_ k <;> simp [h2]
      rw [Finset.sum_eq_single (fun j ↦ τ₂ (i.succAbove j))]
      · simp [← hτ₁, ← hτ₂, h1, h2]
      · intro r _ hr
        have hne : τ₂ ≠ Fin.insertNth i a₀ r := fun heq ↦
          hr (funext fun j ↦ by simpa using congrFun heq.symm (i.succAbove j))
        simp [hne]
      · simp
    · have hne : ∀ r, τ₂ ≠ Fin.insertNth i a₀ r := fun r heq ↦
        h2 (by simpa using congrFun heq i)
      simp [h1, h2, hne]
  · have hne : ∀ r, τ₁ ≠ Fin.insertNth i a₀ r := fun r heq ↦
      h1 (by simpa using congrFun heq i)
    simp [h1, hne]

/-- Ancilla initialization in `|a₀⟩⟨a₀|` is a quantum channel. -/
theorem isQuantumChannel_ancillaInitChannel {n : ℕ} {α : Fin (n + 1) → Type*}
    [∀ k, Fintype (α k)] [∀ k, DecidableEq (α k)] (i : Fin (n + 1)) (a₀ : α i) :
    Matrix.IsQuantumChannel (ancillaInitChannel i a₀) :=
  Matrix.isQuantumChannel_unitaryChannel (conjTranspose_ancillaInitIsometry_mul_self i a₀)

/-- Kraus operator projecting out coordinate `s : α i` at wire `i`. -/
def discardKraus {n : ℕ} {α : Fin (n + 1) → Type*} [∀ k, DecidableEq (α k)]
    (i : Fin (n + 1)) (s : α i) :
    Matrix (∀ j : Fin n, α (i.succAbove j)) (∀ k, α k) ℂ :=
  (ancillaInitIsometry i s)ᴴ

/-- Definitional expansion of `QuantumInformation.discardKraus`. -/
theorem discardKraus_def {n : ℕ} {α : Fin (n + 1) → Type*} [∀ k, DecidableEq (α k)]
    (i : Fin (n + 1)) (s : α i) :
    discardKraus i s = (ancillaInitIsometry i s)ᴴ := by rfl

@[simp, grind =]
theorem discardKraus_apply {n : ℕ} {α : Fin (n + 1) → Type*} [∀ k, DecidableEq (α k)]
    (i : Fin (n + 1)) (s : α i) (σ : ∀ j : Fin n, α (i.succAbove j)) (τ : ∀ k, α k) :
    discardKraus i s σ τ = if τ = Fin.insertNth i s σ then 1 else 0 := by
  simp [discardKraus_def]

/-- Partial trace channel discarding wire `i` from a finite `(n + 1)`-wire register. -/
def discardChannel {n : ℕ} {α : Fin (n + 1) → Type*} [∀ k, Fintype (α k)]
    [∀ k, DecidableEq (α k)] (i : Fin (n + 1)) :
    Matrix (∀ k, α k) (∀ k, α k) ℂ →ₗ[ℂ]
      Matrix (∀ j : Fin n, α (i.succAbove j)) (∀ j : Fin n, α (i.succAbove j)) ℂ :=
  Matrix.krausChannel (discardKraus i)

/-- Definitional expansion of `QuantumInformation.discardChannel`. -/
theorem discardChannel_def {n : ℕ} {α : Fin (n + 1) → Type*} [∀ k, Fintype (α k)]
    [∀ k, DecidableEq (α k)] (i : Fin (n + 1)) :
    discardChannel (α := α) i = Matrix.krausChannel (discardKraus i) := by rfl

@[simp, grind =]
theorem discardChannel_apply {n : ℕ} {α : Fin (n + 1) → Type*} [∀ k, Fintype (α k)]
    [∀ k, DecidableEq (α k)] (i : Fin (n + 1)) (Γ : Matrix (∀ k, α k) (∀ k, α k) ℂ)
    (σ₁ σ₂ : ∀ j : Fin n, α (i.succAbove j)) :
    discardChannel i Γ σ₁ σ₂ =
      ∑ s : α i, Γ (Fin.insertNth i s σ₁) (Fin.insertNth i s σ₂) := by
  simp only [discardChannel_def, Matrix.krausChannel_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hL (τ : ∀ k, α k) :
      (discardKraus i s * Γ) σ₁ τ = Γ (Fin.insertNth i s σ₁) τ := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.insertNth i s σ₁)]
    · simp
    · intro r _ hr; simp [hr]
    · simp
  rw [Matrix.mul_apply]
  simp_rw [hL, Matrix.conjTranspose_apply, discardKraus_apply]
  rw [Finset.sum_eq_single (Fin.insertNth i s σ₂)]
  · simp
  · intro r _ hr; simp [hr]
  · simp

/-- `discardChannel i` coincides with `Matrix.partialTraceRight` under the canonical insertion
splitting equivalence `(∀ k, α k) ≃ (∀ j, α (i.succAbove j)) × α i`. -/
theorem discardChannel_eq_partialTraceRight {n : ℕ} {α : Fin (n + 1) → Type*}
    [∀ k, Fintype (α k)] [∀ k, DecidableEq (α k)] (i : Fin (n + 1))
    (Γ : Matrix (∀ k, α k) (∀ k, α k) ℂ) :
    discardChannel i Γ =
      Matrix.partialTraceRight
        (Γ.submatrix
          (fun p : (∀ j : Fin n, α (i.succAbove j)) × α i ↦ Fin.insertNth i p.2 p.1)
          (fun p : (∀ j : Fin n, α (i.succAbove j)) × α i ↦ Fin.insertNth i p.2 p.1)) := by
  ext σ₁ σ₂
  simp [Matrix.partialTraceRight_apply]

/-- Tracing out wire `i` is a quantum channel. -/
theorem isQuantumChannel_discardChannel {n : ℕ} {α : Fin (n + 1) → Type*}
    [∀ k, Fintype (α k)] [∀ k, DecidableEq (α k)] (i : Fin (n + 1)) :
    Matrix.IsQuantumChannel (discardChannel (α := α) i) := by
  refine Matrix.isQuantumChannel_krausChannel ?_
  ext τ₁ τ₂
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, discardKraus_apply,
    Matrix.one_apply]
  have hterm (s : α i) :
      (∑ σ : ∀ j : Fin n, α (i.succAbove j),
        star (if τ₁ = Fin.insertNth i s σ then (1 : ℂ) else 0) *
          if τ₂ = Fin.insertNth i s σ then (1 : ℂ) else 0) =
        if τ₁ = Fin.insertNth i s (fun j ↦ τ₁ (i.succAbove j)) ∧ τ₁ = τ₂ then 1 else 0 := by
    by_cases h1 : τ₁ = Fin.insertNth i s (fun j ↦ τ₁ (i.succAbove j))
    · rw [Finset.sum_eq_single (fun j ↦ τ₁ (i.succAbove j))]
      · by_cases h12 : τ₁ = τ₂
        · subst h12; simp [← h1]
        · have hne : τ₂ ≠ Fin.insertNth i s (fun j ↦ τ₁ (i.succAbove j)) := fun heq ↦
            h12 (h1.trans heq.symm)
          simp [← h1, h12, Ne.symm h12]
      · intro σ _ hσ
        have hne : τ₁ ≠ Fin.insertNth i s σ := fun heq ↦
          hσ (Fin.insertNth_right_injective s (h1.symm.trans heq)).symm
        simp [hne]
      · simp
    · have hne : ∀ σ, τ₁ ≠ Fin.insertNth i s σ := fun σ heq ↦
        h1 (by
          have hσ : (fun j ↦ τ₁ (i.succAbove j)) = σ := by
            ext j; simpa using congrFun heq (i.succAbove j)
          exact hσ ▸ heq)
      simp [h1, hne]
  simp_rw [hterm]
  by_cases h12 : τ₁ = τ₂
  · subst h12
    rw [Finset.sum_eq_single (τ₁ i)]
    · have hτ : τ₁ = Fin.insertNth i (τ₁ i) (fun j ↦ τ₁ (i.succAbove j)) := by
        ext k; refine Fin.succAboveCases i ?_ ?_ k <;> simp
      simp [← hτ]
    · intro s _ hs
      have hne : τ₁ ≠ Fin.insertNth i s (fun j ↦ τ₁ (i.succAbove j)) := fun heq ↦
        hs (by simpa using congrFun heq.symm i)
      simp [hne]
    · simp
  · simp [h12]

/-- Initializing wire `i` in `|a₀⟩⟨a₀|` and immediately discarding wire `i` recovers the
identity channel. -/
@[simp]
theorem discardChannel_ancillaInitChannel {n : ℕ} {α : Fin (n + 1) → Type*}
    [∀ k, Fintype (α k)] [∀ k, DecidableEq (α k)] (i : Fin (n + 1)) (a₀ : α i)
    (X : Matrix (∀ j : Fin n, α (i.succAbove j)) (∀ j : Fin n, α (i.succAbove j)) ℂ) :
    discardChannel i (ancillaInitChannel i a₀ X) = X := by
  ext σ₁ σ₂
  rw [discardChannel_apply, Finset.sum_eq_single a₀]
  · simp
  · intro s _ hs; simp [hs]
  · simp

/-- Clean-ancilla conjugation: if a unitary `W` satisfies `W * V = V * U` on the ancilla-initial
isometry `V = ancillaInitIsometry i a₀`, then initializing, conjugating by `W`, and discarding
wire `i` realizes `Matrix.unitaryChannel U`. -/
theorem discardChannel_unitary_ancillaInitChannel {n : ℕ} {α : Fin (n + 1) → Type*}
    [∀ k, Fintype (α k)] [∀ k, DecidableEq (α k)] (i : Fin (n + 1)) (a₀ : α i)
    {W : Matrix (∀ k, α k) (∀ k, α k) ℂ}
    {U : Matrix (∀ j : Fin n, α (i.succAbove j)) (∀ j : Fin n, α (i.succAbove j)) ℂ}
    (hWU : W * ancillaInitIsometry i a₀ = ancillaInitIsometry i a₀ * U)
    (X : Matrix (∀ j : Fin n, α (i.succAbove j)) (∀ j : Fin n, α (i.succAbove j)) ℂ) :
    discardChannel i (Matrix.unitaryChannel W (ancillaInitChannel i a₀ X)) =
      Matrix.unitaryChannel U X := by
  have hconj :
      Matrix.unitaryChannel W (ancillaInitChannel i a₀ X) =
        ancillaInitChannel i a₀ (Matrix.unitaryChannel U X) := by
    simp only [ancillaInitChannel_def, Matrix.unitaryChannel_apply]
    have hWU' : (ancillaInitIsometry i a₀)ᴴ * Wᴴ = Uᴴ * (ancillaInitIsometry i a₀)ᴴ := by
      simpa [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose hWU
    calc
      W * (ancillaInitIsometry i a₀ * X * (ancillaInitIsometry i a₀)ᴴ) * Wᴴ
          = (W * ancillaInitIsometry i a₀) * X * ((ancillaInitIsometry i a₀)ᴴ * Wᴴ) := by
              simp only [Matrix.mul_assoc]
      _ = (ancillaInitIsometry i a₀ * U) * X * (Uᴴ * (ancillaInitIsometry i a₀)ᴴ) := by
              rw [hWU, hWU']
      _ = ancillaInitIsometry i a₀ * (U * X * Uᴴ) * (ancillaInitIsometry i a₀)ᴴ := by
              simp only [Matrix.mul_assoc]
  rw [hconj, discardChannel_ancillaInitChannel]

end MultipartiteCircuitOps

/-! ### 2. Quantum Gates, Quantum Circuits, Qubit Specialization, and Clean-Ancilla Lifting -/

section ChannelCircuitCore

/-- Computational basis index type `∀ i : Fin n, Fin (d i)` for an `n`-wire quantum register
with wire dimensions `d : Fin n → ℕ`. -/
abbrev RegIdx {n : ℕ} (d : Fin n → ℕ) : Type := ∀ i : Fin n, Fin (d i)

/-- Uniform qubit dimension profile on `n` wires: every wire has dimension `2`. -/
abbrev qubitDims (n : ℕ) : Fin n → ℕ := fun _ ↦ 2

/-- Elementary quantum circuit gates acting on finite-dimensional registers with explicit wire
dimensions: single-wire unitaries, two-wire unitaries on distinct wires, ancilla initialization in
`|0⟩`, and wire trace-out / discard. -/
inductive QuantumGate : ∀ {n₁ n₂ : ℕ}, (Fin n₁ → ℕ) → (Fin n₂ → ℕ) → Type where
  | single {n : ℕ} (d : Fin n → ℕ) (i : Fin n)
      (U : Matrix.unitaryGroup (Fin (d i)) ℂ) : QuantumGate d d
  | two {n : ℕ} (d : Fin n → ℕ) (i j : Fin n) (hij : i ≠ j)
      (U : Matrix.unitaryGroup (Fin (d i) × Fin (d j)) ℂ) : QuantumGate d d
  | initAncilla {n : ℕ} (d : Fin (n + 1) → ℕ) (i : Fin (n + 1)) (hk : 0 < d i) :
      QuantumGate (d ∘ i.succAbove) d
  | discard {n : ℕ} (d : Fin (n + 1) → ℕ) (i : Fin (n + 1)) :
      QuantumGate d (d ∘ i.succAbove)

/-- Evaluate an elementary gate `g : QuantumGate d₁ d₂` as a `ℂ`-linear superoperator
`Matrix (RegIdx d₁) (RegIdx d₁) ℂ →ₗ[ℂ] Matrix (RegIdx d₂) (RegIdx d₂) ℂ`. -/
def QuantumGate.evalChannel : ∀ {n₁ n₂ : ℕ} {d₁ : Fin n₁ → ℕ} {d₂ : Fin n₂ → ℕ},
    QuantumGate d₁ d₂ → Matrix (RegIdx d₁) (RegIdx d₁) ℂ →ₗ[ℂ] Matrix (RegIdx d₂) (RegIdx d₂) ℂ
  | _, _, d, _, .single _ i U =>
    Matrix.unitaryChannel (Matrix.subsystemLift (α := fun k ↦ Fin (d k)) i (U : Matrix _ _ ℂ))
  | _, _, d, _, .two _ i j hij U =>
    Matrix.unitaryChannel (twoSiteLift (α := fun k ↦ Fin (d k)) i j hij (U : Matrix _ _ ℂ))
  | _, _, _, d, .initAncilla _ i hk =>
    ancillaInitChannel (α := fun k ↦ Fin (d k)) i ⟨0, hk⟩
  | _, _, d, _, .discard _ i =>
    discardChannel (α := fun k ↦ Fin (d k)) i

/-- Definitional expansion of `QuantumGate.evalChannel` on a single-wire unitary gate. -/
@[simp]
theorem QuantumGate.evalChannel_single {n : ℕ} (d : Fin n → ℕ) (i : Fin n)
    (U : Matrix.unitaryGroup (Fin (d i)) ℂ) :
    (QuantumGate.single d i U).evalChannel =
      Matrix.unitaryChannel (Matrix.subsystemLift (α := fun k ↦ Fin (d k)) i (U : Matrix _ _ ℂ)) :=
  by rfl

/-- Definitional expansion of `QuantumGate.evalChannel` on a two-wire unitary gate. -/
@[simp]
theorem QuantumGate.evalChannel_two {n : ℕ} (d : Fin n → ℕ) (i j : Fin n) (hij : i ≠ j)
    (U : Matrix.unitaryGroup (Fin (d i) × Fin (d j)) ℂ) :
    (QuantumGate.two d i j hij U).evalChannel =
      Matrix.unitaryChannel
        (twoSiteLift (α := fun k ↦ Fin (d k)) i j hij (U : Matrix _ _ ℂ)) := by rfl

/-- Definitional expansion of `QuantumGate.evalChannel` on ancilla initialization. -/
@[simp]
theorem QuantumGate.evalChannel_initAncilla {n : ℕ} (d : Fin (n + 1) → ℕ) (i : Fin (n + 1))
    (hk : 0 < d i) :
    (QuantumGate.initAncilla d i hk).evalChannel =
      ancillaInitChannel (α := fun k ↦ Fin (d k)) i ⟨0, hk⟩ := by rfl

/-- Definitional expansion of `QuantumGate.evalChannel` on wire discard. -/
@[simp]
theorem QuantumGate.evalChannel_discard {n : ℕ} (d : Fin (n + 1) → ℕ) (i : Fin (n + 1)) :
    (QuantumGate.discard d i).evalChannel =
      discardChannel (α := fun k ↦ Fin (d k)) i := by rfl

/-- Every elementary quantum gate evaluates to a quantum channel (`Matrix.IsQuantumChannel`). -/
theorem QuantumGate.isQuantumChannel_evalChannel {n₁ n₂ : ℕ} {d₁ : Fin n₁ → ℕ} {d₂ : Fin n₂ → ℕ}
    (g : QuantumGate d₁ d₂) : Matrix.IsQuantumChannel g.evalChannel := by
  cases g with
  | single d i U =>
    exact Matrix.isQuantumChannel_unitaryChannel_of_mem_unitaryGroup
      (subsystemLift_mem_unitaryGroup i U.2)
  | two d i j hij U =>
    exact Matrix.isQuantumChannel_unitaryChannel_of_mem_unitaryGroup
      (twoSiteLift_mem_unitaryGroup i j hij U.2)
  | initAncilla d i hk =>
    exact isQuantumChannel_ancillaInitChannel (α := fun k ↦ Fin (d k)) i ⟨0, hk⟩
  | discard d i =>
    exact isQuantumChannel_discardChannel (α := fun k ↦ Fin (d k)) i

/-- Sequential quantum circuits built by composing elementary gates `QuantumGate`. -/
inductive ChannelCircuit : ∀ {n₁ n₂ : ℕ}, (Fin n₁ → ℕ) → (Fin n₂ → ℕ) → Type where
  | id {n : ℕ} (d : Fin n → ℕ) : ChannelCircuit d d
  | step {n₁ n₂ n₃ : ℕ} {d₁ : Fin n₁ → ℕ} {d₂ : Fin n₂ → ℕ} {d₃ : Fin n₃ → ℕ}
      (g : QuantumGate d₁ d₂) (c : ChannelCircuit d₂ d₃) : ChannelCircuit d₁ d₃

/-- Lift a single elementary gate into a one-gate `ChannelCircuit`. -/
def ChannelCircuit.ofGate {n₁ n₂ : ℕ} {d₁ : Fin n₁ → ℕ} {d₂ : Fin n₂ → ℕ}
    (g : QuantumGate d₁ d₂) : ChannelCircuit d₁ d₂ :=
  .step g (.id d₂)

/-- Definitional expansion of `ChannelCircuit.ofGate`. -/
theorem ChannelCircuit.ofGate_def {n₁ n₂ : ℕ} {d₁ : Fin n₁ → ℕ} {d₂ : Fin n₂ → ℕ}
    (g : QuantumGate d₁ d₂) : ChannelCircuit.ofGate g = .step g (.id d₂) := by rfl

/-- Number of elementary gates in a `ChannelCircuit`. -/
def ChannelCircuit.numGates {n₁ n₂ : ℕ} {d₁ : Fin n₁ → ℕ} {d₂ : Fin n₂ → ℕ} :
    ChannelCircuit d₁ d₂ → ℕ
  | .id _ => 0
  | .step _ c => c.numGates + 1

@[simp]
theorem ChannelCircuit.numGates_id {n : ℕ} (d : Fin n → ℕ) :
    (ChannelCircuit.id d).numGates = 0 := by rfl

@[simp]
theorem ChannelCircuit.numGates_step {n₁ n₂ n₃ : ℕ} {d₁ : Fin n₁ → ℕ} {d₂ : Fin n₂ → ℕ}
    {d₃ : Fin n₃ → ℕ} (g : QuantumGate d₁ d₂) (c : ChannelCircuit d₂ d₃) :
    (ChannelCircuit.step g c).numGates = c.numGates + 1 := by rfl

@[simp]
theorem ChannelCircuit.numGates_ofGate {n₁ n₂ : ℕ} {d₁ : Fin n₁ → ℕ} {d₂ : Fin n₂ → ℕ}
    (g : QuantumGate d₁ d₂) : (ChannelCircuit.ofGate g).numGates = 1 := by rfl

/-- Diagrammatic sequential concatenation `c₁.append c₂` (`c₁` followed by `c₂`). -/
def ChannelCircuit.append {n₁ n₂ n₃ : ℕ} {d₁ : Fin n₁ → ℕ} {d₂ : Fin n₂ → ℕ}
    {d₃ : Fin n₃ → ℕ} : ChannelCircuit d₁ d₂ → ChannelCircuit d₂ d₃ → ChannelCircuit d₁ d₃
  | .id _, c₂ => c₂
  | .step g c₁, c₂ => .step g (c₁.append c₂)

/-- Functional composition `c₂.comp c₁` (`c₁` followed by `c₂`). -/
def ChannelCircuit.comp {n₁ n₂ n₃ : ℕ} {d₁ : Fin n₁ → ℕ} {d₂ : Fin n₂ → ℕ} {d₃ : Fin n₃ → ℕ}
    (c₂ : ChannelCircuit d₂ d₃) (c₁ : ChannelCircuit d₁ d₂) : ChannelCircuit d₁ d₃ :=
  c₁.append c₂

/-- Definitional expansion of `ChannelCircuit.comp`. -/
theorem ChannelCircuit.comp_def {n₁ n₂ n₃ : ℕ} {d₁ : Fin n₁ → ℕ} {d₂ : Fin n₂ → ℕ}
    {d₃ : Fin n₃ → ℕ} (c₂ : ChannelCircuit d₂ d₃) (c₁ : ChannelCircuit d₁ d₂) :
    c₂.comp c₁ = c₁.append c₂ := by rfl

@[simp]
theorem ChannelCircuit.append_id_left {n₁ n₂ : ℕ} {d₁ : Fin n₁ → ℕ} {d₂ : Fin n₂ → ℕ}
    (c : ChannelCircuit d₁ d₂) : (ChannelCircuit.id d₁).append c = c := by rfl

@[simp]
theorem ChannelCircuit.append_id_right {n₁ n₂ : ℕ} {d₁ : Fin n₁ → ℕ} {d₂ : Fin n₂ → ℕ}
    (c : ChannelCircuit d₁ d₂) : c.append (ChannelCircuit.id d₂) = c := by
  induction c with
  | id _ => rfl
  | step g c ih => exact congrArg (ChannelCircuit.step g) ih

@[simp]
theorem ChannelCircuit.append_step {n₁ n₂ n₃ n₄ : ℕ} {d₁ : Fin n₁ → ℕ} {d₂ : Fin n₂ → ℕ}
    {d₃ : Fin n₃ → ℕ} {d₄ : Fin n₄ → ℕ} (g : QuantumGate d₁ d₂) (c₁ : ChannelCircuit d₂ d₃)
    (c₂ : ChannelCircuit d₃ d₄) :
    (ChannelCircuit.step g c₁).append c₂ = .step g (c₁.append c₂) := by rfl

theorem ChannelCircuit.append_assoc {n₁ n₂ n₃ n₄ : ℕ} {d₁ : Fin n₁ → ℕ} {d₂ : Fin n₂ → ℕ}
    {d₃ : Fin n₃ → ℕ} {d₄ : Fin n₄ → ℕ} (c₁ : ChannelCircuit d₁ d₂)
    (c₂ : ChannelCircuit d₂ d₃) (c₃ : ChannelCircuit d₃ d₄) :
    (c₁.append c₂).append c₃ = c₁.append (c₂.append c₃) := by
  induction c₁ with
  | id _ => rfl
  | step g c₁ ih => exact congrArg (ChannelCircuit.step g) (ih c₂)

@[simp]
theorem ChannelCircuit.numGates_append {n₁ n₂ n₃ : ℕ} {d₁ : Fin n₁ → ℕ} {d₂ : Fin n₂ → ℕ}
    {d₃ : Fin n₃ → ℕ} (c₁ : ChannelCircuit d₁ d₂) (c₂ : ChannelCircuit d₂ d₃) :
    (c₁.append c₂).numGates = c₁.numGates + c₂.numGates := by
  induction c₁ with
  | id _ => simp
  | step g c₁ ih => simp [ih, Nat.add_right_comm]

@[simp]
theorem ChannelCircuit.numGates_comp {n₁ n₂ n₃ : ℕ} {d₁ : Fin n₁ → ℕ} {d₂ : Fin n₂ → ℕ}
    {d₃ : Fin n₃ → ℕ} (c₂ : ChannelCircuit d₂ d₃) (c₁ : ChannelCircuit d₁ d₂) :
    (c₂.comp c₁).numGates = c₁.numGates + c₂.numGates := by
  simp [ChannelCircuit.comp_def]

/-- Evaluate a `ChannelCircuit` as a `ℂ`-linear superoperator on density matrices. -/
def ChannelCircuit.evalChannel {n₁ n₂ : ℕ} {d₁ : Fin n₁ → ℕ} {d₂ : Fin n₂ → ℕ} :
    ChannelCircuit d₁ d₂ → Matrix (RegIdx d₁) (RegIdx d₁) ℂ →ₗ[ℂ] Matrix (RegIdx d₂) (RegIdx d₂) ℂ
  | .id _ => LinearMap.id
  | .step g c => c.evalChannel.comp g.evalChannel

@[simp]
theorem ChannelCircuit.evalChannel_id {n : ℕ} (d : Fin n → ℕ) :
    (ChannelCircuit.id d).evalChannel = LinearMap.id := by rfl

@[simp]
theorem ChannelCircuit.evalChannel_step {n₁ n₂ n₃ : ℕ} {d₁ : Fin n₁ → ℕ} {d₂ : Fin n₂ → ℕ}
    {d₃ : Fin n₃ → ℕ} (g : QuantumGate d₁ d₂) (c : ChannelCircuit d₂ d₃) :
    (ChannelCircuit.step g c).evalChannel = c.evalChannel.comp g.evalChannel := by rfl

@[simp]
theorem ChannelCircuit.evalChannel_ofGate {n₁ n₂ : ℕ} {d₁ : Fin n₁ → ℕ} {d₂ : Fin n₂ → ℕ}
    (g : QuantumGate d₁ d₂) :
    (ChannelCircuit.ofGate g).evalChannel = g.evalChannel := by
  simp [ChannelCircuit.ofGate_def]

@[simp]
theorem ChannelCircuit.evalChannel_append {n₁ n₂ n₃ : ℕ} {d₁ : Fin n₁ → ℕ} {d₂ : Fin n₂ → ℕ}
    {d₃ : Fin n₃ → ℕ} (c₁ : ChannelCircuit d₁ d₂) (c₂ : ChannelCircuit d₂ d₃) :
    (c₁.append c₂).evalChannel = c₂.evalChannel.comp c₁.evalChannel := by
  induction c₁ with
  | id _ => simp
  | step g c₁ ih => simp [ih, LinearMap.comp_assoc]

@[simp]
theorem ChannelCircuit.evalChannel_comp {n₁ n₂ n₃ : ℕ} {d₁ : Fin n₁ → ℕ} {d₂ : Fin n₂ → ℕ}
    {d₃ : Fin n₃ → ℕ} (c₂ : ChannelCircuit d₂ d₃) (c₁ : ChannelCircuit d₁ d₂) :
    (c₂.comp c₁).evalChannel = c₂.evalChannel.comp c₁.evalChannel := by
  simp [ChannelCircuit.comp_def]

/-- Every finite-register quantum circuit evaluates to a quantum channel
(`Matrix.IsQuantumChannel`). -/
theorem ChannelCircuit.isQuantumChannel_evalChannel {n₁ n₂ : ℕ} {d₁ : Fin n₁ → ℕ}
    {d₂ : Fin n₂ → ℕ} (c : ChannelCircuit d₁ d₂) : Matrix.IsQuantumChannel c.evalChannel := by
  induction c with
  | id _ => exact Matrix.IsQuantumChannel.id
  | step g c ih => exact ih.comp g.isQuantumChannel_evalChannel

/-- Every quantum circuit preserves density matrices (`Matrix.IsDensityMatrix`). -/
theorem ChannelCircuit.evalChannel_isDensityMatrix {n₁ n₂ : ℕ} {d₁ : Fin n₁ → ℕ}
    {d₂ : Fin n₂ → ℕ} (c : ChannelCircuit d₁ d₂) {ρ : Matrix (RegIdx d₁) (RegIdx d₁) ℂ}
    (hρ : ρ.IsDensityMatrix) : (c.evalChannel ρ).IsDensityMatrix :=
  c.isQuantumChannel_evalChannel.isDensityMatrix hρ

/-- Predicate asserting that every active wire of an elementary gate has qubit dimension `2`. -/
def IsQubitGate {n₁ n₂ : ℕ} {d₁ : Fin n₁ → ℕ} {d₂ : Fin n₂ → ℕ} (_g : QuantumGate d₁ d₂) :
    Prop :=
  (∀ i, d₁ i = 2) ∧ (∀ j, d₂ j = 2)

/-- Definitional expansion of `QuantumInformation.IsQubitGate`. -/
theorem isQubitGate_def {n₁ n₂ : ℕ} {d₁ : Fin n₁ → ℕ} {d₂ : Fin n₂ → ℕ}
    (g : QuantumGate d₁ d₂) : IsQubitGate g = ((∀ i, d₁ i = 2) ∧ (∀ j, d₂ j = 2)) := by rfl

@[simp, grind =]
theorem isQubitGate_iff {n₁ n₂ : ℕ} {d₁ : Fin n₁ → ℕ} {d₂ : Fin n₂ → ℕ}
    (g : QuantumGate d₁ d₂) : IsQubitGate g ↔ (∀ i, d₁ i = 2) ∧ (∀ j, d₂ j = 2) := by rfl

/-- Predicate asserting that every wire and elementary gate in a `ChannelCircuit` operates on
`2`-dimensional qubit registers. -/
def IsQubitCircuit : ∀ {n₁ n₂ : ℕ} {d₁ : Fin n₁ → ℕ} {d₂ : Fin n₂ → ℕ},
    ChannelCircuit d₁ d₂ → Prop
  | _, _, d, _, .id _ => ∀ i, d i = 2
  | _, _, _, _, .step g c => IsQubitGate g ∧ IsQubitCircuit c

@[simp]
theorem isQubitCircuit_id_iff {n : ℕ} (d : Fin n → ℕ) :
    IsQubitCircuit (ChannelCircuit.id d) ↔ ∀ i, d i = 2 := by rfl

@[simp]
theorem isQubitCircuit_step_iff {n₁ n₂ n₃ : ℕ} {d₁ : Fin n₁ → ℕ} {d₂ : Fin n₂ → ℕ}
    {d₃ : Fin n₃ → ℕ} (g : QuantumGate d₁ d₂) (c : ChannelCircuit d₂ d₃) :
    IsQubitCircuit (ChannelCircuit.step g c) ↔ IsQubitGate g ∧ IsQubitCircuit c := by rfl

@[simp]
theorem isQubitCircuit_ofGate_iff {n₁ n₂ : ℕ} {d₁ : Fin n₁ → ℕ} {d₂ : Fin n₂ → ℕ}
    (g : QuantumGate d₁ d₂) :
    IsQubitCircuit (ChannelCircuit.ofGate g) ↔ IsQubitGate g := by
  simp only [ChannelCircuit.ofGate_def, isQubitCircuit_step_iff, isQubitCircuit_id_iff,
    isQubitGate_iff]
  exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, h.2⟩⟩

/-- Concatenation of qubit circuits is a qubit circuit. -/
theorem IsQubitCircuit.append {n₁ n₂ n₃ : ℕ} {d₁ : Fin n₁ → ℕ} {d₂ : Fin n₂ → ℕ}
    {d₃ : Fin n₃ → ℕ} {c₁ : ChannelCircuit d₁ d₂} {c₂ : ChannelCircuit d₂ d₃}
    (hc₁ : IsQubitCircuit c₁) (hc₂ : IsQubitCircuit c₂) :
    IsQubitCircuit (c₁.append c₂) := by
  induction c₁ with
  | id _ => exact hc₂
  | step g c₁ ih => exact ⟨hc₁.1, ih hc₁.2 hc₂⟩

/-- Composition of qubit circuits is a qubit circuit. -/
theorem IsQubitCircuit.comp {n₁ n₂ n₃ : ℕ} {d₁ : Fin n₁ → ℕ} {d₂ : Fin n₂ → ℕ} {d₃ : Fin n₃ → ℕ}
    {c₂ : ChannelCircuit d₂ d₃} {c₁ : ChannelCircuit d₁ d₂} (hc₂ : IsQubitCircuit c₂)
    (hc₁ : IsQubitCircuit c₁) : IsQubitCircuit (c₂.comp c₁) :=
  hc₁.append hc₂

/-- Pure unitary gate acting on one or two wires of a uniform `n`-qubit register. -/
inductive QubitUnitaryGate (n : ℕ) : Type where
  | single (i : Fin n) (U : Matrix.unitaryGroup (Fin 2) ℂ) : QubitUnitaryGate n
  | two (i j : Fin n) (hij : i ≠ j) (U : Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) :
      QubitUnitaryGate n

/-- Embed a `QubitUnitaryGate n` as a `QuantumGate (qubitDims n) (qubitDims n)`. -/
def QubitUnitaryGate.toGate {n : ℕ} :
    QubitUnitaryGate n → QuantumGate (qubitDims n) (qubitDims n)
  | .single i U => .single (qubitDims n) i U
  | .two i j hij U => .two (qubitDims n) i j hij U

/-- Unitary matrix realized by a single `QubitUnitaryGate n`. -/
def QubitUnitaryGate.evalUnitary {n : ℕ} :
    QubitUnitaryGate n → Matrix.unitaryGroup (Fin n → Fin 2) ℂ
  | .single i U =>
      ⟨Matrix.subsystemLift (α := fun _ ↦ Fin 2) i (U : Matrix (Fin 2) (Fin 2) ℂ),
        subsystemLift_mem_unitaryGroup (α := fun _ ↦ Fin 2) i U.2⟩
  | .two i j hij U =>
      ⟨twoSiteLift (α := fun _ ↦ Fin 2) i j hij (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
        twoSiteLift_mem_unitaryGroup (α := fun _ ↦ Fin 2) i j hij U.2⟩

@[simp]
theorem QubitUnitaryGate.evalUnitary_single {n : ℕ} (i : Fin n)
    (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    ((QubitUnitaryGate.single i U).evalUnitary :
      Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) =
      Matrix.subsystemLift (α := fun _ ↦ Fin 2) i (U : Matrix (Fin 2) (Fin 2) ℂ) := by rfl

@[simp]
theorem QubitUnitaryGate.evalUnitary_two {n : ℕ} (i j : Fin n) (hij : i ≠ j)
    (U : Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) :
    ((QubitUnitaryGate.two i j hij U).evalUnitary :
      Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) =
      twoSiteLift (α := fun _ ↦ Fin 2) i j hij
        (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by rfl

/-- Convert a list of `QubitUnitaryGate n` into a `ChannelCircuit (qubitDims n) (qubitDims n)`. -/
def toChannelCircuit {n : ℕ} :
    List (QubitUnitaryGate n) → ChannelCircuit (qubitDims n) (qubitDims n)
  | [] => .id (qubitDims n)
  | g :: gs => .step g.toGate (toChannelCircuit gs)

/-- Unitary matrix realized by sequential execution of a list of `QubitUnitaryGate n`. -/
def evalUnitaryList {n : ℕ} :
    List (QubitUnitaryGate n) → Matrix.unitaryGroup (Fin n → Fin 2) ℂ
  | [] => 1
  | g :: gs => evalUnitaryList gs * g.evalUnitary

@[simp]
theorem evalUnitaryList_nil {n : ℕ} :
    evalUnitaryList ([] : List (QubitUnitaryGate n)) = 1 := by rfl

@[simp]
theorem evalUnitaryList_cons {n : ℕ} (g : QubitUnitaryGate n) (gs : List (QubitUnitaryGate n)) :
    evalUnitaryList (g :: gs) = evalUnitaryList gs * g.evalUnitary := by rfl

@[simp]
theorem evalUnitaryList_append {n : ℕ} (gs₁ gs₂ : List (QubitUnitaryGate n)) :
    evalUnitaryList (gs₁ ++ gs₂) = evalUnitaryList gs₂ * evalUnitaryList gs₁ := by
  induction gs₁ with
  | nil => simp
  | cons g gs₁ ih => simp [ih, mul_assoc]

@[simp]
theorem toChannelCircuit_nil {n : ℕ} :
    toChannelCircuit ([] : List (QubitUnitaryGate n)) = .id (qubitDims n) := by rfl

@[simp]
theorem toChannelCircuit_cons {n : ℕ} (g : QubitUnitaryGate n) (gs : List (QubitUnitaryGate n)) :
    toChannelCircuit (g :: gs) = .step g.toGate (toChannelCircuit gs) := by rfl

@[simp]
theorem numGates_toChannelCircuit {n : ℕ} (gs : List (QubitUnitaryGate n)) :
    (toChannelCircuit gs).numGates = gs.length := by
  induction gs with
  | nil => simp
  | cons g gs ih => simp [ih]

@[simp]
theorem toChannelCircuit_append {n : ℕ} (gs₁ gs₂ : List (QubitUnitaryGate n)) :
    toChannelCircuit (gs₁ ++ gs₂) = (toChannelCircuit gs₁).append (toChannelCircuit gs₂) := by
  induction gs₁ with
  | nil => rfl
  | cons g gs₁ ih => simp [ih]

@[simp]
theorem isQubitCircuit_toChannelCircuit {n : ℕ} (gs : List (QubitUnitaryGate n)) :
    IsQubitCircuit (toChannelCircuit gs) := by
  induction gs with
  | nil => intro i; rfl
  | cons g gs ih =>
    refine ⟨⟨fun _ ↦ rfl, fun _ ↦ rfl⟩, ih⟩

private lemma unitaryChannel_mul {α β γ : Type*} [Fintype α] [Fintype β]
    (B : Matrix γ β ℂ) (A : Matrix β α ℂ) :
    Matrix.unitaryChannel (B * A) =
      (Matrix.unitaryChannel B).comp (Matrix.unitaryChannel A) := by
  ext1 X
  simp only [LinearMap.comp_apply, Matrix.unitaryChannel_apply, Matrix.conjTranspose_mul,
    Matrix.mul_assoc]

private lemma evalChannel_toGate_eq {n : ℕ} (g : QubitUnitaryGate n) :
    g.toGate.evalChannel =
      Matrix.unitaryChannel (g.evalUnitary : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) := by
  cases g with
  | single i U =>
    change (QuantumGate.single (qubitDims n) i U).evalChannel = _
    rw [QuantumGate.evalChannel_single]
    rfl
  | two i j hij U =>
    change (QuantumGate.two (qubitDims n) i j hij U).evalChannel = _
    rw [QuantumGate.evalChannel_two]
    rfl

/-- Evaluating `toChannelCircuit gs` equals conjugation by `evalUnitaryList gs`. -/
theorem evalChannel_toChannelCircuit {n : ℕ} (gs : List (QubitUnitaryGate n)) :
    (toChannelCircuit gs).evalChannel =
      Matrix.unitaryChannel (evalUnitaryList gs : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) := by
  induction gs with
  | nil =>
    rw [toChannelCircuit_nil, ChannelCircuit.evalChannel_id, evalUnitaryList, OneMemClass.coe_one]
    ext1 X
    simp only [LinearMap.id_apply, Matrix.unitaryChannel_apply, Matrix.conjTranspose_one,
      Matrix.one_mul, Matrix.mul_one]
  | cons g gs ih =>
    rw [toChannelCircuit_cons, ChannelCircuit.evalChannel_step, ih, evalChannel_toGate_eq,
      ← unitaryChannel_mul, evalUnitaryList, Submonoid.coe_mul]

/-- Lift a qubit unitary matrix along an injective wire embedding `e : Fin r ↪ Fin n`, acting as
identity on wires outside the image of `e`. -/
def liftQubitMatrix {r n : ℕ} (e : Fin r ↪ Fin n)
    (U : Matrix (Fin r → Fin 2) (Fin r → Fin 2) ℂ) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  Matrix.of fun σ τ ↦ if ∀ k : Fin n, (∀ i : Fin r, e i ≠ k) → σ k = τ k then
    U (σ ∘ e) (τ ∘ e) else 0

/-- Definitional expansion of `QuantumInformation.liftQubitMatrix`. -/
theorem liftQubitMatrix_def {r n : ℕ} (e : Fin r ↪ Fin n)
    (U : Matrix (Fin r → Fin 2) (Fin r → Fin 2) ℂ) :
    liftQubitMatrix e U = Matrix.of fun σ τ ↦
      if ∀ k : Fin n, (∀ i : Fin r, e i ≠ k) → σ k = τ k then U (σ ∘ e) (τ ∘ e) else 0 := by rfl

@[simp, grind =]
theorem liftQubitMatrix_apply {r n : ℕ} (e : Fin r ↪ Fin n)
    (U : Matrix (Fin r → Fin 2) (Fin r → Fin 2) ℂ) (σ τ : Fin n → Fin 2) :
    liftQubitMatrix e U σ τ =
      if ∀ k : Fin n, (∀ i : Fin r, e i ≠ k) → σ k = τ k then U (σ ∘ e) (τ ∘ e) else 0 := by
  rfl

@[simp]
theorem liftQubitMatrix_one {r n : ℕ} (e : Fin r ↪ Fin n) :
    liftQubitMatrix e (1 : Matrix (Fin r → Fin 2) (Fin r → Fin 2) ℂ) = 1 := by
  ext σ τ
  simp only [liftQubitMatrix_apply, Matrix.one_apply]
  by_cases h1 : ∀ k : Fin n, (∀ i : Fin r, e i ≠ k) → σ k = τ k
  · by_cases h2 : σ ∘ e = τ ∘ e
    · have hst : σ = τ := funext fun k ↦ by
        by_cases hk : ∃ i, e i = k
        · obtain ⟨i, rfl⟩ := hk; exact congrFun h2 i
        · push Not at hk; exact h1 k hk
      rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left hst]
    · have hne : σ ≠ τ := fun hst ↦ h2 (congrArg (· ∘ e) hst)
      rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right hne]
  · have hne : σ ≠ τ := fun hst ↦ h1 fun k _ ↦ congrFun hst k
    rw [ite_eq_right h1, ite_eq_right hne]

@[simp]
theorem liftQubitMatrix_mul {r n : ℕ} (e : Fin r ↪ Fin n)
    (A B : Matrix (Fin r → Fin 2) (Fin r → Fin 2) ℂ) :
    liftQubitMatrix e (A * B) = liftQubitMatrix e A * liftQubitMatrix e B := by
  classical
  ext σ τ
  simp only [liftQubitMatrix_apply, Matrix.mul_apply]
  by_cases h : ∀ k : Fin n, (∀ i : Fin r, e i ≠ k) → σ k = τ k
  · rw [ite_eq_left h]
    let f : (Fin r → Fin 2) → (Fin n → Fin 2) := fun z k ↦
      if hk : ∃ i, e i = k then z hk.choose else σ k
    have hf_comp (z : Fin r → Fin 2) : f z ∘ e = z := funext fun i ↦ by
      have hk : ∃ j, e j = e i := ⟨i, rfl⟩
      simp only [Function.comp_apply, f, hk, ↓reduceDIte]
      exact congrArg z (e.injective hk.choose_spec)
    have hf_out (z : Fin r → Fin 2) {k : Fin n} (hk : ∀ i, e i ≠ k) : f z k = σ k := by
      have hnot : ¬ ∃ i, e i = k := fun ⟨i, hi⟩ ↦ hk i hi
      simp [f, hnot]
    have hf_inj : Function.Injective f := fun z₁ z₂ hz ↦ by
      rw [← hf_comp z₁, ← hf_comp z₂, hz]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
    · rw [Finset.sum_image (fun z₁ _ z₂ _ hz ↦ hf_inj hz)]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      have h1 : ∀ k, (∀ i, e i ≠ k) → σ k = f z k := fun k hk ↦ (hf_out z hk).symm
      have h2 : ∀ k, (∀ i, e i ≠ k) → f z k = τ k := fun k hk ↦ (hf_out z hk).trans (h k hk)
      rw [ite_eq_left h2, ite_eq_left h1, hf_comp]
    · intro ρ _ hρ
      have hnot : ¬ ((∀ k, (∀ i, e i ≠ k) → σ k = ρ k) ∧
          (∀ k, (∀ i, e i ≠ k) → ρ k = τ k)) := fun ⟨h1, _⟩ ↦ by
        apply hρ
        refine Finset.mem_image.mpr ⟨ρ ∘ e, Finset.mem_univ _, funext fun k ↦ ?_⟩
        by_cases hk : ∃ i, e i = k
        · obtain ⟨i, rfl⟩ := hk
          have hk' : ∃ j, e j = e i := ⟨i, rfl⟩
          simp only [f, hk', ↓reduceDIte, Function.comp_apply]
          exact congrArg ρ hk'.choose_spec
        · push Not at hk
          have hnot' : ¬ ∃ i, e i = k := fun ⟨i, hi⟩ ↦ hk i hi
          dsimp only [f]
          rw [dite_eq_right hnot']
          exact h1 k hk
      by_cases h1 : ∀ k, (∀ i, e i ≠ k) → σ k = ρ k
      · have h2 : ¬ ∀ k, (∀ i, e i ≠ k) → ρ k = τ k := fun h2 ↦ hnot ⟨h1, h2⟩
        rw [ite_eq_right h2, mul_zero]
      · rw [ite_eq_right h1, zero_mul]
  · rw [ite_eq_right h]
    symm
    refine Finset.sum_eq_zero fun ρ _ ↦ ?_
    by_cases h1 : ∀ k, (∀ i, e i ≠ k) → σ k = ρ k
    · have h2 : ¬ ∀ k, (∀ i, e i ≠ k) → ρ k = τ k := fun h2 ↦
        h fun k hk ↦ (h1 k hk).trans (h2 k hk)
      rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

/-- Lift a list of `QubitUnitaryGate r` along an injective wire embedding `e : Fin r ↪ Fin n`. -/
def liftQubitGates {r n : ℕ} (e : Fin r ↪ Fin n) :
    List (QubitUnitaryGate r) → List (QubitUnitaryGate n)
  | [] => []
  | .single i U :: gs => .single (e i) U :: liftQubitGates e gs
  | .two i j hij U :: gs => .two (e i) (e j) (e.injective.ne hij) U :: liftQubitGates e gs

@[simp]
theorem length_liftQubitGates {r n : ℕ} (e : Fin r ↪ Fin n) (gs : List (QubitUnitaryGate r)) :
    (liftQubitGates e gs).length = gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih => cases g <;> simp [liftQubitGates, ih]

@[simp]
theorem liftQubitGates_append {r n : ℕ} (e : Fin r ↪ Fin n) (gs₁ gs₂ : List (QubitUnitaryGate r)) :
    liftQubitGates e (gs₁ ++ gs₂) = liftQubitGates e gs₁ ++ liftQubitGates e gs₂ := by
  induction gs₁ with
  | nil => rfl
  | cons g gs₁ ih => cases g <;> simp [liftQubitGates, ih]

private lemma liftQubitMatrix_subsystemLift {r n : ℕ} (e : Fin r ↪ Fin n) (i : Fin r)
    (U : Matrix (Fin 2) (Fin 2) ℂ) :
    liftQubitMatrix e (Matrix.subsystemLift (α := fun _ ↦ Fin 2) i U) =
      Matrix.subsystemLift (α := fun _ ↦ Fin 2) (e i) U := by
  ext σ τ
  simp only [liftQubitMatrix_apply, Matrix.subsystemLift_apply]
  have hiff : (∀ k : Fin n, k ≠ e i → σ k = τ k) ↔
      ((∀ k : Fin n, (∀ j : Fin r, e j ≠ k) → σ k = τ k) ∧
        ∀ j : Fin r, j ≠ i → (σ ∘ e) j = (τ ∘ e) j) := by
    refine ⟨fun h ↦ ⟨fun k hk ↦ h k (hk i).symm, fun j hj ↦ h (e j) (e.injective.ne hj)⟩,
      fun ⟨h1, h2⟩ k hk ↦ ?_⟩
    by_cases hrange : ∃ j, e j = k
    · obtain ⟨j, rfl⟩ := hrange
      exact h2 j (fun heq ↦ hk (congrArg e heq))
    · push Not at hrange
      exact h1 k hrange
  by_cases h1 : ∀ k : Fin n, (∀ j : Fin r, e j ≠ k) → σ k = τ k
  · by_cases h2 : ∀ j : Fin r, j ≠ i → (σ ∘ e) j = (τ ∘ e) j
    · have h3 := hiff.mpr ⟨h1, h2⟩
      rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h3]
      rfl
    · have h3 : ¬ ∀ k : Fin n, k ≠ e i → σ k = τ k := fun hL ↦ h2 (hiff.mp hL).2
      rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right h3]
  · have h3 : ¬ ∀ k : Fin n, k ≠ e i → σ k = τ k := fun hL ↦ h1 (hiff.mp hL).1
    rw [ite_eq_right h1, ite_eq_right h3]

private lemma liftQubitMatrix_twoSiteLift {r n : ℕ} (e : Fin r ↪ Fin n) (i j : Fin r)
    (hij : i ≠ j) (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    liftQubitMatrix e (twoSiteLift (α := fun _ ↦ Fin 2) i j hij U) =
      twoSiteLift (α := fun _ ↦ Fin 2) (e i) (e j) (e.injective.ne hij) U := by
  ext σ τ
  simp only [liftQubitMatrix_apply, twoSiteLift_apply]
  have hiff : (∀ k : Fin n, k ≠ e i → k ≠ e j → σ k = τ k) ↔
      ((∀ k : Fin n, (∀ s : Fin r, e s ≠ k) → σ k = τ k) ∧
        ∀ s : Fin r, s ≠ i → s ≠ j → (σ ∘ e) s = (τ ∘ e) s) := by
    refine ⟨fun h ↦ ⟨fun k hk ↦ h k (hk i).symm (hk j).symm,
        fun s hsi hsj ↦ h (e s) (e.injective.ne hsi) (e.injective.ne hsj)⟩,
      fun ⟨h1, h2⟩ k hki hkj ↦ ?_⟩
    by_cases hrange : ∃ s, e s = k
    · obtain ⟨s, rfl⟩ := hrange
      exact h2 s (fun hsi ↦ hki (congrArg e hsi)) (fun hsj ↦ hkj (congrArg e hsj))
    · push Not at hrange
      exact h1 k hrange
  by_cases h1 : ∀ k : Fin n, (∀ s : Fin r, e s ≠ k) → σ k = τ k
  · by_cases h2 : ∀ s : Fin r, s ≠ i → s ≠ j → (σ ∘ e) s = (τ ∘ e) s
    · have h3 := hiff.mpr ⟨h1, h2⟩
      rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h3]
      rfl
    · have h3 : ¬ ∀ k : Fin n, k ≠ e i → k ≠ e j → σ k = τ k := fun hL ↦ h2 (hiff.mp hL).2
      rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right h3]
  · have h3 : ¬ ∀ k : Fin n, k ≠ e i → k ≠ e j → σ k = τ k := fun hL ↦ h1 (hiff.mp hL).1
    rw [ite_eq_right h1, ite_eq_right h3]

private lemma evalUnitary_single_coe {n : ℕ} (i : Fin n) (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    ((QubitUnitaryGate.single i U).evalUnitary : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) =
      Matrix.subsystemLift (α := fun _ ↦ Fin 2) i (U : Matrix (Fin 2) (Fin 2) ℂ) := rfl

private lemma evalUnitary_two_coe {n : ℕ} (i j : Fin n) (hij : i ≠ j)
    (U : Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) :
    ((QubitUnitaryGate.two i j hij U).evalUnitary : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) =
      twoSiteLift (α := fun _ ↦ Fin 2) i j hij (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :=
  rfl

/-- Lifting a qubit unitary gate list along `e : Fin r ↪ Fin n` lifts its unitary matrix via
`liftQubitMatrix e`. -/
@[simp]
theorem evalUnitaryList_liftQubitGates {r n : ℕ} (e : Fin r ↪ Fin n)
    (gs : List (QubitUnitaryGate r)) :
    (evalUnitaryList (liftQubitGates e gs) : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) =
      liftQubitMatrix e (evalUnitaryList gs : Matrix (Fin r → Fin 2) (Fin r → Fin 2) ℂ) := by
  induction gs with
  | nil => simp [liftQubitGates, evalUnitaryList]
  | cons g gs ih =>
    cases g with
    | single i U =>
      rw [liftQubitGates, evalUnitaryList, evalUnitaryList, Submonoid.coe_mul,
        Submonoid.coe_mul, ih, evalUnitary_single_coe, evalUnitary_single_coe,
        ← liftQubitMatrix_subsystemLift, ← liftQubitMatrix_mul]
    | two i j hij U =>
      rw [liftQubitGates, evalUnitaryList, evalUnitaryList, Submonoid.coe_mul,
        Submonoid.coe_mul, ih, evalUnitary_two_coe, evalUnitary_two_coe,
        ← liftQubitMatrix_twoSiteLift, ← liftQubitMatrix_mul]

/-- Initialize `m` ancilla qubits in `|0⟩` at the right end of an `n`-qubit register. -/
def initAncillasCircuit (n : ℕ) :
    (m : ℕ) → ChannelCircuit (qubitDims n) (qubitDims (n + m))
  | 0 => .id (qubitDims n)
  | m + 1 =>
    (initAncillasCircuit n m).append
      (.ofGate (.initAncilla (qubitDims (n + m + 1)) (Fin.last (n + m)) (by norm_num)))

/-- Discard the last `m` ancilla qubits from an `(n + m)`-qubit register. -/
def discardAncillasCircuit (n : ℕ) :
    (m : ℕ) → ChannelCircuit (qubitDims (n + m)) (qubitDims n)
  | 0 => .id (qubitDims n)
  | m + 1 =>
    .step (.discard (qubitDims (n + m + 1)) (Fin.last (n + m))) (discardAncillasCircuit n m)

/-- Wrap an `(n + m)`-qubit unitary gate list with `m` clean ancilla initializations at the start
and `m` ancilla discards at the end, yielding an `n`-qubit circuit. -/
def withCleanAncillas (n m : ℕ) (gs : List (QubitUnitaryGate (n + m))) :
    ChannelCircuit (qubitDims n) (qubitDims n) :=
  ((initAncillasCircuit n m).append (toChannelCircuit gs)).append (discardAncillasCircuit n m)

@[simp]
theorem initAncillasCircuit_zero (n : ℕ) :
    initAncillasCircuit n 0 = .id (qubitDims n) := by rfl

theorem initAncillasCircuit_succ (n m : ℕ) :
    initAncillasCircuit n (m + 1) =
      (initAncillasCircuit n m).append
        (.ofGate (.initAncilla (qubitDims (n + m + 1)) (Fin.last (n + m)) (by norm_num))) := by rfl

@[simp]
theorem discardAncillasCircuit_zero (n : ℕ) :
    discardAncillasCircuit n 0 = .id (qubitDims n) := by rfl

theorem discardAncillasCircuit_succ (n m : ℕ) :
    discardAncillasCircuit n (m + 1) =
      .step (.discard (qubitDims (n + m + 1)) (Fin.last (n + m)))
        (discardAncillasCircuit n m) := by rfl

@[simp]
theorem numGates_initAncillasCircuit (n m : ℕ) :
    (initAncillasCircuit n m).numGates = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [initAncillasCircuit, ih]

@[simp]
theorem numGates_discardAncillasCircuit (n m : ℕ) :
    (discardAncillasCircuit n m).numGates = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [discardAncillasCircuit, ih]

@[simp]
theorem numGates_withCleanAncillas (n m : ℕ) (gs : List (QubitUnitaryGate (n + m))) :
    (withCleanAncillas n m gs).numGates = gs.length + 2 * m := by
  simp [withCleanAncillas]
  omega

theorem isQubitCircuit_initAncillasCircuit (n m : ℕ) :
    IsQubitCircuit (initAncillasCircuit n m) := by
  induction m with
  | zero => intro i; rfl
  | succ m ih =>
    exact ih.append ((isQubitCircuit_ofGate_iff _).mpr ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩)

theorem isQubitCircuit_discardAncillasCircuit (n m : ℕ) :
    IsQubitCircuit (discardAncillasCircuit n m) := by
  induction m with
  | zero => intro i; rfl
  | succ m ih => exact ⟨⟨fun _ ↦ rfl, fun _ ↦ rfl⟩, ih⟩

theorem isQubitCircuit_withCleanAncillas (n m : ℕ) (gs : List (QubitUnitaryGate (n + m))) :
    IsQubitCircuit (withCleanAncillas n m gs) :=
  ((isQubitCircuit_initAncillasCircuit n m).append (isQubitCircuit_toChannelCircuit gs)).append
    (isQubitCircuit_discardAncillasCircuit n m)

/-- Multi-ancilla initialization isometry embedding `n` system qubits into `n + m` qubits with
ancillas set to `0`. -/
def ancInitBlockIsometry (n : ℕ) :
    (m : ℕ) → Matrix (Fin (n + m) → Fin 2) (Fin n → Fin 2) ℂ
  | 0 => 1
  | m + 1 =>
    ancillaInitIsometry (α := fun _ ↦ Fin 2) (Fin.last (n + m)) (0 : Fin 2) *
      ancInitBlockIsometry n m

@[simp]
theorem ancInitBlockIsometry_apply (n m : ℕ) (τ : Fin (n + m) → Fin 2) (σ : Fin n → Fin 2) :
    ancInitBlockIsometry n m τ σ =
      if (∀ j : Fin n, τ (Fin.castAdd m j) = σ j) ∧
          (∀ r : Fin m, τ (Fin.natAdd n r) = 0) then 1 else 0 := by
  induction m with
  | zero =>
    change (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) τ σ = _
    have hiff : τ = σ ↔ (∀ j : Fin n, τ (Fin.castAdd 0 j) = σ j) ∧
        (∀ r : Fin 0, τ (Fin.natAdd n r) = 0) :=
      ⟨fun h ↦ ⟨fun j ↦ congrFun h j, fun r ↦ r.elim0⟩, fun ⟨h, _⟩ ↦ funext fun j ↦ h j⟩
    by_cases h : τ = σ
    · rw [ite_eq_left (hiff.mp h)]; subst h; simp
    · rw [ite_eq_right (mt hiff.mpr h), Matrix.one_apply_ne h]
  | succ m ih =>
    rw [ancInitBlockIsometry, Matrix.mul_apply]
    have hl (ρ : Fin (n + m) → Fin 2) :
        ancillaInitIsometry (α := fun _ ↦ Fin 2) (Fin.last (n + m)) 0 τ ρ *
            ancInitBlockIsometry n m ρ σ =
          if τ = Fin.insertNth (Fin.last (n + m)) 0 ρ then
            ancInitBlockIsometry n m ρ σ
          else 0 := by
      simp
    simp_rw [hl]
    by_cases hlast : τ (Fin.last (n + m)) = 0
    · let ρ₀ : Fin (n + m) → Fin 2 := fun j ↦ τ j.castSucc
      have hτ : τ = Fin.insertNth (Fin.last (n + m)) 0 ρ₀ := by
        ext k
        refine Fin.lastCases ?_ ?_ k
        · simp [hlast]
        · intro j; simp [ρ₀]
      rw [Finset.sum_eq_single ρ₀]
      · simp only [← hτ, ↓reduceIte, ih ρ₀]
        have hiff : ((∀ j : Fin n, ρ₀ (Fin.castAdd m j) = σ j) ∧
            (∀ r : Fin m, ρ₀ (Fin.natAdd n r) = 0)) ↔
            ((∀ j : Fin n, τ (Fin.castAdd (m + 1) j) = σ j) ∧
              (∀ r : Fin (m + 1), τ (Fin.natAdd n r) = 0)) := by
          refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun j ↦ h1 j, fun r ↦ ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨fun j ↦ h1 j, ?_⟩⟩
          · refine Fin.lastCases ?_ ?_ r
            · exact hlast
            · intro r'; exact h2 r'
          · intro r'; exact h2 r'.castSucc
        by_cases hL : (∀ j : Fin n, ρ₀ (Fin.castAdd m j) = σ j) ∧
            (∀ r : Fin m, ρ₀ (Fin.natAdd n r) = 0)
        · rw [ite_eq_left hL, ite_eq_left (hiff.mp hL)]
        · rw [ite_eq_right hL, ite_eq_right (mt hiff.mpr hL)]
      · intro ρ _ hρ
        have hne : τ ≠ Fin.insertNth (Fin.last (n + m)) 0 ρ := fun heq ↦
          hρ (funext fun j ↦ by simpa [ρ₀] using congrFun heq.symm j.castSucc)
        rw [ite_eq_right hne]
      · simp
    · have hne : ∀ ρ, τ ≠ Fin.insertNth (Fin.last (n + m)) 0 ρ := fun ρ heq ↦
        hlast (by simpa using congrFun heq (Fin.last (n + m)))
      have hnot : ¬ ((∀ j : Fin n, τ (Fin.castAdd (m + 1) j) = σ j) ∧
          (∀ r : Fin (m + 1), τ (Fin.natAdd n r) = 0)) := fun ⟨_, h2⟩ ↦
        hlast (by simpa using h2 (Fin.last m))
      rw [ite_eq_right hnot]
      exact Finset.sum_eq_zero fun ρ _ ↦ ite_eq_right (hne ρ)

theorem evalChannel_initAncillasCircuit (n m : ℕ) :
    (initAncillasCircuit n m).evalChannel = Matrix.unitaryChannel (ancInitBlockIsometry n m) := by
  induction m with
  | zero =>
    ext1 X
    change X = ancInitBlockIsometry n 0 * X * (ancInitBlockIsometry n 0)ᴴ
    rw [ancInitBlockIsometry, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  | succ m ih =>
    rw [initAncillasCircuit, ChannelCircuit.evalChannel_append, ih,
      ChannelCircuit.evalChannel_ofGate]
    change (QuantumGate.initAncilla (qubitDims (n + m + 1)) (Fin.last (n + m))
        (by norm_num)).evalChannel.comp (Matrix.unitaryChannel (ancInitBlockIsometry n m)) = _
    rw [QuantumGate.evalChannel_initAncilla]
    change (ancillaInitChannel (α := fun _ ↦ Fin 2) (Fin.last (n + m)) 0).comp
        (Matrix.unitaryChannel (ancInitBlockIsometry n m)) = _
    rw [ancillaInitChannel_def, ancInitBlockIsometry]
    exact (unitaryChannel_mul _ _).symm

private lemma evalChannel_discardAncillasCircuit_anc (n m : ℕ)
    (Y : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    (discardAncillasCircuit n m).evalChannel
        (Matrix.unitaryChannel (ancInitBlockIsometry n m) Y) = Y := by
  induction m with
  | zero =>
    change ancInitBlockIsometry n 0 * Y * (ancInitBlockIsometry n 0)ᴴ = Y
    rw [ancInitBlockIsometry, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  | succ m ih =>
    rw [discardAncillasCircuit, ChannelCircuit.evalChannel_step, LinearMap.comp_apply]
    change (discardAncillasCircuit n m).evalChannel
        ((QuantumGate.discard (qubitDims (n + m + 1)) (Fin.last (n + m))).evalChannel
          (Matrix.unitaryChannel (ancInitBlockIsometry n (m + 1)) Y)) = Y
    rw [QuantumGate.evalChannel_discard, ancInitBlockIsometry, unitaryChannel_mul,
      LinearMap.comp_apply]
    change (discardAncillasCircuit n m).evalChannel
        (discardChannel (α := fun _ ↦ Fin 2) (Fin.last (n + m))
          (ancillaInitChannel (α := fun _ ↦ Fin 2) (Fin.last (n + m)) 0
            (Matrix.unitaryChannel (ancInitBlockIsometry n m) Y))) = Y
    rw [discardChannel_ancillaInitChannel, ih]

/-- Clean-ancilla realization theorem: if a unitary circuit `gs` on `n + m` qubits implements a
unitary `W` satisfying `W (|x⟩ ⊗ |0^m⟩) = (U |x⟩) ⊗ |0^m⟩` (`W * V_m = V_m * U`), then wrapping
`gs` in `m` clean ancilla initializations and discards implements `Matrix.unitaryChannel U`. -/
theorem evalChannel_withCleanAncillas {n m : ℕ} {gs : List (QubitUnitaryGate (n + m))}
    {U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ}
    (hclean : (evalUnitaryList gs : Matrix (Fin (n + m) → Fin 2) (Fin (n + m) → Fin 2) ℂ) *
        ancInitBlockIsometry n m = ancInitBlockIsometry n m * U) :
    (withCleanAncillas n m gs).evalChannel = Matrix.unitaryChannel U := by
  ext1 X
  simp only [withCleanAncillas, ChannelCircuit.evalChannel_append, LinearMap.comp_apply,
    evalChannel_initAncillasCircuit, evalChannel_toChannelCircuit]
  let X' : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ := X
  let W : Matrix (Fin (n + m) → Fin 2) (Fin (n + m) → Fin 2) ℂ := evalUnitaryList gs
  have hconj :
      Matrix.unitaryChannel W (Matrix.unitaryChannel (ancInitBlockIsometry n m) X') =
        Matrix.unitaryChannel (ancInitBlockIsometry n m) (Matrix.unitaryChannel U X') := by
    simp only [Matrix.unitaryChannel_apply]
    have hcleanW : W * ancInitBlockIsometry n m = ancInitBlockIsometry n m * U := hclean
    have hclean' : (ancInitBlockIsometry n m)ᴴ * Wᴴ = Uᴴ * (ancInitBlockIsometry n m)ᴴ := by
      simpa [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose hcleanW
    calc
      W * (ancInitBlockIsometry n m * X' * (ancInitBlockIsometry n m)ᴴ) * Wᴴ
          = (W * ancInitBlockIsometry n m) * X' * ((ancInitBlockIsometry n m)ᴴ * Wᴴ) := by
              simp only [Matrix.mul_assoc]
      _ = (ancInitBlockIsometry n m * U) * X' * (Uᴴ * (ancInitBlockIsometry n m)ᴴ) := by
            rw [hcleanW, hclean']
      _ = ancInitBlockIsometry n m * (U * X' * Uᴴ) * (ancInitBlockIsometry n m)ᴴ := by
            simp only [Matrix.mul_assoc]
  have hconj' :
      Matrix.unitaryChannel W (Matrix.unitaryChannel (ancInitBlockIsometry n m) X) =
        Matrix.unitaryChannel (ancInitBlockIsometry n m) (Matrix.unitaryChannel U X) := hconj
  rw [hconj', evalChannel_discardAncillasCircuit_anc]

/-- Non-vacuity witness: applying a single-qubit bit-flip gate with one clean ancilla yields a
valid qubit circuit of gate count `3` implementing the non-identity bit-flip unitary channel on
`1` qubit (`\label{prop:qc-circuit-witness}`). -/
theorem qubitCircuit_cleanAncilla_bitFlip_witness :
    let Xmat : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![
      ![0, 1],
      ![1, 0]
    ]
    have hX : Xmat ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff']
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Xmat, Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.conjTranspose_apply]
    let g : QubitUnitaryGate 2 := .single 0 ⟨Xmat, hX⟩
    let c := withCleanAncillas 1 1 [g]
    let ket0proj : Matrix (RegIdx (qubitDims 1)) (RegIdx (qubitDims 1)) ℂ :=
      Matrix.of fun σ τ ↦ if σ 0 = 0 ∧ τ 0 = 0 then 1 else 0
    c.numGates = 3 ∧ IsQubitCircuit c ∧ Matrix.IsQuantumChannel c.evalChannel ∧
      c.evalChannel ket0proj ≠ ket0proj := by
  intro Xmat hX g c ket0proj
  let U : Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℂ :=
    Matrix.submatrix Xmat (fun σ ↦ σ 0) (fun τ ↦ τ 0)
  have hclean :
      (evalUnitaryList [g] : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) *
          ancInitBlockIsometry 1 1 =
        ancInitBlockIsometry 1 1 * U := by
    ext τ σ
    rw [Matrix.mul_apply, Matrix.mul_apply, evalUnitaryList, evalUnitaryList, one_mul,
      evalUnitary_single_coe]
    have hcast0 : ∀ j : Fin 1, Fin.castAdd 1 j = (0 : Fin 2) := fun j ↦ by fin_cases j; rfl
    have hanc (ρ : Fin 2 → Fin 2) (s : Fin 1 → Fin 2) :
        ancInitBlockIsometry 1 1 ρ s = if ρ 0 = s 0 ∧ ρ 1 = 0 then 1 else 0 := by
      rw [ancInitBlockIsometry_apply]
      simp [Fin.forall_fin_one, hcast0]
    have hsub (a b : Fin 2 → Fin 2) :
        Matrix.subsystemLift (α := fun _ ↦ Fin 2) 0 Xmat a b =
          if a 1 = b 1 then Xmat (a 0) (b 0) else 0 := by
      rw [Matrix.subsystemLift_apply]
      have hiff : (∀ k : Fin 2, k ≠ 0 → a k = b k) ↔ a 1 = b 1 :=
        ⟨fun h ↦ h 1 (by decide), fun h k hk ↦ by
          fin_cases k
          · exact absurd rfl hk
          · exact h⟩
      by_cases h : ∀ k : Fin 2, k ≠ 0 → a k = b k
      · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
      · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]
    let ρ₀ : Fin 2 → Fin 2 := fun k ↦ if k = 0 then σ 0 else 0
    have hL : (∑ ρ : Fin 2 → Fin 2,
        Matrix.subsystemLift (α := fun _ ↦ Fin 2) 0 Xmat τ ρ *
          ancInitBlockIsometry 1 1 ρ σ) =
        if τ 1 = 0 then Xmat (τ 0) (σ 0) else 0 := by
      rw [Finset.sum_eq_single ρ₀]
      · rw [hsub, hanc]
        have hcond : ρ₀ 0 = σ 0 ∧ ρ₀ 1 = 0 := ⟨rfl, rfl⟩
        rw [ite_eq_left hcond, mul_one]
        by_cases h1 : τ 1 = 0
        · have ht : τ 1 = ρ₀ 1 := h1
          rw [ite_eq_left ht, ite_eq_left h1]; rfl
        · have ht : τ 1 ≠ ρ₀ 1 := h1
          rw [ite_eq_right ht, ite_eq_right h1]
      · intro ρ _ hρ
        have hnot : ¬ (ρ 0 = σ 0 ∧ ρ 1 = 0) := fun ⟨h0, h1⟩ ↦
          hρ (funext fun k ↦ by fin_cases k <;> simp [ρ₀, h0, h1])
        rw [hanc, ite_eq_right hnot, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hR : (∑ α : Fin 1 → Fin 2, ancInitBlockIsometry 1 1 τ α * U α σ) =
        if τ 1 = 0 then Xmat (τ 0) (σ 0) else 0 := by
      let α₀ : Fin 1 → Fin 2 := fun _ ↦ τ 0
      rw [Finset.sum_eq_single α₀]
      · rw [hanc]
        have hcond : (τ 0 = α₀ 0 ∧ τ 1 = 0) ↔ τ 1 = 0 := ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨rfl, h⟩⟩
        by_cases h1 : τ 1 = 0
        · rw [ite_eq_left (hcond.mpr h1), one_mul, ite_eq_left h1]; rfl
        · rw [ite_eq_right (mt hcond.mp h1), zero_mul, ite_eq_right h1]
      · intro α _ hα
        have hnot : ¬ (τ 0 = α 0 ∧ τ 1 = 0) := fun ⟨h0, _⟩ ↦
          hα (funext fun j ↦ by rw [Fin.eq_zero j]; exact h0.symm)
        rw [hanc, ite_eq_right hnot, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    exact hL.trans hR.symm
  refine ⟨by simp [c], isQubitCircuit_withCleanAncillas 1 1 [g],
    c.isQuantumChannel_evalChannel, ?_⟩
  rw [evalChannel_withCleanAncillas hclean]
  intro heq
  let e1 : Fin 1 → Fin 2 := fun _ ↦ 1
  have h01 := congrFun (congrFun heq e1) e1
  simp only [Matrix.unitaryChannel_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, U,
    Matrix.submatrix_apply, ket0proj, Matrix.of_apply] at h01
  let e0 : Fin 1 → Fin 2 := fun _ ↦ 0
  have hsum : (∑ x : Fin 1 → Fin 2, (∑ y : Fin 1 → Fin 2,
      Xmat (e1 0) (y 0) * (if y 0 = 0 ∧ x 0 = 0 then (1 : ℂ) else 0)) *
        star (Xmat (e1 0) (x 0))) = 1 := by
    rw [Finset.sum_eq_single e0]
    · rw [Finset.sum_eq_single e0]
      · simp [e0, e1, Xmat]
      · intro y _ hy
        have hy0 : y 0 ≠ 0 := fun hy0 ↦ hy (funext fun j ↦ by rw [Fin.eq_zero j]; exact hy0)
        simp [hy0]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro x _ hx
      have hx0 : x 0 ≠ 0 := fun hx0 ↦ hx (funext fun j ↦ by rw [Fin.eq_zero j]; exact hx0)
      simp [hx0]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum] at h01
  norm_num [e1] at h01

end ChannelCircuitCore

end QuantumInformation
