module

public import CslibFrontier.Computability.Circuit.Quantum.PhaseCode
public import PaperLib.Computability.Quantum.SU2Synthesis
public import PaperLib.Computability.Quantum.TensorLocality

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic
import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup

/-!
# Sleator–Weinfurter Toffoli Decomposition and Two-Qubit Elementary Gates

This module establishes two foundational two-qubit building blocks on `Cslib.Quantum.Qubits n`
under standard Lean axioms:

1. **Sleator–Weinfurter Five-Gate Two-Local Toffoli Decomposition**: the three-qubit Toffoli gate
   `toffoliThreeOp` factors into five lifted two-qubit unitaries (`Λ(V)`, `CNOT`, `Λ(V†)`, `CNOT`,
   `Λ(V)` with `V = ((1 + i) / 2) I + ((1 - i) / 2) X`).
2. **Seven-Element Two-Qubit Elementary Gate Alphabet**: `TwoQubitElemGate` realizes
   `{I, CS, CS⁻¹, (H ⊗ H) CS (H ⊗ H), (H ⊗ H) CS⁻¹ (H ⊗ H), Z ⊗ I, I ⊗ Z}` on `Qubits 2` via
   well-formed `PhaseGateCode`s and embeds `PaperLib.Quantum.evalSU2Word` isometrically on the
   two-dimensional subspace `span{twoQubitBasisE 0, twoQubitBasisE 1}` while fixing its orthogonal
   complement `span{twoQubitBasisE 2, twoQubitBasisE 3}`.

## Main definitions

* `PaperLib.Quantum.ctrlSqrtNotOp`, `PaperLib.Quantum.ctrlSqrtNotAdjOp`,
  `PaperLib.Quantum.cnotTwoOp`, `PaperLib.Quantum.toffoliThreeOp`, `PaperLib.Quantum.wirePair3`:
  controlled-`√X`, controlled-`√X†`, `CNOT`, three-qubit Toffoli, and two-wire embeddings.
* `PaperLib.Quantum.TwoQubitElemGate`, `PaperLib.Quantum.elemGatesToPhaseCodes`,
  `PaperLib.Quantum.evalTwoQubitElemGates`: seven-element two-qubit gate alphabet and evaluation.
* `PaperLib.Quantum.twoQubitBasisE`, `PaperLib.Quantum.matTwoQubitE`,
  `PaperLib.Quantum.embedTwoQubitV2`, `PaperLib.Quantum.su2WordToElemGates`: orthonormal basis
  `{e'₀, e'₁, e'₂, e'₃}`, matrix representation, `SU(2)` subspace embedding, and word compiler.

## Main results

* `PaperLib.Quantum.toffoliThreeOp_eq_five_twoLocal`: exact five-gate two-local factorization of
  `toffoliThreeOp` on `Qubits 3`.
* `PaperLib.Quantum.opNorm_embedTwoQubitV2_sub_le`: operator-norm distance bound
  `opNorm (embedTwoQubitV2 u - embedTwoQubitV2 v) ≤ u.qdist v`.
* `PaperLib.Quantum.evalTwoQubitElemGates_su2Word`: `su2WordToElemGates w` evaluates to
  `embedTwoQubitV2 (evalSU2Word w)`.

## References

* A. Barenco, C. H. Bennett, R. Cleve, D. P. DiVincenzo, N. Margolus, P. Shor, T. Sleator,
  J. A. Smolin, and H. Weinfurter, *Elementary gates for quantum computation*, Physical Review A
  52(5) (1995), 3457–3467, doi:10.1103/PhysRevA.52.3457.
* A. Yu. Kitaev, *Quantum computations: algorithms and error correction*, Russian Mathematical
  Surveys 52(6) (1997), 1191–1249, doi:10.1070/RM1997v052n06ABEH002155.
-/

public section

open Cslib.Quantum
open PaperLib.QuantumInformation
open QuantumInformation (bitFlip bitFlip_eval bitFlip_same bitFlip_ne bitFlip_bitFlip)
open scoped InnerProductSpace

namespace PaperLib.Quantum

private lemma inner_ket_left_cslib {k : ℕ} (x : Fin k → Bool) (v : Qubits k) :
    ⟪ket x, v⟫_ℂ = v.ofLp x := QuantumInformation.inner_ket_left x v
private lemma inner_ket_ket_cslib {k : ℕ} (x y : Fin k → Bool) :
    ⟪ket x, ket y⟫_ℂ = if x = y then 1 else 0 := QuantumInformation.inner_ket_ket x y
private lemma liftLocalOp_ket_cslib {n k : ℕ} (ι : Fin k ↪ Fin n)
    (L : Qubits k →ₗ[ℂ] Qubits k) (z : Fin n → Bool) : liftLocalOp ι L (ket z) =
      ∑ y : Fin k → Bool, ⟪ket y, L (ket (z ∘ ι))⟫_ℂ • ket (patchBits ι z y) :=
  liftLocalOp_ket ι L z

private lemma ket_sum_repr_local {k : ℕ} (v : Qubits k) :
    ∑ y : Fin k → Bool, ⟪ket y, v⟫_ℂ • ket y = v := by
  simp only [inner_ket_left_cslib, sum_smul_ket]

/-! ### Section 1: Sleator–Weinfurter Five-Gate Two-Local Toffoli Decomposition -/

/-- Controlled-`√X` operator `Λ(V)` on `Qubits 2` (control wire `0`, target wire `1`), where
`V = ((1 + i) / 2) I + ((1 - i) / 2) X`. -/
noncomputable def ctrlSqrtNotOp : Qubits 2 →ₗ[ℂ] Qubits 2 where
  toFun ψ := WithLp.toLp 2 fun x ↦
    if x 0 then
      ((1 + Complex.I) / 2) * ψ.ofLp x + ((1 - Complex.I) / 2) * ψ.ofLp (bitFlip 1 x)
    else
      ψ.ofLp x
  map_add' ψ φ := by
    ext x; simp only [WithLp.ofLp_add, Pi.add_apply]; split_ifs <;> ring
  map_smul' c ψ := by
    ext x; simp only [WithLp.ofLp_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> ring

/-- Controlled-`√X†` operator `Λ(V†)` on `Qubits 2` (control wire `0`, target wire `1`), where
`V† = ((1 - i) / 2) I + ((1 + i) / 2) X`. -/
noncomputable def ctrlSqrtNotAdjOp : Qubits 2 →ₗ[ℂ] Qubits 2 where
  toFun ψ := WithLp.toLp 2 fun x ↦
    if x 0 then
      ((1 - Complex.I) / 2) * ψ.ofLp x + ((1 + Complex.I) / 2) * ψ.ofLp (bitFlip 1 x)
    else
      ψ.ofLp x
  map_add' ψ φ := by
    ext x; simp only [WithLp.ofLp_add, Pi.add_apply]; split_ifs <;> ring
  map_smul' c ψ := by
    ext x; simp only [WithLp.ofLp_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> ring

/-- Two-qubit `CNOT(0 → 1)` operator on `Qubits 2` (control wire `0`, target wire `1`). -/
noncomputable def cnotTwoOp : Qubits 2 →ₗ[ℂ] Qubits 2 where
  toFun ψ := WithLp.toLp 2 fun x ↦ if x 0 then ψ.ofLp (bitFlip 1 x) else ψ.ofLp x
  map_add' ψ φ := by
    ext x; simp only [WithLp.ofLp_add, Pi.add_apply]; split_ifs <;> ring
  map_smul' c ψ := by
    ext x; simp only [WithLp.ofLp_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> ring

/-- Three-qubit Toffoli operator on `Qubits 3` (control wires `0, 1`, target wire `2`). -/
noncomputable def toffoliThreeOp : Qubits 3 →ₗ[ℂ] Qubits 3 where
  toFun ψ := WithLp.toLp 2 fun x ↦ if x 0 && x 1 then ψ.ofLp (bitFlip 2 x) else ψ.ofLp x
  map_add' ψ φ := by
    ext x; simp only [WithLp.ofLp_add, Pi.add_apply]; split_ifs <;> ring
  map_smul' c ψ := by
    ext x; simp only [WithLp.ofLp_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> ring

/-- Action of `ctrlSqrtNotOp` on a computational basis ket `|z⟩`. -/
theorem ctrlSqrtNotOp_ket (z : Fin 2 → Bool) :
    ctrlSqrtNotOp (ket z) =
      if z 0 then
        ((1 + Complex.I) / 2) • ket z + ((1 - Complex.I) / 2) • ket (bitFlip 1 z)
      else ket z := by
  ext x
  have hb0 : ∀ y : Fin 2 → Bool, (bitFlip 1 y) 0 = y 0 := fun y ↦
    bitFlip_ne y (by decide)
  have hinv : ∀ y : Fin 2 → Bool, (bitFlip 1 y = z) ↔ (y = bitFlip 1 z) := fun y ↦
    ⟨fun h ↦ by rw [← h, bitFlip_bitFlip], fun h ↦ by rw [h, bitFlip_bitFlip]⟩
  by_cases hz0 : z 0
  · by_cases hx0 : x 0
    · simp [ctrlSqrtNotOp, hz0, hx0, ket_apply, hinv x]
    · have hne1 : x ≠ z := fun h ↦ hx0 (h ▸ hz0)
      have hne2 : x ≠ bitFlip 1 z := fun h ↦ hx0 (by rw [h, hb0]; exact hz0)
      simp [ctrlSqrtNotOp, hz0, hx0, ket_apply, hne1, hne2]
  · by_cases hx0 : x 0
    · have hne1 : x ≠ z := fun h ↦ hz0 (h ▸ hx0)
      have hne2 : bitFlip 1 x ≠ z := fun h ↦ hz0 (by rw [← h, hb0]; exact hx0)
      simp [ctrlSqrtNotOp, hz0, hx0, ket_apply, hne1, hne2]
    · simp [ctrlSqrtNotOp, hz0, hx0, ket_apply]

/-- Action of `ctrlSqrtNotAdjOp` on a computational basis ket `|z⟩`. -/
theorem ctrlSqrtNotAdjOp_ket (z : Fin 2 → Bool) :
    ctrlSqrtNotAdjOp (ket z) =
      if z 0 then
        ((1 - Complex.I) / 2) • ket z + ((1 + Complex.I) / 2) • ket (bitFlip 1 z)
      else ket z := by
  ext x
  have hb0 : ∀ y : Fin 2 → Bool, (bitFlip 1 y) 0 = y 0 := fun y ↦
    bitFlip_ne y (by decide)
  have hinv : ∀ y : Fin 2 → Bool, (bitFlip 1 y = z) ↔ (y = bitFlip 1 z) := fun y ↦
    ⟨fun h ↦ by rw [← h, bitFlip_bitFlip], fun h ↦ by rw [h, bitFlip_bitFlip]⟩
  by_cases hz0 : z 0
  · by_cases hx0 : x 0
    · simp [ctrlSqrtNotAdjOp, hz0, hx0, ket_apply, hinv x]
    · have hne1 : x ≠ z := fun h ↦ hx0 (h ▸ hz0)
      have hne2 : x ≠ bitFlip 1 z := fun h ↦ hx0 (by rw [h, hb0]; exact hz0)
      simp [ctrlSqrtNotAdjOp, hz0, hx0, ket_apply, hne1, hne2]
  · by_cases hx0 : x 0
    · have hne1 : x ≠ z := fun h ↦ hz0 (h ▸ hx0)
      have hne2 : bitFlip 1 x ≠ z := fun h ↦ hz0 (by rw [← h, hb0]; exact hx0)
      simp [ctrlSqrtNotAdjOp, hz0, hx0, ket_apply, hne1, hne2]
    · simp [ctrlSqrtNotAdjOp, hz0, hx0, ket_apply]

/-- Action of `cnotTwoOp` on a computational basis ket `|z⟩`. -/
theorem cnotTwoOp_ket (z : Fin 2 → Bool) :
    cnotTwoOp (ket z) = ket (if z 0 then bitFlip 1 z else z) := by
  ext x
  have hb0 : ∀ y : Fin 2 → Bool, (bitFlip 1 y) 0 = y 0 := fun y ↦
    bitFlip_ne y (by decide)
  have hinv : ∀ y : Fin 2 → Bool, (bitFlip 1 y = z) ↔ (y = bitFlip 1 z) := fun y ↦
    ⟨fun h ↦ by rw [← h, bitFlip_bitFlip], fun h ↦ by rw [h, bitFlip_bitFlip]⟩
  by_cases hz0 : z 0 <;> by_cases hx0 : x 0
  · simp [cnotTwoOp, hz0, hx0, ket_apply, hinv x]
  · have hne : x ≠ bitFlip 1 z := fun h ↦ hx0 (by rw [h, hb0]; exact hz0)
    have hne' : x ≠ z := fun h ↦ hx0 (h ▸ hz0)
    simp [cnotTwoOp, hz0, hx0, ket_apply, hne, hne']
  · have hne : bitFlip 1 x ≠ z := fun h ↦ hz0 (by rw [← h, hb0]; exact hx0)
    have hne' : x ≠ z := fun h ↦ hz0 (h ▸ hx0)
    simp [cnotTwoOp, hz0, hx0, ket_apply, hne, hne']
  · simp [cnotTwoOp, hz0, hx0, ket_apply]

/-- Action of `toffoliThreeOp` on a computational basis ket `|z⟩`. -/
theorem toffoliThreeOp_ket (z : Fin 3 → Bool) :
    toffoliThreeOp (ket z) = ket (if z 0 && z 1 then bitFlip 2 z else z) := by
  ext x
  have hb01 : ∀ y : Fin 3 → Bool, ((bitFlip 2 y) 0 && (bitFlip 2 y) 1) = (y 0 && y 1) :=
    fun y ↦ by rw [bitFlip_ne y (by decide), bitFlip_ne y (by decide)]
  have hinv : ∀ y : Fin 3 → Bool, (bitFlip 2 y = z) ↔ (y = bitFlip 2 z) := fun y ↦
    ⟨fun h ↦ by rw [← h, bitFlip_bitFlip], fun h ↦ by rw [h, bitFlip_bitFlip]⟩
  dsimp only [toffoliThreeOp, LinearMap.coe_mk, AddHom.coe_mk]
  rw [WithLp.ofLp_toLp]
  cases hz : z 0 && z 1 <;> cases hx : x 0 && x 1
  · simp [ket_apply]
  · have hne : bitFlip 2 x ≠ z := fun h ↦ by rw [← h, hb01, hx] at hz; cases hz
    have hne' : x ≠ z := fun h ↦ by rw [← h, hx] at hz; cases hz
    simp [ket_apply, hne, hne']
  · have hne : x ≠ bitFlip 2 z := fun h ↦ by rw [h, hb01, hz] at hx; cases hx
    have hne' : x ≠ z := fun h ↦ by rw [h, hz] at hx; cases hx
    simp [ket_apply, hne, hne']
  · simp [ket_apply, hinv x]

/-- `ctrlSqrtNotOp` is unitary. -/
theorem isUnitaryOp_ctrlSqrtNotOp : IsUnitaryOp ctrlSqrtNotOp := by
  have hadj : ∀ ψ φ : Qubits 2, ⟪ctrlSqrtNotOp ψ, φ⟫_ℂ = ⟪ψ, ctrlSqrtNotAdjOp φ⟫_ℂ := by
    intro ψ φ
    rw [PiLp.inner_apply, PiLp.inner_apply]
    simp only [ctrlSqrtNotOp, ctrlSqrtNotAdjOp, LinearMap.coe_mk, AddHom.coe_mk,
      WithLp.ofLp_toLp, RCLike.inner_apply, ← RCLike.star_def]
    have hb0 : ∀ x : Fin 2 → Bool, (bitFlip 1 x) 0 = x 0 := fun x ↦
      bitFlip_ne x (by decide)
    have hsplit : ∑ x : Fin 2 → Bool,
          φ.ofLp x * star (if x 0 then ((1 + Complex.I) / 2) * ψ.ofLp x +
              ((1 - Complex.I) / 2) * ψ.ofLp (bitFlip 1 x) else ψ.ofLp x) =
        (∑ x : Fin 2 → Bool,
          (if x 0 then ((1 - Complex.I) / 2) * star (ψ.ofLp x) * φ.ofLp x else
            star (ψ.ofLp x) * φ.ofLp x)) +
        ∑ x : Fin 2 → Bool,
          (if x 0 then ((1 + Complex.I) / 2) * star (ψ.ofLp (bitFlip 1 x)) * φ.ofLp x else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx0 : x 0 <;> simp [hx0] <;> ring
    rw [hsplit]
    have hflip_sum : (∑ x : Fin 2 → Bool,
          if x 0 then ((1 + Complex.I) / 2) * star (ψ.ofLp (bitFlip 1 x)) * φ.ofLp x else 0) =
        ∑ x : Fin 2 → Bool,
          if x 0 then ((1 + Complex.I) / 2) * star (ψ.ofLp x) * φ.ofLp (bitFlip 1 x) else 0 := by
      let σ : (Fin 2 → Bool) ≃ (Fin 2 → Bool) :=
        Equiv.ofBijective (bitFlip (1 : Fin 2)) (Function.Involutive.bijective (bitFlip_bitFlip 1))
      refine (Equiv.sum_comp σ _).symm.trans ?_
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      change (if (bitFlip 1 x) 0 then ((1 + Complex.I) / 2) *
          star (ψ.ofLp (bitFlip 1 (bitFlip 1 x))) * φ.ofLp (bitFlip 1 x) else 0) = _
      simp [hb0 x, bitFlip_bitFlip]
    rw [hflip_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx0 : x 0 <;> simp [hx0] <;> ring
  have hcomp : ctrlSqrtNotAdjOp ∘ₗ ctrlSqrtNotOp = LinearMap.id := by
    ext ψ x
    simp only [LinearMap.comp_apply, LinearMap.id_apply, ctrlSqrtNotAdjOp, ctrlSqrtNotOp,
      LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
    have hb0 : (bitFlip 1 x) 0 = x 0 := bitFlip_ne x (by decide)
    by_cases hx0 : x 0
    · simp only [hx0, hb0, ↓reduceIte, bitFlip_bitFlip]
      ring_nf; simp [Complex.I_sq]; ring
    · simp [hx0]
  intro ψ φ
  rw [hadj, ← LinearMap.comp_apply, hcomp, LinearMap.id_apply]

/-- `ctrlSqrtNotAdjOp` is unitary. -/
theorem isUnitaryOp_ctrlSqrtNotAdjOp : IsUnitaryOp ctrlSqrtNotAdjOp := by
  have hcomp : ctrlSqrtNotOp ∘ₗ ctrlSqrtNotAdjOp = LinearMap.id := by
    ext ψ x
    simp only [LinearMap.comp_apply, LinearMap.id_apply, ctrlSqrtNotAdjOp, ctrlSqrtNotOp,
      LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
    have hb0 : (bitFlip 1 x) 0 = x 0 := bitFlip_ne x (by decide)
    by_cases hx0 : x 0
    · simp only [hx0, hb0, ↓reduceIte, bitFlip_bitFlip]
      ring_nf; simp [Complex.I_sq]; ring
    · simp [hx0]
  intro ψ φ
  calc ⟪ctrlSqrtNotAdjOp ψ, ctrlSqrtNotAdjOp φ⟫_ℂ
      = ⟪ctrlSqrtNotOp (ctrlSqrtNotAdjOp ψ), ctrlSqrtNotOp (ctrlSqrtNotAdjOp φ)⟫_ℂ :=
          (isUnitaryOp_ctrlSqrtNotOp _ _).symm
    _ = ⟪(ctrlSqrtNotOp ∘ₗ ctrlSqrtNotAdjOp) ψ, (ctrlSqrtNotOp ∘ₗ ctrlSqrtNotAdjOp) φ⟫_ℂ := rfl
    _ = ⟪ψ, φ⟫_ℂ := by rw [hcomp]; rfl

/-- `cnotTwoOp` is unitary. -/
theorem isUnitaryOp_cnotTwoOp : IsUnitaryOp cnotTwoOp := by
  intro ψ φ
  rw [PiLp.inner_apply, PiLp.inner_apply]
  let σ : (Fin 2 → Bool) ≃ (Fin 2 → Bool) :=
    Equiv.ofBijective (fun x : Fin 2 → Bool ↦ if x 0 then bitFlip 1 x else x)
      (Function.Involutive.bijective fun x ↦ by
        have hb0 : (bitFlip 1 x) 0 = x 0 := bitFlip_ne x (by decide)
        by_cases hx : x 0 <;> simp [hx, hb0, bitFlip_bitFlip])
  refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans (Equiv.sum_comp σ fun x ↦ ⟪ψ.ofLp x, φ.ofLp x⟫_ℂ)
  dsimp only [cnotTwoOp, LinearMap.coe_mk, AddHom.coe_mk, σ]
  rw [WithLp.ofLp_toLp, WithLp.ofLp_toLp, Equiv.ofBijective_apply]
  by_cases hx : x 0 <;> simp [hx]

/-- `toffoliThreeOp` is unitary. -/
theorem isUnitaryOp_toffoliThreeOp : IsUnitaryOp toffoliThreeOp := by
  intro ψ φ
  rw [PiLp.inner_apply, PiLp.inner_apply]
  let σ : (Fin 3 → Bool) ≃ (Fin 3 → Bool) :=
    Equiv.ofBijective (fun x : Fin 3 → Bool ↦ if x 0 && x 1 then bitFlip 2 x else x)
      (Function.Involutive.bijective fun x ↦ by
        have hb01 : ((bitFlip 2 x) 0 && (bitFlip 2 x) 1) = (x 0 && x 1) := by
          rw [bitFlip_ne x (by decide), bitFlip_ne x (by decide)]
        by_cases hx : (x 0 && x 1) = true <;> simp [hx, hb01, bitFlip_bitFlip])
  refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans (Equiv.sum_comp σ fun x ↦ ⟪ψ.ofLp x, φ.ofLp x⟫_ℂ)
  dsimp only [toffoliThreeOp, LinearMap.coe_mk, AddHom.coe_mk, σ]
  rw [WithLp.ofLp_toLp, WithLp.ofLp_toLp, Equiv.ofBijective_apply]
  by_cases hx : (x 0 && x 1) = true <;> simp [hx]

/-- Two-wire embedding `(i, j) : Fin 2 ↪ Fin 3` for `i ≠ j`. -/
@[expose]
def wirePair3 (i j : Fin 3) (hij : i ≠ j) : Fin 2 ↪ Fin 3 where
  toFun := ![i, j]
  inj' a b h := by
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd (by simpa using h) hij
    · exact absurd (by simpa using h.symm) hij
    · rfl

/-- **Sleator–Weinfurter Five-Gate Two-Local Toffoli Decomposition**: `toffoliThreeOp` on
`Qubits 3` factors into five lifted two-qubit unitaries (`Λ₁(V)₂`, `CNOT(0→1)`, `Λ₁(V†)₂`,
`CNOT(0→1)`, `Λ₀(V)₂`). -/
theorem toffoliThreeOp_eq_five_twoLocal :
    toffoliThreeOp =
      liftLocalOp (wirePair3 0 2 (by decide)) ctrlSqrtNotOp ∘ₗ
      liftLocalOp (wirePair3 0 1 (by decide)) cnotTwoOp ∘ₗ
      liftLocalOp (wirePair3 1 2 (by decide)) ctrlSqrtNotAdjOp ∘ₗ
      liftLocalOp (wirePair3 0 1 (by decide)) cnotTwoOp ∘ₗ
      liftLocalOp (wirePair3 1 2 (by decide)) ctrlSqrtNotOp := by
  have hsq_diag : ((1 + Complex.I) / 2) * ((1 + Complex.I) / 2) +
      ((1 - Complex.I) / 2) * ((1 - Complex.I) / 2) = 0 := by
    ring_nf; simp [Complex.I_sq]
  have hsq_off : ((1 - Complex.I) / 2) * ((1 + Complex.I) / 2) +
      ((1 + Complex.I) / 2) * ((1 - Complex.I) / 2) = 1 := by
    ring_nf; simp [Complex.I_sq]; norm_num
  suffices hket : ∀ z : Fin 3 → Bool,
      toffoliThreeOp (ket z) =
        (liftLocalOp (wirePair3 0 2 (by decide)) ctrlSqrtNotOp ∘ₗ
        liftLocalOp (wirePair3 0 1 (by decide)) cnotTwoOp ∘ₗ
        liftLocalOp (wirePair3 1 2 (by decide)) ctrlSqrtNotAdjOp ∘ₗ
        liftLocalOp (wirePair3 0 1 (by decide)) cnotTwoOp ∘ₗ
        liftLocalOp (wirePair3 1 2 (by decide)) ctrlSqrtNotOp) (ket z) by
    ext ψ x
    conv_lhs => rw [← ket_sum_repr_local ψ]
    conv_rhs => rw [← ket_sum_repr_local ψ]
    simp only [map_sum, map_smul, hket]
  intro z
  have hpatch12 : ∀ w : Fin 3 → Bool,
      patchBits (wirePair3 1 2 (by decide)) w (bitFlip 1 (w ∘ wirePair3 1 2 (by decide))) =
        bitFlip 2 w := fun w ↦ by
    ext r; fin_cases r
    · rw [patchBits_apply_of_notMem_range _ _ _
        (by rintro ⟨i, hi⟩; fin_cases i <;> revert hi <;> decide), bitFlip_ne w (by decide)]
    · change patchBits (wirePair3 1 2 (by decide)) w (bitFlip 1 (w ∘ wirePair3 1 2 (by decide)))
        (wirePair3 1 2 (by decide) 0) = (bitFlip 2 w) 1
      rw [patchBits_apply_emb, bitFlip_ne _ (by decide), Function.comp_apply,
        bitFlip_ne w (by decide)]
      rfl
    · change patchBits (wirePair3 1 2 (by decide)) w (bitFlip 1 (w ∘ wirePair3 1 2 (by decide)))
        (wirePair3 1 2 (by decide) 1) = (bitFlip 2 w) 2
      rw [patchBits_apply_emb, bitFlip_same, Function.comp_apply, bitFlip_same]
      rfl
  have hpatch02 : ∀ w : Fin 3 → Bool,
      patchBits (wirePair3 0 2 (by decide)) w (bitFlip 1 (w ∘ wirePair3 0 2 (by decide))) =
        bitFlip 2 w := fun w ↦ by
    ext r; fin_cases r
    · change patchBits (wirePair3 0 2 (by decide)) w (bitFlip 1 (w ∘ wirePair3 0 2 (by decide)))
        (wirePair3 0 2 (by decide) 0) = (bitFlip 2 w) 0
      rw [patchBits_apply_emb, bitFlip_ne _ (by decide), Function.comp_apply,
        bitFlip_ne w (by decide)]
      rfl
    · rw [patchBits_apply_of_notMem_range _ _ _
        (by rintro ⟨i, hi⟩; fin_cases i <;> revert hi <;> decide), bitFlip_ne w (by decide)]
    · change patchBits (wirePair3 0 2 (by decide)) w (bitFlip 1 (w ∘ wirePair3 0 2 (by decide)))
        (wirePair3 0 2 (by decide) 1) = (bitFlip 2 w) 2
      rw [patchBits_apply_emb, bitFlip_same, Function.comp_apply, bitFlip_same]
      rfl
  have hpatch01 : ∀ w : Fin 3 → Bool,
      patchBits (wirePair3 0 1 (by decide)) w (bitFlip 1 (w ∘ wirePair3 0 1 (by decide))) =
        bitFlip 1 w := fun w ↦ by
    ext r; fin_cases r
    · change patchBits (wirePair3 0 1 (by decide)) w (bitFlip 1 (w ∘ wirePair3 0 1 (by decide)))
        (wirePair3 0 1 (by decide) 0) = (bitFlip 1 w) 0
      rw [patchBits_apply_emb, bitFlip_ne _ (by decide), Function.comp_apply,
        bitFlip_ne w (by decide)]
      rfl
    · change patchBits (wirePair3 0 1 (by decide)) w (bitFlip 1 (w ∘ wirePair3 0 1 (by decide)))
        (wirePair3 0 1 (by decide) 1) = (bitFlip 1 w) 1
      rw [patchBits_apply_emb, bitFlip_same, Function.comp_apply, bitFlip_same]
      rfl
    · rw [patchBits_apply_of_notMem_range _ _ _
        (by rintro ⟨i, hi⟩; fin_cases i <;> revert hi <;> decide), bitFlip_ne w (by decide)]
  have hV12 : ∀ w : Fin 3 → Bool,
      liftLocalOp (wirePair3 1 2 (by decide)) ctrlSqrtNotOp (ket w) =
        if w 1 then ((1 + Complex.I) / 2) • ket w + ((1 - Complex.I) / 2) • ket (bitFlip 2 w)
        else ket w := fun w ↦ by
    rw [liftLocalOp_ket_cslib, ctrlSqrtNotOp_ket]
    have hw0 : (w ∘ wirePair3 1 2 (by decide)) 0 = w 1 := rfl
    rw [hw0]
    by_cases h1 : w 1
    · simp [h1, inner_add_right, inner_smul_right, inner_ket_ket_cslib, add_smul,
        Finset.sum_add_distrib, ite_smul, zero_smul, patchBits_self, hpatch12]
    · simp [h1, inner_ket_ket_cslib, ite_smul, zero_smul, patchBits_self]
  have hVadj12 : ∀ w : Fin 3 → Bool,
      liftLocalOp (wirePair3 1 2 (by decide)) ctrlSqrtNotAdjOp (ket w) =
        if w 1 then ((1 - Complex.I) / 2) • ket w + ((1 + Complex.I) / 2) • ket (bitFlip 2 w)
        else ket w := fun w ↦ by
    rw [liftLocalOp_ket_cslib, ctrlSqrtNotAdjOp_ket]
    have hw0 : (w ∘ wirePair3 1 2 (by decide)) 0 = w 1 := rfl
    rw [hw0]
    by_cases h1 : w 1
    · simp [h1, inner_add_right, inner_smul_right, inner_ket_ket_cslib, add_smul,
        Finset.sum_add_distrib, ite_smul, zero_smul, patchBits_self, hpatch12]
    · simp [h1, inner_ket_ket_cslib, ite_smul, zero_smul, patchBits_self]
  have hV02 : ∀ w : Fin 3 → Bool,
      liftLocalOp (wirePair3 0 2 (by decide)) ctrlSqrtNotOp (ket w) =
        if w 0 then ((1 + Complex.I) / 2) • ket w + ((1 - Complex.I) / 2) • ket (bitFlip 2 w)
        else ket w := fun w ↦ by
    rw [liftLocalOp_ket_cslib, ctrlSqrtNotOp_ket]
    have hw0 : (w ∘ wirePair3 0 2 (by decide)) 0 = w 0 := rfl
    rw [hw0]
    by_cases h0 : w 0
    · simp [h0, inner_add_right, inner_smul_right, inner_ket_ket_cslib, add_smul,
        Finset.sum_add_distrib, ite_smul, zero_smul, patchBits_self, hpatch02]
    · simp [h0, inner_ket_ket_cslib, ite_smul, zero_smul, patchBits_self]
  have hCX01 : ∀ w : Fin 3 → Bool,
      liftLocalOp (wirePair3 0 1 (by decide)) cnotTwoOp (ket w) =
        ket (if w 0 then bitFlip 1 w else w) := fun w ↦ by
    rw [liftLocalOp_ket_cslib, cnotTwoOp_ket]
    have hw0 : (w ∘ wirePair3 0 1 (by decide)) 0 = w 0 := rfl
    rw [hw0]
    by_cases h0 : w 0 <;> simp [h0, inner_ket_ket_cslib, patchBits_self, hpatch01]
  rw [toffoliThreeOp_ket]
  simp only [LinearMap.comp_apply]
  have hb2_0 : ∀ w : Fin 3 → Bool, (bitFlip 2 w) 0 = w 0 := fun w ↦ bitFlip_ne w (by decide)
  have hb2_1 : ∀ w : Fin 3 → Bool, (bitFlip 2 w) 1 = w 1 := fun w ↦ bitFlip_ne w (by decide)
  have hb1_0 : ∀ w : Fin 3 → Bool, (bitFlip 1 w) 0 = w 0 := fun w ↦ bitFlip_ne w (by decide)
  have hb12_comm : ∀ w : Fin 3 → Bool, bitFlip 1 (bitFlip 2 w) = bitFlip 2 (bitFlip 1 w) :=
    fun w ↦ by
      ext r; fin_cases r
      · simp [bitFlip_ne _ (by decide : (0 : Fin 3) ≠ 1),
          bitFlip_ne _ (by decide : (0 : Fin 3) ≠ 2)]
      · simp [bitFlip_same, bitFlip_ne _ (by decide : (1 : Fin 3) ≠ 2)]
      · simp [bitFlip_same, bitFlip_ne _ (by decide : (2 : Fin 3) ≠ 1)]
  by_cases hz0 : z 0 <;> by_cases hz1 : z 1
  · have hnb1 : (bitFlip 1 z) 1 = false := by simp [bitFlip_same, hz1]
    simp only [hz0, hz1, Bool.and_self, ↓reduceIte, hV12, map_add, map_smul, hCX01, hb2_0,
      hVadj12, hb12_comm, hb2_1, hnb1, Bool.false_eq_true, hb1_0, bitFlip_bitFlip, hV02]
    symm
    calc ((1 + Complex.I) / 2) • (((1 + Complex.I) / 2) • ket z +
            ((1 - Complex.I) / 2) • ket (bitFlip 2 z)) +
          ((1 - Complex.I) / 2) • (((1 + Complex.I) / 2) • ket (bitFlip 2 z) +
            ((1 - Complex.I) / 2) • ket z)
        = (((1 + Complex.I) / 2) * ((1 + Complex.I) / 2) +
            ((1 - Complex.I) / 2) * ((1 - Complex.I) / 2)) • ket z +
          (((1 - Complex.I) / 2) * ((1 + Complex.I) / 2) +
            ((1 + Complex.I) / 2) * ((1 - Complex.I) / 2)) • ket (bitFlip 2 z) := by module
      _ = ket (bitFlip 2 z) := by rw [hsq_diag, hsq_off, zero_smul, one_smul, zero_add]
  · have hnb1 : (bitFlip 1 z) 1 = true := by simp [bitFlip_same, hz1]
    simp only [hz0, hz1, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hV12, hCX01,
      hVadj12, hnb1, map_add, map_smul, hb2_0, hb1_0, hb12_comm, bitFlip_bitFlip, hV02]
    symm
    calc ((1 - Complex.I) / 2) • (((1 + Complex.I) / 2) • ket z +
            ((1 - Complex.I) / 2) • ket (bitFlip 2 z)) +
          ((1 + Complex.I) / 2) • (((1 + Complex.I) / 2) • ket (bitFlip 2 z) +
            ((1 - Complex.I) / 2) • ket z)
        = (((1 - Complex.I) / 2) * ((1 + Complex.I) / 2) +
            ((1 + Complex.I) / 2) * ((1 - Complex.I) / 2)) • ket z +
          (((1 + Complex.I) / 2) * ((1 + Complex.I) / 2) +
            ((1 - Complex.I) / 2) * ((1 - Complex.I) / 2)) • ket (bitFlip 2 z) := by module
      _ = ket z := by rw [hsq_off, hsq_diag, one_smul, zero_smul, add_zero]
  · simp only [hz0, hz1, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hV12, map_add, map_smul,
      hCX01, hb2_0, hVadj12, hb2_1, bitFlip_bitFlip, hV02]
    symm
    calc ((1 + Complex.I) / 2) • (((1 - Complex.I) / 2) • ket z +
            ((1 + Complex.I) / 2) • ket (bitFlip 2 z)) +
          ((1 - Complex.I) / 2) • (((1 - Complex.I) / 2) • ket (bitFlip 2 z) +
            ((1 + Complex.I) / 2) • ket z)
        = (((1 - Complex.I) / 2) * ((1 + Complex.I) / 2) +
            ((1 + Complex.I) / 2) * ((1 - Complex.I) / 2)) • ket z +
          (((1 + Complex.I) / 2) * ((1 + Complex.I) / 2) +
            ((1 - Complex.I) / 2) * ((1 - Complex.I) / 2)) • ket (bitFlip 2 z) := by module
      _ = ket z := by rw [hsq_off, hsq_diag, one_smul, zero_smul, add_zero]
  · simp [hz0, hz1, hV12, hCX01, hVadj12, hV02]

/-! ### Section 2: Seven-Element Two-Qubit Elementary Gate Alphabet -/

/-- Seven-element two-qubit elementary gate alphabet on `Qubits 2`:
`{I, CS, CS⁻¹, (H ⊗ H) CS (H ⊗ H), (H ⊗ H) CS⁻¹ (H ⊗ H), Z ⊗ I, I ⊗ Z}`. -/
inductive TwoQubitElemGate where
  /-- Identity gate (`[]`). -/
  | id
  /-- Controlled-phase `CS = diag(1, 1, 1, i)` on wires `(0, 1)`. -/
  | cs
  /-- Inverse controlled-phase `CS⁻¹ = diag(1, 1, 1, -i)` on wires `(0, 1)`. -/
  | csInv
  /-- Hadamard-conjugated controlled-phase `(H ⊗ H) CS (H ⊗ H)`. -/
  | hCsH
  /-- Hadamard-conjugated inverse controlled-phase `(H ⊗ H) CS⁻¹ (H ⊗ H)`. -/
  | hCsInvH
  /-- Pauli `Z ⊗ I = S₀²` on wire `0`. -/
  | z0
  /-- Pauli `I ⊗ Z = S₁²` on wire `1`. -/
  | z1
  deriving DecidableEq, Repr

namespace TwoQubitElemGate

/-- Concrete `PhaseGateCode` list on `Qubits 2` realizing each `TwoQubitElemGate` (length `≤ 5`). -/
@[expose]
def toPhaseCodes : TwoQubitElemGate → List PhaseGateCode
  | .id => []
  | .cs => [(true, false, 1, [0])]
  | .csInv => [(true, true, 1, [0])]
  | .hCsH => [(false, true, 0, []), (false, true, 1, []), (true, false, 1, [0]),
      (false, true, 0, []), (false, true, 1, [])]
  | .hCsInvH => [(false, true, 0, []), (false, true, 1, []), (true, true, 1, [0]),
      (false, true, 0, []), (false, true, 1, [])]
  | .z0 => [(true, false, 0, []), (true, false, 0, [])]
  | .z1 => [(true, false, 1, []), (true, false, 1, [])]

/-- `toPhaseCodes` for `.id`. -/
@[simp] theorem toPhaseCodes_id : TwoQubitElemGate.id.toPhaseCodes = [] := rfl
/-- `toPhaseCodes` for `.cs`. -/
@[simp] theorem toPhaseCodes_cs : TwoQubitElemGate.cs.toPhaseCodes = [(true, false, 1, [0])] := rfl
/-- `toPhaseCodes` for `.csInv`. -/
@[simp] theorem toPhaseCodes_csInv :
    TwoQubitElemGate.csInv.toPhaseCodes = [(true, true, 1, [0])] := rfl
/-- `toPhaseCodes` for `.hCsH`. -/
@[simp] theorem toPhaseCodes_hCsH : TwoQubitElemGate.hCsH.toPhaseCodes =
    [(false, true, 0, []), (false, true, 1, []), (true, false, 1, [0]),
      (false, true, 0, []), (false, true, 1, [])] := rfl
/-- `toPhaseCodes` for `.hCsInvH`. -/
@[simp] theorem toPhaseCodes_hCsInvH : TwoQubitElemGate.hCsInvH.toPhaseCodes =
    [(false, true, 0, []), (false, true, 1, []), (true, true, 1, [0]),
      (false, true, 0, []), (false, true, 1, [])] := rfl
/-- `toPhaseCodes` for `.z0`. -/
@[simp] theorem toPhaseCodes_z0 : TwoQubitElemGate.z0.toPhaseCodes =
    [(true, false, 0, []), (true, false, 0, [])] := rfl
/-- `toPhaseCodes` for `.z1`. -/
@[simp] theorem toPhaseCodes_z1 : TwoQubitElemGate.z1.toPhaseCodes =
    [(true, false, 1, []), (true, false, 1, [])] := rfl

/-- Every `TwoQubitElemGate` expands to at most `5` `PhaseGateCode`s. -/
theorem length_toPhaseCodes_le (g : TwoQubitElemGate) : g.toPhaseCodes.length ≤ 5 := by
  cases g <;> decide

/-- Every `PhaseGateCode` in `g.toPhaseCodes` is well-formed on `2` qubits. -/
theorem wellFormed_toPhaseCodes (g : TwoQubitElemGate) :
    ∀ c ∈ g.toPhaseCodes, c.WellFormed 2 := by
  cases g <;> decide

/-- Every `PhaseGateCode` in `g.toPhaseCodes` belongs to the six-element two-qubit basis code set.
-/
theorem mem_basis_toPhaseCodes (g : TwoQubitElemGate) :
    ∀ c ∈ g.toPhaseCodes, c ∈ ([((false, true, 0, []) : PhaseGateCode),
      (false, true, 1, []), (true, false, 0, []), (true, false, 1, []), (true, false, 1, [0]),
      (true, true, 1, [0])] : List PhaseGateCode) := by
  cases g <;> decide

/-- Exact linear operator on `Qubits 2` denoted by `g : TwoQubitElemGate`. -/
noncomputable def evalOp (g : TwoQubitElemGate) : Qubits 2 →ₗ[ℂ] Qubits 2 :=
  (Circuit.ofPhaseCodes 2 g.toPhaseCodes).eval.toLinearMap

/-- Circuit characterization of `g.evalOp`. -/
theorem evalOp_eq_ofPhaseCodes (g : TwoQubitElemGate) :
    g.evalOp = (Circuit.ofPhaseCodes 2 g.toPhaseCodes).eval.toLinearMap := by
  unfold evalOp
  rfl

/-- `TwoQubitElemGate.id.evalOp = LinearMap.id`. -/
@[simp]
theorem evalOp_id : TwoQubitElemGate.id.evalOp = LinearMap.id := by
  ext ψ x
  simp [evalOp, toPhaseCodes, Circuit.ofPhaseCodes]

/-- Every `g.evalOp` is unitary. -/
theorem isUnitaryOp_evalOp (g : TwoQubitElemGate) : IsUnitaryOp g.evalOp :=
  fun ψ φ ↦ (Circuit.ofPhaseCodes 2 g.toPhaseCodes).eval.inner_map_map ψ φ

end TwoQubitElemGate

/-- Concatenate `toPhaseCodes` across a list `gs : List TwoQubitElemGate`. -/
def elemGatesToPhaseCodes (gs : List TwoQubitElemGate) : List PhaseGateCode :=
  gs.flatMap TwoQubitElemGate.toPhaseCodes

/-- `elemGatesToPhaseCodes [] = []`. -/
@[simp]
theorem elemGatesToPhaseCodes_nil : elemGatesToPhaseCodes [] = [] := by
  unfold elemGatesToPhaseCodes
  rfl

/-- `elemGatesToPhaseCodes (g :: gs) = g.toPhaseCodes ++ elemGatesToPhaseCodes gs`. -/
@[simp]
theorem elemGatesToPhaseCodes_cons (g : TwoQubitElemGate) (gs : List TwoQubitElemGate) :
    elemGatesToPhaseCodes (g :: gs) = g.toPhaseCodes ++ elemGatesToPhaseCodes gs := by
  unfold elemGatesToPhaseCodes
  rfl

/-- Length bound `(elemGatesToPhaseCodes gs).length ≤ 5 * gs.length`. -/
theorem length_elemGatesToPhaseCodes_le (gs : List TwoQubitElemGate) :
    (elemGatesToPhaseCodes gs).length ≤ 5 * gs.length := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    simp only [elemGatesToPhaseCodes_cons, List.length_append, List.length_cons] at ih ⊢
    have hg := g.length_toPhaseCodes_le
    omega

/-- All codes in `elemGatesToPhaseCodes gs` are well-formed on `2` qubits. -/
theorem wellFormed_elemGatesToPhaseCodes (gs : List TwoQubitElemGate) :
    ∀ c ∈ elemGatesToPhaseCodes gs, c.WellFormed 2 := by
  intro c hc
  obtain ⟨g, _, hcg⟩ := List.mem_flatMap.mp hc
  exact g.wellFormed_toPhaseCodes c hcg

/-- Evaluate a list `gs : List TwoQubitElemGate` left-to-right on `Qubits 2`. -/
noncomputable def evalTwoQubitElemGates (gs : List TwoQubitElemGate) :
    Qubits 2 →ₗ[ℂ] Qubits 2 :=
  (Circuit.ofPhaseCodes 2 (elemGatesToPhaseCodes gs)).eval.toLinearMap

/-- Circuit characterization of `evalTwoQubitElemGates gs`. -/
theorem evalTwoQubitElemGates_eq_ofPhaseCodes (gs : List TwoQubitElemGate) :
    evalTwoQubitElemGates gs =
      (Circuit.ofPhaseCodes 2 (elemGatesToPhaseCodes gs)).eval.toLinearMap := by
  unfold evalTwoQubitElemGates
  rfl

/-- `evalTwoQubitElemGates [] = LinearMap.id`. -/
@[simp]
theorem evalTwoQubitElemGates_nil : evalTwoQubitElemGates [] = LinearMap.id := by
  ext ψ x
  simp [evalTwoQubitElemGates, elemGatesToPhaseCodes, Circuit.ofPhaseCodes]

/-- `evalTwoQubitElemGates [g] = g.evalOp`. -/
@[simp]
theorem evalTwoQubitElemGates_singleton (g : TwoQubitElemGate) :
    evalTwoQubitElemGates [g] = g.evalOp := by
  simp [evalTwoQubitElemGates, elemGatesToPhaseCodes, TwoQubitElemGate.evalOp]

/-- `evalTwoQubitElemGates (gs₁ ++ gs₂) = evalTwoQubitElemGates gs₂ ∘ₗ evalTwoQubitElemGates gs₁`.
-/
theorem evalTwoQubitElemGates_append (gs₁ gs₂ : List TwoQubitElemGate) :
    evalTwoQubitElemGates (gs₁ ++ gs₂) =
      evalTwoQubitElemGates gs₂ ∘ₗ evalTwoQubitElemGates gs₁ := by
  ext ψ x
  simp only [evalTwoQubitElemGates, elemGatesToPhaseCodes, List.flatMap_append,
    Circuit.ofPhaseCodes, List.filterMap_append, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearIsometryEquiv.coe_toLinearEquiv, Circuit.eval_append]

/-- Every `evalTwoQubitElemGates gs` is unitary. -/
theorem isUnitaryOp_evalTwoQubitElemGates (gs : List TwoQubitElemGate) :
    IsUnitaryOp (evalTwoQubitElemGates gs) :=
  fun ψ φ ↦ (Circuit.ofPhaseCodes 2 (elemGatesToPhaseCodes gs)).eval.inner_map_map ψ φ

/-! ### Section 3: Orthonormal Basis `twoQubitBasisE` and `SU(2)` Subspace Embedding -/

private def b00 : Fin 2 → Bool := ![false, false]
private def b01 : Fin 2 → Bool := ![false, true]
private def b10 : Fin 2 → Bool := ![true, false]
private def b11 : Fin 2 → Bool := ![true, true]

private lemma fin2_bool_cases (x : Fin 2 → Bool) :
    x = b00 ∨ x = b01 ∨ x = b10 ∨ x = b11 := by
  rcases Bool.dichotomy (x 0) with h0 | h0 <;> rcases Bool.dichotomy (x 1) with h1 | h1
  · left; ext i; fin_cases i <;> simp [b00, h0, h1]
  · right; left; ext i; fin_cases i <;> simp [b01, h0, h1]
  · right; right; left; ext i; fin_cases i <;> simp [b10, h0, h1]
  · right; right; right; ext i; fin_cases i <;> simp [b11, h0, h1]

private lemma eq_of_ket_fin2_eq {A B : Qubits 2 →ₗ[ℂ] Qubits 2}
    (h00 : A (ket b00) = B (ket b00)) (h01 : A (ket b01) = B (ket b01))
    (h10 : A (ket b10) = B (ket b10)) (h11 : A (ket b11) = B (ket b11)) : A = B := by
  apply LinearMap.ext
  intro ψ
  conv_lhs => rw [← ket_sum_repr_local ψ]
  conv_rhs => rw [← ket_sum_repr_local ψ]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rcases fin2_bool_cases y with rfl | rfl | rfl | rfl <;> simp [h00, h01, h10, h11]

private noncomputable def kVec : Fin 4 → Qubits 2
  | 0 => ket b00
  | 1 => ket b01
  | 2 => ket b10
  | 3 => ket b11

private lemma sum_inner_kVec (ψ : Qubits 2) :
    ∑ i : Fin 4, ⟪kVec i, ψ⟫_ℂ • kVec i = ψ := by
  ext x
  rw [Fin.sum_univ_four]
  simp only [kVec, inner_ket_left_cslib, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, ket_apply]
  rcases fin2_bool_cases x with rfl | rfl | rfl | rfl <;>
    simp [show b00 ≠ b01 by decide, show b00 ≠ b10 by decide, show b00 ≠ b11 by decide,
      show b01 ≠ b00 by decide, show b01 ≠ b10 by decide, show b01 ≠ b11 by decide,
      show b10 ≠ b00 by decide, show b10 ≠ b01 by decide, show b10 ≠ b11 by decide,
      show b11 ≠ b00 by decide, show b11 ≠ b01 by decide, show b11 ≠ b10 by decide]

/-- Orthonormal basis `{e'₀, e'₁, e'₂, e'₃}` of `Qubits 2` adapted to the invariant subspace
`V₂ = span{e'₀, e'₁}` of `CS` and `(H ⊗ H) CS (H ⊗ H)`. -/
noncomputable def twoQubitBasisE : Fin 4 → Qubits 2
  | 0 => ket b11
  | 1 => (((Real.sqrt 3)⁻¹ : ℝ) : ℂ) • (ket b00 - ket b01 - ket b10)
  | 2 => (((Real.sqrt 6)⁻¹ : ℝ) : ℂ) • (ket b00 + (2 : ℂ) • ket b01 - ket b10)
  | 3 => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket b00 + ket b10)

/-- Orthonormality of `twoQubitBasisE`. -/
theorem inner_twoQubitBasisE (i j : Fin 4) :
    ⟪twoQubitBasisE i, twoQubitBasisE j⟫_ℂ = if i = j then 1 else 0 := by
  have hs2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = 1 / 2 := by
    rw [sq, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hs3 : (((Real.sqrt 3)⁻¹ : ℝ) : ℂ) ^ 2 = 1 / 3 := by
    rw [sq, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hs6 : (((Real.sqrt 6)⁻¹ : ℝ) : ℂ) ^ 2 = 1 / 6 := by
    rw [sq, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  fin_cases i <;> fin_cases j <;>
    simp only [twoQubitBasisE, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte,
      inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, Complex.conj_ofReal, map_ofNat, inner_ket_ket_cslib] <;>
    simp only [show b00 ≠ b01 by decide, show b00 ≠ b10 by decide, show b00 ≠ b11 by decide,
      show b01 ≠ b00 by decide, show b01 ≠ b10 by decide, show b01 ≠ b11 by decide,
      show b10 ≠ b00 by decide, show b10 ≠ b01 by decide, show b10 ≠ b11 by decide,
      show b11 ≠ b00 by decide, show b11 ≠ b01 by decide, show b11 ≠ b10 by decide, ↓reduceIte] <;>
    ring_nf <;> simp only [hs2, hs3, hs6] <;> ring

/-- Unit norm `‖twoQubitBasisE i‖ = 1`. -/
@[simp]
theorem norm_twoQubitBasisE (i : Fin 4) : ‖twoQubitBasisE i‖ = 1 := by
  have h := congrArg Complex.re (inner_twoQubitBasisE i i)
  rw [inner_self_eq_norm_sq_to_K] at h
  simp only [↓reduceIte, Complex.one_re] at h
  have hsq : ‖twoQubitBasisE i‖ ^ 2 = 1 := by exact_mod_cast h
  nlinarith [norm_nonneg (twoQubitBasisE i)]

/-- Completeness expansion `∑ i, ⟪twoQubitBasisE i, ψ⟫ • twoQubitBasisE i = ψ`. -/
theorem sum_inner_twoQubitBasisE (ψ : Qubits 2) :
    ∑ i : Fin 4, ⟪twoQubitBasisE i, ψ⟫_ℂ • twoQubitBasisE i = ψ := by
  have hs2 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hs3 : ((Real.sqrt 3 : ℂ)⁻¹) * ((Real.sqrt 3 : ℂ)⁻¹) = 1 / 3 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hs6 : ((Real.sqrt 6 : ℂ)⁻¹) * ((Real.sqrt 6 : ℂ)⁻¹) = 1 / 6 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  ext x
  rw [Fin.sum_univ_four]
  simp only [twoQubitBasisE, inner_smul_left, inner_add_left, inner_sub_left, map_inv₀,
    Complex.conj_ofReal, Complex.ofReal_inv, map_ofNat, inner_ket_left_cslib]
  rcases fin2_bool_cases x with rfl | rfl | rfl | rfl <;>
    simp only [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, ket_apply,
      show b00 ≠ b01 by decide, show b00 ≠ b10 by decide, show b00 ≠ b11 by decide,
      show b01 ≠ b00 by decide, show b01 ≠ b10 by decide, show b01 ≠ b11 by decide,
      show b10 ≠ b00 by decide, show b10 ≠ b01 by decide, show b10 ≠ b11 by decide,
      show b11 ≠ b00 by decide, show b11 ≠ b01 by decide, show b11 ≠ b10 by decide, ↓reduceIte]
  · calc _ = ((Real.sqrt 3 : ℂ)⁻¹ * (Real.sqrt 3 : ℂ)⁻¹) *
            (ψ.ofLp b00 - ψ.ofLp b01 - ψ.ofLp b10) +
          ((Real.sqrt 6 : ℂ)⁻¹ * (Real.sqrt 6 : ℂ)⁻¹) *
            (ψ.ofLp b00 + 2 * ψ.ofLp b01 - ψ.ofLp b10) +
          ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) *
            (ψ.ofLp b00 + ψ.ofLp b10) := by ring
      _ = ψ.ofLp b00 := by rw [hs3, hs6, hs2]; ring
  · calc _ = -((Real.sqrt 3 : ℂ)⁻¹ * (Real.sqrt 3 : ℂ)⁻¹) *
            (ψ.ofLp b00 - ψ.ofLp b01 - ψ.ofLp b10) +
          2 * ((Real.sqrt 6 : ℂ)⁻¹ * (Real.sqrt 6 : ℂ)⁻¹) *
            (ψ.ofLp b00 + 2 * ψ.ofLp b01 - ψ.ofLp b10) := by ring
      _ = ψ.ofLp b01 := by rw [hs3, hs6]; ring
  · calc _ = -((Real.sqrt 3 : ℂ)⁻¹ * (Real.sqrt 3 : ℂ)⁻¹) *
            (ψ.ofLp b00 - ψ.ofLp b01 - ψ.ofLp b10) -
          ((Real.sqrt 6 : ℂ)⁻¹ * (Real.sqrt 6 : ℂ)⁻¹) *
            (ψ.ofLp b00 + 2 * ψ.ofLp b01 - ψ.ofLp b10) +
          ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) *
            (ψ.ofLp b00 + ψ.ofLp b10) := by ring
      _ = ψ.ofLp b10 := by rw [hs3, hs6, hs2]; ring
  · ring

/-- Parseval identity for linear combinations of `twoQubitBasisE`. -/
theorem norm_sq_sum_twoQubitBasisE (α : Fin 4 → ℂ) :
    ‖∑ i : Fin 4, α i • twoQubitBasisE i‖ ^ 2 = ∑ i : Fin 4, ‖α i‖ ^ 2 := by
  have hinner : ⟪∑ i : Fin 4, α i • twoQubitBasisE i, ∑ j : Fin 4, α j • twoQubitBasisE j⟫_ℂ =
      ∑ i : Fin 4, star (α i) * α i := by
    rw [inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_inner]
    simp only [inner_smul_left, inner_smul_right, inner_twoQubitBasisE, ← RCLike.star_def,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hre := congrArg (RCLike.re (K := ℂ)) hinner
  rw [inner_self_eq_norm_sq] at hre
  change ‖∑ i : Fin 4, α i • twoQubitBasisE i‖ ^ 2 = (∑ i : Fin 4, star (α i) * α i).re at hre
  rw [hre, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

/-- Parseval identity `‖ψ‖ ^ 2 = ∑ i, ‖⟪twoQubitBasisE i, ψ⟫_ℂ‖ ^ 2`. -/
theorem norm_sq_eq_sum_twoQubitBasisE (ψ : Qubits 2) :
    ‖ψ‖ ^ 2 = ∑ i : Fin 4, ‖⟪twoQubitBasisE i, ψ⟫_ℂ‖ ^ 2 := by
  conv_lhs => rw [← sum_inner_twoQubitBasisE ψ]
  exact norm_sq_sum_twoQubitBasisE fun i ↦ ⟪twoQubitBasisE i, ψ⟫_ℂ

/-- `4 × 4` matrix of `A : Qubits 2 →ₗ[ℂ] Qubits 2` in the `twoQubitBasisE` basis. -/
noncomputable def matTwoQubitE (A : Qubits 2 →ₗ[ℂ] Qubits 2) : Matrix (Fin 4) (Fin 4) ℂ :=
  fun i j ↦ ⟪twoQubitBasisE i, A (twoQubitBasisE j)⟫_ℂ

/-- Entry of `matTwoQubitE A`. -/
theorem matTwoQubitE_apply (A : Qubits 2 →ₗ[ℂ] Qubits 2) (i j : Fin 4) :
    matTwoQubitE A i j = ⟪twoQubitBasisE i, A (twoQubitBasisE j)⟫_ℂ := by
  unfold matTwoQubitE
  rfl

private noncomputable def matKet (A : Qubits 2 →ₗ[ℂ] Qubits 2) : Matrix (Fin 4) (Fin 4) ℂ :=
  fun i j ↦ ⟪kVec i, A (kVec j)⟫_ℂ

/-- `matTwoQubitE LinearMap.id = 1`. -/
@[simp]
theorem matTwoQubitE_id : matTwoQubitE LinearMap.id = 1 := by
  ext i j; simp [matTwoQubitE, inner_twoQubitBasisE, Matrix.one_apply]

/-- Multiplicativity `matTwoQubitE (A ∘ₗ B) = matTwoQubitE A * matTwoQubitE B`. -/
theorem matTwoQubitE_comp (A B : Qubits 2 →ₗ[ℂ] Qubits 2) :
    matTwoQubitE (A ∘ₗ B) = matTwoQubitE A * matTwoQubitE B := by
  ext i j
  simp only [matTwoQubitE, LinearMap.comp_apply, Matrix.mul_apply]
  conv_lhs => rw [← sum_inner_twoQubitBasisE (B (twoQubitBasisE j))]
  simp [map_sum, map_smul, inner_sum, inner_smul_right, mul_comm]

/-- Injectivity of `matTwoQubitE`. -/
theorem eq_of_matTwoQubitE_eq {A B : Qubits 2 →ₗ[ℂ] Qubits 2}
    (h : matTwoQubitE A = matTwoQubitE B) : A = B := by
  have hej : ∀ j : Fin 4, A (twoQubitBasisE j) = B (twoQubitBasisE j) := fun j ↦ by
    rw [← sum_inner_twoQubitBasisE (A (twoQubitBasisE j)),
      ← sum_inner_twoQubitBasisE (B (twoQubitBasisE j))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show ⟪twoQubitBasisE i, A (twoQubitBasisE j)⟫_ℂ =
      ⟪twoQubitBasisE i, B (twoQubitBasisE j)⟫_ℂ from congrFun (congrFun h i) j]
  ext ψ x
  conv_lhs => rw [← sum_inner_twoQubitBasisE ψ]
  conv_rhs => rw [← sum_inner_twoQubitBasisE ψ]
  simp only [map_sum, map_smul, hej]

/-- Unitarity of `matTwoQubitE U` when `IsUnitaryOp U`. -/
theorem conjTranspose_mul_matTwoQubitE {U : Qubits 2 →ₗ[ℂ] Qubits 2}
    (hU : IsUnitaryOp U) : (matTwoQubitE U).conjTranspose * matTwoQubitE U = 1 := by
  ext i j
  simp only [matTwoQubitE, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
  have hsum : ∑ k : Fin 4,
      star ⟪twoQubitBasisE k, U (twoQubitBasisE i)⟫_ℂ *
        ⟪twoQubitBasisE k, U (twoQubitBasisE j)⟫_ℂ =
      ⟪U (twoQubitBasisE i),
        ∑ k : Fin 4, ⟪twoQubitBasisE k, U (twoQubitBasisE j)⟫_ℂ • twoQubitBasisE k⟫_ℂ := by
    rw [inner_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_smul_right, RCLike.star_def, inner_conj_symm]
    ring
  rw [hsum, sum_inner_twoQubitBasisE, hU, inner_twoQubitBasisE]

private lemma det_matTwoQubitE_eq_det_matKet (A : Qubits 2 →ₗ[ℂ] Qubits 2) :
    (matTwoQubitE A).det = (matKet A).det := by
  let P : Matrix (Fin 4) (Fin 4) ℂ := fun r j ↦ ⟪kVec r, twoQubitBasisE j⟫_ℂ
  have hPhP : P.conjTranspose * P = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.conjTranspose_apply]
    dsimp only [P]
    have hsum : ∑ r : Fin 4, star ⟪kVec r, twoQubitBasisE i⟫_ℂ * ⟪kVec r, twoQubitBasisE j⟫_ℂ =
        ⟪twoQubitBasisE i, ∑ r : Fin 4, ⟪kVec r, twoQubitBasisE j⟫_ℂ • kVec r⟫_ℂ := by
      rw [inner_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [inner_smul_right, RCLike.star_def, inner_conj_symm]
      ring
    rw [hsum, sum_inner_kVec, inner_twoQubitBasisE]
  have hsim : matTwoQubitE A = P.conjTranspose * matKet A * P := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    dsimp only [matTwoQubitE, matKet, P]
    conv_lhs => rw [← sum_inner_kVec (twoQubitBasisE i), ← sum_inner_kVec (twoQubitBasisE j)]
    simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      ← RCLike.star_def]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  rw [hsim, Matrix.det_mul, Matrix.det_mul]
  have hdet1 : P.conjTranspose.det * P.det = 1 := by
    rw [← Matrix.det_mul, hPhP, Matrix.det_one]
  calc P.conjTranspose.det * (matKet A).det * P.det
      = (P.conjTranspose.det * P.det) * (matKet A).det := by ring
    _ = (matKet A).det := by rw [hdet1, one_mul]

/-- Embed `u : UnitQuat` on `span{twoQubitBasisE 0, twoQubitBasisE 1}` while fixing
`twoQubitBasisE 2` and `twoQubitBasisE 3`. -/
noncomputable def embedTwoQubitV2 (u : UnitQuat) : Qubits 2 →ₗ[ℂ] Qubits 2 where
  toFun ψ :=
    (u.toMat 0 0 * ⟪twoQubitBasisE 0, ψ⟫_ℂ + u.toMat 0 1 * ⟪twoQubitBasisE 1, ψ⟫_ℂ) •
      twoQubitBasisE 0 +
    (u.toMat 1 0 * ⟪twoQubitBasisE 0, ψ⟫_ℂ + u.toMat 1 1 * ⟪twoQubitBasisE 1, ψ⟫_ℂ) •
      twoQubitBasisE 1 +
    ⟪twoQubitBasisE 2, ψ⟫_ℂ • twoQubitBasisE 2 + ⟪twoQubitBasisE 3, ψ⟫_ℂ • twoQubitBasisE 3
  map_add' _ _ := by simp only [inner_add_right]; module
  map_smul' _ _ := by simp only [inner_smul_right, RingHom.id_apply]; module

/-- Action of `embedTwoQubitV2 u` on `ψ`. -/
theorem embedTwoQubitV2_apply (u : UnitQuat) (ψ : Qubits 2) :
    embedTwoQubitV2 u ψ =
      (u.toMat 0 0 * ⟪twoQubitBasisE 0, ψ⟫_ℂ + u.toMat 0 1 * ⟪twoQubitBasisE 1, ψ⟫_ℂ) •
        twoQubitBasisE 0 +
      (u.toMat 1 0 * ⟪twoQubitBasisE 0, ψ⟫_ℂ + u.toMat 1 1 * ⟪twoQubitBasisE 1, ψ⟫_ℂ) •
        twoQubitBasisE 1 +
      ⟪twoQubitBasisE 2, ψ⟫_ℂ • twoQubitBasisE 2 + ⟪twoQubitBasisE 3, ψ⟫_ℂ • twoQubitBasisE 3 := by
  unfold embedTwoQubitV2
  rfl

/-- `embedTwoQubitV2 1 = LinearMap.id`. -/
@[simp]
theorem embedTwoQubitV2_one : embedTwoQubitV2 1 = LinearMap.id := by
  apply LinearMap.ext
  intro ψ
  have h := sum_inner_twoQubitBasisE ψ
  rw [Fin.sum_univ_four] at h
  simp [embedTwoQubitV2, UnitQuat.toMat_one, h]

/-- `embedTwoQubitV2 (u * v) = embedTwoQubitV2 u ∘ₗ embedTwoQubitV2 v`. -/
theorem embedTwoQubitV2_mul (u v : UnitQuat) :
    embedTwoQubitV2 (u * v) = embedTwoQubitV2 u ∘ₗ embedTwoQubitV2 v := by
  apply LinearMap.ext
  intro ψ
  simp only [embedTwoQubitV2, UnitQuat.toMat_mul, Matrix.mul_apply, Fin.sum_univ_two,
    LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, inner_add_right, inner_smul_right,
    inner_twoQubitBasisE]
  simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_one, mul_zero, add_zero, zero_add]
  module

/-- `embedTwoQubitV2 u` is unitary. -/
theorem isUnitaryOp_embedTwoQubitV2 (u : UnitQuat) : IsUnitaryOp (embedTwoQubitV2 u) := by
  intro ψ φ
  have hsum : ∀ (w : UnitQuat) (ξ : Qubits 2),
      embedTwoQubitV2 w ξ = ∑ i : Fin 4,
        (if i = 0 then w.toMat 0 0 * ⟪twoQubitBasisE 0, ξ⟫_ℂ + w.toMat 0 1 * ⟪twoQubitBasisE 1, ξ⟫_ℂ
         else if i = 1 then
           w.toMat 1 0 * ⟪twoQubitBasisE 0, ξ⟫_ℂ + w.toMat 1 1 * ⟪twoQubitBasisE 1, ξ⟫_ℂ
         else if i = 2 then ⟪twoQubitBasisE 2, ξ⟫_ℂ
         else ⟪twoQubitBasisE 3, ξ⟫_ℂ) • twoQubitBasisE i := fun w ξ ↦ by
    rw [Fin.sum_univ_four, embedTwoQubitV2_apply]
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
  have h1 := UnitQuat.conjTranspose_mul_toMat u
  have h00 : star (u.toMat 0 0) * u.toMat 0 0 + star (u.toMat 1 0) * u.toMat 1 0 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h1 0) 0
  have h01 : star (u.toMat 0 0) * u.toMat 0 1 + star (u.toMat 1 0) * u.toMat 1 1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h1 0) 1
  have h10 : star (u.toMat 0 1) * u.toMat 0 0 + star (u.toMat 1 1) * u.toMat 1 0 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h1 1) 0
  have h11 : star (u.toMat 0 1) * u.toMat 0 1 + star (u.toMat 1 1) * u.toMat 1 1 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h1 1) 1
  rw [hsum u ψ, hsum u φ]
  conv_rhs => rw [← sum_inner_twoQubitBasisE ψ, ← sum_inner_twoQubitBasisE φ]
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  conv_rhs => rw [Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, inner_twoQubitBasisE, mul_one, mul_zero, add_zero, zero_add,
    map_add, map_mul, ← RCLike.star_def]
  linear_combination
    star ⟪twoQubitBasisE 0, ψ⟫_ℂ * ⟪twoQubitBasisE 0, φ⟫_ℂ * h00 +
    star ⟪twoQubitBasisE 0, ψ⟫_ℂ * ⟪twoQubitBasisE 1, φ⟫_ℂ * h01 +
    star ⟪twoQubitBasisE 1, ψ⟫_ℂ * ⟪twoQubitBasisE 0, φ⟫_ℂ * h10 +
    star ⟪twoQubitBasisE 1, ψ⟫_ℂ * ⟪twoQubitBasisE 1, φ⟫_ℂ * h11

/-- `(matTwoQubitE (embedTwoQubitV2 u)).det = 1`. -/
theorem det_matTwoQubitE_embedTwoQubitV2 (u : UnitQuat) :
    (matTwoQubitE (embedTwoQubitV2 u)).det = 1 := by
  have hentry : ∀ i j : Fin 4, matTwoQubitE (embedTwoQubitV2 u) i j =
      if i = 0 ∧ j = 0 then u.toMat 0 0
      else if i = 0 ∧ j = 1 then u.toMat 0 1
      else if i = 1 ∧ j = 0 then u.toMat 1 0
      else if i = 1 ∧ j = 1 then u.toMat 1 1
      else if i = j then 1 else 0 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [matTwoQubitE, embedTwoQubitV2, inner_add_right, inner_smul_right,
        inner_twoQubitBasisE]
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.submatrix_apply, Matrix.det_fin_three]
  simp only [Fin.isValue, Fin.succAbove, hentry]
  norm_num
  exact u.det_toMat_eq_one

/-- Operator-norm distance bound `opNorm (embedTwoQubitV2 u - embedTwoQubitV2 v) ≤ u.qdist v`. -/
theorem opNorm_embedTwoQubitV2_sub_le (u v : UnitQuat) :
    opNorm (embedTwoQubitV2 u - embedTwoQubitV2 v) ≤ u.qdist v := by
  refine (opNorm_le_iff (u.qdist_nonneg v)).mpr fun ψ ↦ ?_
  have hdiff : (embedTwoQubitV2 u - embedTwoQubitV2 v) ψ =
      ∑ i : Fin 4,
        (if i = 0 then
           (u.toMat 0 0 - v.toMat 0 0) * ⟪twoQubitBasisE 0, ψ⟫_ℂ +
             (u.toMat 0 1 - v.toMat 0 1) * ⟪twoQubitBasisE 1, ψ⟫_ℂ
         else if i = 1 then
           (u.toMat 1 0 - v.toMat 1 0) * ⟪twoQubitBasisE 0, ψ⟫_ℂ +
             (u.toMat 1 1 - v.toMat 1 1) * ⟪twoQubitBasisE 1, ψ⟫_ℂ
         else 0) • twoQubitBasisE i := by
    rw [Fin.sum_univ_four, LinearMap.sub_apply, embedTwoQubitV2_apply, embedTwoQubitV2_apply]
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_smul, add_zero]
    module
  have hsq : ‖(embedTwoQubitV2 u - embedTwoQubitV2 v) ψ‖ ^ 2 ≤ (u.qdist v * ‖ψ‖) ^ 2 := by
    rw [hdiff, norm_sq_sum_twoQubitBasisE, Fin.sum_univ_four, mul_pow,
      norm_sq_eq_sum_twoQubitBasisE ψ, Fin.sum_univ_four]
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero]
    rw [UnitQuat.norm_sq_sub_toMat_mulVec]
    nlinarith [sq_nonneg ‖⟪twoQubitBasisE 2, ψ⟫_ℂ‖, sq_nonneg ‖⟪twoQubitBasisE 3, ψ⟫_ℂ‖]
  exact le_of_sq_le_sq hsq (mul_nonneg (u.qdist_nonneg v) (norm_nonneg ψ))

/-- Action of single two-qubit controlled-phase `(true, inv, 1, [0])` on `ket x`. -/
theorem eval_single_ctrlPhase_two (inv : Bool) (x : Fin 2 → Bool) :
    (Circuit.ofPhaseCodes 2 [(true, inv, 1, [0])]).eval (ket x) =
      (if x 0 && x 1 then (bif inv then -Complex.I else Complex.I) else 1) • ket x := by
  let emb : Fin 2 ↪ Fin 2 := ⟨![0, 1], by decide⟩
  have heq : Circuit.ofPhaseCodes 2 [(true, inv, 1, [0])] = [PlacedGate.ctrlPhase inv emb] := by
    simp [Circuit.ofPhaseCodes, PhaseGateCode.toPlacedGate?, emb]
  rw [heq, Circuit.eval_cons, Circuit.eval_nil, PlacedGate.eval_ctrlPhase_ket]
  congr 1
  have he0 : emb 0 = 0 := rfl
  have he1 : emb 1 = 1 := rfl
  by_cases h0 : x 0 <;> by_cases h1 : x 1 <;> simp [Fin.forall_fin_two, he0, he1, h0, h1]

/-- Action of single-qubit phase `(true, false, w.val, [])` on `ket x`. -/
theorem eval_single_phase_two (w : Fin 2) (x : Fin 2 → Bool) :
    (Circuit.ofPhaseCodes 2 [(true, false, w.val, [])]).eval (ket x) =
      (if x w then Complex.I else 1) • ket x := by
  have hw : w.val < 2 := w.isLt
  let emb : Fin 1 ↪ Fin 2 := ⟨![w], fun i j _ ↦ Subsingleton.elim i j⟩
  have heq : Circuit.ofPhaseCodes 2 [(true, false, w.val, [])] =
      [PlacedGate.ctrlPhase false emb] := by
    simp [Circuit.ofPhaseCodes, PhaseGateCode.toPlacedGate?, hw, emb]
  rw [heq, Circuit.eval_cons, Circuit.eval_nil, PlacedGate.eval_ctrlPhase_ket]
  congr 1
  have he0 : emb 0 = w := rfl
  simp [Fin.forall_fin_one, he0]

/-- Action of single-qubit Hadamard `(false, true, w.val, [])` on `ket x`. -/
theorem eval_single_hadamard_two (w : Fin 2) (x : Fin 2 → Bool) :
    (Circuit.ofPhaseCodes 2 [(false, true, w.val, [])]).eval (ket x) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ket (Function.update x w false) +
        ((if x w then -1 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) •
          ket (Function.update x w true) := by
  have hw : w.val < 2 := w.isLt
  obtain ⟨g, hg⟩ : ∃ g, GateCode.toPlacedGate? 2 (true, w.val, []) = some g :=
    Option.isSome_iff_exists.mp (GateCode.isSome_toPlacedGate?_iff.mpr ⟨hw, rfl⟩)
  simp only [Circuit.ofPhaseCodes, List.filterMap_cons, List.filterMap_nil,
    PhaseGateCode.toPlacedGate?, hg, Circuit.eval_cons, Circuit.eval_nil]
  rw [GateCode.eval_toPlacedGate_hadamard_ket hg hw x, Fintype.sum_bool]
  simp only [Fin.eta, Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, one_mul]
  abel_nf

private lemma cs_evalOp_eVec :
    TwoQubitElemGate.cs.evalOp (twoQubitBasisE 0) = Complex.I • twoQubitBasisE 0 ∧
    TwoQubitElemGate.cs.evalOp (twoQubitBasisE 1) = twoQubitBasisE 1 ∧
    TwoQubitElemGate.cs.evalOp (twoQubitBasisE 2) = twoQubitBasisE 2 ∧
    TwoQubitElemGate.cs.evalOp (twoQubitBasisE 3) = twoQubitBasisE 3 := by
  have hk : ∀ x : Fin 2 → Bool, TwoQubitElemGate.cs.evalOp (ket x) =
      (if x 0 && x 1 then Complex.I else 1) • ket x := fun x ↦
    eval_single_ctrlPhase_two false x
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [twoQubitBasisE, map_add, map_sub, map_smul, hk, b00, b01, b10, b11]

private lemma csInv_evalOp_eVec :
    TwoQubitElemGate.csInv.evalOp (twoQubitBasisE 0) = (-Complex.I) • twoQubitBasisE 0 ∧
    TwoQubitElemGate.csInv.evalOp (twoQubitBasisE 1) = twoQubitBasisE 1 ∧
    TwoQubitElemGate.csInv.evalOp (twoQubitBasisE 2) = twoQubitBasisE 2 ∧
    TwoQubitElemGate.csInv.evalOp (twoQubitBasisE 3) = twoQubitBasisE 3 := by
  have hk : ∀ x : Fin 2 → Bool, TwoQubitElemGate.csInv.evalOp (ket x) =
      (if x 0 && x 1 then -Complex.I else 1) • ket x := fun x ↦
    eval_single_ctrlPhase_two true x
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [twoQubitBasisE, map_add, map_sub, map_smul, hk, b00, b01, b10, b11]

private lemma hh_eval_ket :
    let hh := (Circuit.ofPhaseCodes 2 [(false, true, 0, []), (false, true, 1, [])]).eval.toLinearMap
    hh (ket b00) = (1 / 2 : ℂ) • (ket b00 + ket b01 + ket b10 + ket b11) ∧
    hh (ket b01) = (1 / 2 : ℂ) • (ket b00 - ket b01 + ket b10 - ket b11) ∧
    hh (ket b10) = (1 / 2 : ℂ) • (ket b00 + ket b01 - ket b10 - ket b11) ∧
    hh (ket b11) = (1 / 2 : ℂ) • (ket b00 - ket b01 - ket b10 + ket b11) := by
  have hs2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hs2_n1 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (-1 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) = -1 / 2 := by
    linear_combination -hs2
  have hs2_n2 : (-1 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = -1 / 2 := by
    linear_combination -hs2
  have hs2_n3 : (-1 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) * (-1 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) =
      1 / 2 := by
    linear_combination hs2
  have hsplit : ∀ ψ : Qubits 2,
      (Circuit.ofPhaseCodes 2 [(false, true, 0, []), (false, true, 1, [])]).eval ψ =
        (Circuit.ofPhaseCodes 2 [(false, true, 1, [])]).eval
          ((Circuit.ofPhaseCodes 2 [(false, true, 0, [])]).eval ψ) := fun ψ ↦ by
    rw [Circuit.ofPhaseCodes_cons, Circuit.eval_append]
  have hh0 : ∀ x : Fin 2 → Bool,
      (Circuit.ofPhaseCodes 2 [(false, true, 0, [])]).eval (ket x) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ket (Function.update x 0 false) +
          ((if x 0 then -1 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) •
            ket (Function.update x 0 true) := eval_single_hadamard_two 0
  have hh1 : ∀ x : Fin 2 → Bool,
      (Circuit.ofPhaseCodes 2 [(false, true, 1, [])]).eval (ket x) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ket (Function.update x 1 false) +
          ((if x 1 then -1 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) •
            ket (Function.update x 1 true) := eval_single_hadamard_two 1
  have hu0 : ∀ (x : Fin 2 → Bool) (c : Bool),
      Function.update x (0 : Fin 2) c = ![c, x 1] := fun x c ↦ by
    ext i; fin_cases i <;> simp
  have hu1 : ∀ (a b c : Bool),
      Function.update (![a, b] : Fin 2 → Bool) (1 : Fin 2) c = ![a, c] := fun a b c ↦ by
    ext i; fin_cases i <;> simp
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    change (Circuit.ofPhaseCodes 2 [(false, true, 0, []), (false, true, 1, [])]).eval _ = _
    rw [hsplit, hh0]
    simp only [hu0, b00, b01, b10, b11, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Bool.false_eq_true, ↓reduceIte, one_mul,
      map_add, map_smul, hh1, hu1, smul_add, smul_smul, hs2, hs2_n1, hs2_n2, hs2_n3]
    module

private lemma hCs_evalOp_formula (inv : Bool) :
    let g := if inv then TwoQubitElemGate.hCsInvH else TwoQubitElemGate.hCsH
    let c : ℂ := if inv then -Complex.I - 1 else Complex.I - 1
    let χ : Qubits 2 := (1 / 2 : ℂ) • (ket b00 - ket b01 - ket b10 + ket b11)
    ∀ x : Fin 2 → Bool, g.evalOp (ket x) =
      ket x + ((if x = b00 then (1 / 2 : ℂ) else if x = b11 then (1 / 2 : ℂ) else (-1 / 2 : ℂ)) *
        c) • χ := by
  let hh := (Circuit.ofPhaseCodes 2 [(false, true, 0, []), (false, true, 1, [])]).eval.toLinearMap
  obtain ⟨hh00, hh01, hh10, hh11⟩ :
      hh (ket b00) = (1 / 2 : ℂ) • (ket b00 + ket b01 + ket b10 + ket b11) ∧
      hh (ket b01) = (1 / 2 : ℂ) • (ket b00 - ket b01 + ket b10 - ket b11) ∧
      hh (ket b10) = (1 / 2 : ℂ) • (ket b00 + ket b01 - ket b10 - ket b11) ∧
      hh (ket b11) = (1 / 2 : ℂ) • (ket b00 - ket b01 - ket b10 + ket b11) := hh_eval_ket
  intro g c χ x
  have hdecomp : g.evalOp (ket x) =
      hh ((Circuit.ofPhaseCodes 2 [(true, inv, 1, [0])]).eval (hh (ket x))) := by
    have split5 : ∀ (a b d : PhaseGateCode),
        [a, b, d, a, b] = [a, b] ++ [d] ++ [a, b] := fun _ _ _ ↦ rfl
    cases inv <;>
    · simp only [g, hh, ↓reduceIte, Bool.false_eq_true, TwoQubitElemGate.evalOp,
        TwoQubitElemGate.toPhaseCodes, LinearEquiv.coe_toLinearMap,
        LinearIsometryEquiv.coe_toLinearEquiv]
      rw [split5, Circuit.ofPhaseCodes, List.filterMap_append, List.filterMap_append,
        Circuit.eval_append, Circuit.eval_append]
      rfl
  rw [hdecomp]
  have hcs : ∀ y : Fin 2 → Bool, (Circuit.ofPhaseCodes 2 [(true, inv, 1, [0])]).eval (ket y) =
      ket y + (if y = b11 then c else 0) • ket b11 := fun y ↦ by
    rw [eval_single_ctrlPhase_two inv y]
    rcases fin2_bool_cases y with rfl | rfl | rfl | rfl <;> cases inv <;>
      simp [c, b00, b01, b10, b11] <;> module
  rcases fin2_bool_cases x with rfl | rfl | rfl | rfl
  · rw [hh00]; simp only [map_smul, map_add, hcs, hh00, hh01, hh10, hh11,
      show b00 ≠ b11 by decide, show b01 ≠ b11 by decide, show b10 ≠ b11 by decide, ↓reduceIte]
    dsimp [χ]; module
  · rw [hh01]; simp only [map_smul, map_add, map_sub, hcs, hh00, hh01, hh10, hh11,
      show b01 ≠ b00 by decide, show b00 ≠ b11 by decide, show b01 ≠ b11 by decide,
      show b10 ≠ b11 by decide, ↓reduceIte]
    dsimp [χ]; module
  · rw [hh10]; simp only [map_smul, map_add, map_sub, hcs, hh00, hh01, hh10, hh11,
      show b10 ≠ b00 by decide, show b00 ≠ b11 by decide, show b01 ≠ b11 by decide,
      show b10 ≠ b11 by decide, ↓reduceIte]
    dsimp [χ]; module
  · rw [hh11]; simp only [map_smul, map_add, map_sub, hcs, hh00, hh01, hh10, hh11,
      show b11 ≠ b00 by decide, show b00 ≠ b11 by decide, show b01 ≠ b11 by decide,
      show b10 ≠ b11 by decide, ↓reduceIte]
    dsimp [χ]; module

private lemma hCs_evalOp_eVec (inv : Bool) :
    let g := if inv then TwoQubitElemGate.hCsInvH else TwoQubitElemGate.hCsH
    let c : ℂ := if inv then -Complex.I - 1 else Complex.I - 1
    g.evalOp (twoQubitBasisE 0) =
      (1 + c / 4) • twoQubitBasisE 0 + (c * ((Real.sqrt 3 : ℝ) : ℂ) / 4) • twoQubitBasisE 1 ∧
    g.evalOp (twoQubitBasisE 1) =
      (c * ((Real.sqrt 3 : ℝ) : ℂ) / 4) • twoQubitBasisE 0 + (1 + 3 * c / 4) • twoQubitBasisE 1 ∧
    g.evalOp (twoQubitBasisE 2) = twoQubitBasisE 2 ∧
    g.evalOp (twoQubitBasisE 3) = twoQubitBasisE 3 := by
  intro g c
  let χ : Qubits 2 := (1 / 2 : ℂ) • (ket b00 - ket b01 - ket b10 + ket b11)
  have hf : ∀ x : Fin 2 → Bool, g.evalOp (ket x) =
      ket x + ((if x = b00 then (1 / 2 : ℂ) else if x = b11 then (1 / 2 : ℂ) else (-1 / 2 : ℂ)) *
        c) • χ := hCs_evalOp_formula inv
  have hχ_eq : χ = (1 / 2 : ℂ) • twoQubitBasisE 0 +
      (((Real.sqrt 3 : ℝ) : ℂ) / 2) • twoQubitBasisE 1 := by
    have h3 : ((Real.sqrt 3 : ℝ) : ℂ) * (((Real.sqrt 3)⁻¹ : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne',
        Complex.ofReal_one]
    simp only [χ, twoQubitBasisE]
    rw [smul_smul, div_mul_eq_mul_div, h3]
    module
  have h3_inv : (((Real.sqrt 3)⁻¹ : ℝ) : ℂ) * (3 : ℂ) = ((Real.sqrt 3 : ℝ) : ℂ) := by
    have hsq : ((Real.sqrt 3 : ℝ) : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) = 3 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    rw [← hsq, ← mul_assoc, ← Complex.ofReal_mul,
      inv_mul_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne', Complex.ofReal_one, one_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have he0 : twoQubitBasisE 0 = ket b11 := rfl
    rw [he0, hf b11]
    simp only [show b11 ≠ b00 by decide, ↓reduceIte]
    rw [hχ_eq, ← he0]
    module
  · have he1 : twoQubitBasisE 1 = (((Real.sqrt 3)⁻¹ : ℝ) : ℂ) • (ket b00 - ket b01 - ket b10) :=
      rfl
    rw [he1]
    simp only [map_smul, map_sub, hf, ↓reduceIte,
      show b01 ≠ b00 by decide, show b01 ≠ b11 by decide,
      show b10 ≠ b00 by decide, show b10 ≠ b11 by decide]
    have hlin : ket b00 + (1 / 2 * c) • χ - (ket b01 + (-1 / 2 * c) • χ) -
        (ket b10 + (-1 / 2 * c) • χ) =
        (ket b00 - ket b01 - ket b10) + (3 / 2 * c) • χ := by module
    rw [hlin, smul_add, ← he1, smul_smul, show (((Real.sqrt 3)⁻¹ : ℝ) : ℂ) * (3 / 2 * c) =
      (((Real.sqrt 3)⁻¹ : ℝ) : ℂ) * 3 * (c / 2) by ring, h3_inv, hχ_eq]
    have hsq : ((Real.sqrt 3 : ℝ) : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) = 3 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    rw [smul_add, smul_smul, smul_smul]
    have hcoef : ((Real.sqrt 3 : ℝ) : ℂ) * (c / 2) * (((Real.sqrt 3 : ℝ) : ℂ) / 2) =
        3 * c / 4 := by
      calc ((Real.sqrt 3 : ℝ) : ℂ) * (c / 2) * (((Real.sqrt 3 : ℝ) : ℂ) / 2)
          = (((Real.sqrt 3 : ℝ) : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ)) * (c / 4) := by ring
        _ = 3 * c / 4 := by rw [hsq]; ring
    rw [hcoef]
    module
  · simp only [twoQubitBasisE, map_smul, map_add, map_sub, hf, ↓reduceIte,
      show b01 ≠ b00 by decide, show b01 ≠ b11 by decide,
      show b10 ≠ b00 by decide, show b10 ≠ b11 by decide]
    module
  · simp only [twoQubitBasisE, map_smul, map_add, hf, ↓reduceIte,
      show b10 ≠ b00 by decide, show b10 ≠ b11 by decide]
    module

private def su2StepElemGates : Fin 4 → List TwoQubitElemGate
  | 0 => [.hCsInvH, .cs]
  | 1 => [.csInv, .hCsH]
  | 2 => [.cs, .hCsInvH]
  | 3 => [.hCsH, .csInv]

private lemma evalTwoQubitElemGates_su2Step (s : Fin 4) :
    evalTwoQubitElemGates (su2StepElemGates s) = embedTwoQubitV2 (su2GenStep s) := by
  have hcs := cs_evalOp_eVec
  have hcsI := csInv_evalOp_eVec
  have hhPos := hCs_evalOp_eVec false
  have hhNeg := hCs_evalOp_eVec true
  simp only [Bool.false_eq_true, ↓reduceIte] at hhPos hhNeg
  obtain ⟨hs0, hs1, hs2, hs3⟩ := su2GenStep_eval
  obtain ⟨hc0, hc1, hc2, hc3⟩ := su2GenC_coords
  obtain ⟨hd0, hd1, hd2, hd3⟩ := su2GenD_coords
  obtain ⟨hmC00, hmC01, hmC10, hmC11⟩ := su2GenC.toMat_entries
  obtain ⟨hmD00, hmD01, hmD10, hmD11⟩ := su2GenD.toMat_entries
  rw [hc0, hc3] at hmC00 hmC11
  rw [hc2, hc1] at hmC01 hmC10
  rw [hd0, hd3] at hmD00 hmD11
  rw [hd2, hd1] at hmD01 hmD10
  refine eq_of_matTwoQubitE_eq ?_
  ext i j
  have hpair : ∀ a b : TwoQubitElemGate,
      evalTwoQubitElemGates [a, b] = b.evalOp ∘ₗ a.evalOp := fun a b ↦ by
    rw [show [a, b] = [a] ++ [b] from rfl, evalTwoQubitElemGates_append,
      evalTwoQubitElemGates_singleton, evalTwoQubitElemGates_singleton]
  fin_cases s
  · rw [Fin.zero_eta, hs0]; dsimp [su2StepElemGates]; rw [hpair]
    fin_cases j
    · simp only [Fin.zero_eta, matTwoQubitE, LinearMap.comp_apply, hhNeg.1, map_add, map_smul,
        hcs.1, hcs.2.1, embedTwoQubitV2, LinearMap.coe_mk, AddHom.coe_mk, inner_twoQubitBasisE,
        Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_one, mul_zero, add_zero]
      fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, inner_add_right, inner_smul_right,
          inner_twoQubitBasisE, Fin.isValue, ↓reduceIte, Fin.reduceEq, hmC00, hmC10] <;>
        first | (push_cast; ring; done) | (push_cast; ring_nf; simp only [Complex.I_sq]; ring)
    · simp only [Fin.mk_one, matTwoQubitE, LinearMap.comp_apply, hhNeg.2.1, map_add, map_smul,
        hcs.1, hcs.2.1, embedTwoQubitV2, LinearMap.coe_mk, AddHom.coe_mk, inner_twoQubitBasisE,
        Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_one, mul_zero, zero_add]
      fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, inner_add_right, inner_smul_right,
          inner_twoQubitBasisE, Fin.isValue, ↓reduceIte, Fin.reduceEq, hmC01, hmC11] <;>
        first | (push_cast; ring; done) | (push_cast; ring_nf; simp only [Complex.I_sq]; ring)
    · simp [Fin.reduceFinMk, matTwoQubitE, hhNeg.2.2.1, hcs.2.2.1, embedTwoQubitV2,
        inner_twoQubitBasisE]
    · simp [Fin.reduceFinMk, matTwoQubitE, hhNeg.2.2.2, hcs.2.2.2, embedTwoQubitV2,
        inner_twoQubitBasisE]
  · rw [Fin.mk_one, hs1]; dsimp [su2StepElemGates]; rw [hpair]
    fin_cases j
    · simp only [Fin.zero_eta, matTwoQubitE, LinearMap.comp_apply, hcsI.1, map_smul, hhPos.1,
        embedTwoQubitV2, LinearMap.coe_mk, AddHom.coe_mk, inner_twoQubitBasisE, Fin.isValue,
        ↓reduceIte, Fin.reduceEq, mul_one, mul_zero, add_zero, UnitQuat.toMat_inv,
        Matrix.conjTranspose_apply]
      fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, inner_add_right, inner_smul_right,
          inner_twoQubitBasisE, Fin.isValue, ↓reduceIte, Fin.reduceEq, hmC00, hmC01, star_add,
          star_mul', Complex.conj_ofReal, Complex.star_def, Complex.conj_I] <;>
        first | (push_cast; ring; done) | (push_cast; ring_nf; simp only [Complex.I_sq]; ring)
    · simp only [Fin.mk_one, matTwoQubitE, LinearMap.comp_apply, hcsI.2.1, hhPos.2.1,
        embedTwoQubitV2, LinearMap.coe_mk, AddHom.coe_mk, inner_twoQubitBasisE, Fin.isValue,
        ↓reduceIte, Fin.reduceEq, mul_one, mul_zero, zero_add, UnitQuat.toMat_inv,
        Matrix.conjTranspose_apply]
      fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, inner_add_right, inner_smul_right,
          inner_twoQubitBasisE, Fin.isValue, ↓reduceIte, Fin.reduceEq, hmC10, hmC11, star_add,
          star_sub, star_neg, star_mul', Complex.conj_ofReal, Complex.star_def, Complex.conj_I] <;>
        (push_cast; ring)
    · simp [Fin.reduceFinMk, matTwoQubitE, hcsI.2.2.1, hhPos.2.2.1, embedTwoQubitV2,
        inner_twoQubitBasisE]
    · simp [Fin.reduceFinMk, matTwoQubitE, hcsI.2.2.2, hhPos.2.2.2, embedTwoQubitV2,
        inner_twoQubitBasisE]
  · rw [show (⟨2, _⟩ : Fin 4) = 2 from rfl, hs2]; dsimp [su2StepElemGates]; rw [hpair]
    fin_cases j
    · simp only [Fin.zero_eta, matTwoQubitE, LinearMap.comp_apply, hcs.1, map_smul, hhNeg.1,
        embedTwoQubitV2, LinearMap.coe_mk, AddHom.coe_mk, inner_twoQubitBasisE, Fin.isValue,
        ↓reduceIte, Fin.reduceEq, mul_one, mul_zero, add_zero]
      fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, inner_add_right, inner_smul_right,
          inner_twoQubitBasisE, Fin.isValue, ↓reduceIte, Fin.reduceEq, hmD00, hmD10] <;>
        first | (push_cast; ring; done) | (push_cast; ring_nf; simp only [Complex.I_sq]; ring)
    · simp only [Fin.mk_one, matTwoQubitE, LinearMap.comp_apply, hcs.2.1, hhNeg.2.1,
        embedTwoQubitV2, LinearMap.coe_mk, AddHom.coe_mk, inner_twoQubitBasisE, Fin.isValue,
        ↓reduceIte, Fin.reduceEq, mul_one, mul_zero, zero_add]
      fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, inner_add_right, inner_smul_right,
          inner_twoQubitBasisE, Fin.isValue, ↓reduceIte, Fin.reduceEq, hmD01, hmD11] <;>
        (push_cast; ring)
    · simp [Fin.reduceFinMk, matTwoQubitE, hcs.2.2.1, hhNeg.2.2.1, embedTwoQubitV2,
        inner_twoQubitBasisE]
    · simp [Fin.reduceFinMk, matTwoQubitE, hcs.2.2.2, hhNeg.2.2.2, embedTwoQubitV2,
        inner_twoQubitBasisE]
  · rw [show (⟨3, _⟩ : Fin 4) = 3 from rfl, hs3]; dsimp [su2StepElemGates]; rw [hpair]
    fin_cases j
    · simp only [Fin.zero_eta, matTwoQubitE, LinearMap.comp_apply, hhPos.1, map_add, map_smul,
        hcsI.1, hcsI.2.1, embedTwoQubitV2, LinearMap.coe_mk, AddHom.coe_mk, inner_twoQubitBasisE,
        Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_one, mul_zero, add_zero,
        UnitQuat.toMat_inv, Matrix.conjTranspose_apply]
      fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, inner_add_right, inner_smul_right,
          inner_twoQubitBasisE, Fin.isValue, ↓reduceIte, Fin.reduceEq, hmD00, hmD01, star_add,
          star_mul', Complex.conj_ofReal, Complex.star_def, Complex.conj_I] <;>
        first | (push_cast; ring; done) | (push_cast; ring_nf; simp only [Complex.I_sq]; ring)
    · simp only [Fin.mk_one, matTwoQubitE, LinearMap.comp_apply, hhPos.2.1, map_add, map_smul,
        hcsI.1, hcsI.2.1, embedTwoQubitV2, LinearMap.coe_mk, AddHom.coe_mk, inner_twoQubitBasisE,
        Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_one, mul_zero, zero_add,
        UnitQuat.toMat_inv, Matrix.conjTranspose_apply]
      fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, inner_add_right, inner_smul_right,
          inner_twoQubitBasisE, Fin.isValue, ↓reduceIte, Fin.reduceEq, hmD10, hmD11, star_add,
          star_sub, star_neg, star_mul', Complex.conj_ofReal, Complex.star_def, Complex.conj_I] <;>
        first | (push_cast; ring; done) | (push_cast; ring_nf; simp only [Complex.I_sq]; ring)
    · simp [Fin.reduceFinMk, matTwoQubitE, hhPos.2.2.1, hcsI.2.2.1, embedTwoQubitV2,
        inner_twoQubitBasisE]
    · simp [Fin.reduceFinMk, matTwoQubitE, hhPos.2.2.2, hcsI.2.2.2, embedTwoQubitV2,
        inner_twoQubitBasisE]

/-- Compile an `SU(2)` generator word `w : List (Fin 4)` into `2 * w.length` elementary gates. -/
def su2WordToElemGates (w : List (Fin 4)) : List TwoQubitElemGate :=
  w.reverse.flatMap su2StepElemGates

/-- `(su2WordToElemGates w).length = 2 * w.length`. -/
theorem length_su2WordToElemGates (w : List (Fin 4)) :
    (su2WordToElemGates w).length = 2 * w.length := by
  induction w with
  | nil => simp [su2WordToElemGates]
  | cons s ws ih =>
    simp only [su2WordToElemGates, List.reverse_cons, List.flatMap_append, List.flatMap_singleton,
      List.length_append, List.length_cons] at ih ⊢
    have hs : (su2StepElemGates s).length = 2 := by fin_cases s <;> rfl
    rw [ih, hs]; omega

/-- `evalTwoQubitElemGates (su2WordToElemGates w) = embedTwoQubitV2 (evalSU2Word w)`. -/
theorem evalTwoQubitElemGates_su2Word (w : List (Fin 4)) :
    evalTwoQubitElemGates (su2WordToElemGates w) = embedTwoQubitV2 (evalSU2Word w) := by
  induction w with
  | nil => simp [su2WordToElemGates, embedTwoQubitV2_one]
  | cons s ws ih =>
    simp only [su2WordToElemGates, List.reverse_cons, List.flatMap_append, List.flatMap_singleton,
      evalTwoQubitElemGates_append, evalSU2Word_cons, embedTwoQubitV2_mul]
    rw [evalTwoQubitElemGates_su2Step, ← ih]
    rfl

/-! ### Section 4: `Z ⊗ I` and `I ⊗ Z` Involution, Determinant, and Basis Relations -/

private lemma z0_evalOp_ket (x : Fin 2 → Bool) :
    TwoQubitElemGate.z0.evalOp (ket x) = (if x 0 then -1 else (1 : ℂ)) • ket x := by
  have hp0 : ∀ y : Fin 2 → Bool,
      (Circuit.ofPhaseCodes 2 [(true, false, 0, [])]).eval (ket y) =
        (if y 0 then Complex.I else 1) • ket y := eval_single_phase_two 0
  change (Circuit.ofPhaseCodes 2 [(true, false, 0, []), (true, false, 0, [])]).eval (ket x) = _
  rw [Circuit.ofPhaseCodes_cons, Circuit.eval_append, hp0, map_smul, hp0, smul_smul]
  by_cases h : x 0 <;> simp [h]

private lemma z1_evalOp_ket (x : Fin 2 → Bool) :
    TwoQubitElemGate.z1.evalOp (ket x) = (if x 1 then -1 else (1 : ℂ)) • ket x := by
  have hp1 : ∀ y : Fin 2 → Bool,
      (Circuit.ofPhaseCodes 2 [(true, false, 1, [])]).eval (ket y) =
        (if y 1 then Complex.I else 1) • ket y := eval_single_phase_two 1
  change (Circuit.ofPhaseCodes 2 [(true, false, 1, []), (true, false, 1, [])]).eval (ket x) = _
  rw [Circuit.ofPhaseCodes_cons, Circuit.eval_append, hp1, map_smul, hp1, smul_smul]
  by_cases h : x 1 <;> simp [h]

/-- `Z ⊗ I` squares to the identity on `Qubits 2`. -/
theorem z0_comp_self_twoQubit :
    TwoQubitElemGate.z0.evalOp ∘ₗ TwoQubitElemGate.z0.evalOp = LinearMap.id := by
  refine eq_of_ket_fin2_eq ?_ ?_ ?_ ?_ <;>
    simp [z0_evalOp_ket, b00, b01, b10, b11]

/-- `I ⊗ Z` squares to the identity on `Qubits 2`. -/
theorem z1_comp_self_twoQubit :
    TwoQubitElemGate.z1.evalOp ∘ₗ TwoQubitElemGate.z1.evalOp = LinearMap.id := by
  refine eq_of_ket_fin2_eq ?_ ?_ ?_ ?_ <;>
    simp [z1_evalOp_ket, b00, b01, b10, b11]

/-- `(matTwoQubitE TwoQubitElemGate.z0.evalOp).det = 1`. -/
theorem det_matTwoQubitE_z0 : (matTwoQubitE TwoQubitElemGate.z0.evalOp).det = 1 := by
  rw [det_matTwoQubitE_eq_det_matKet]
  have hdiag : matKet TwoQubitElemGate.z0.evalOp = Matrix.diagonal ![1, 1, -1, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matKet, kVec, z0_evalOp_ket, b00, b01, b10, b11, inner_ket_ket_cslib]
  rw [hdiag, Matrix.det_diagonal, Fin.prod_univ_four]
  norm_num

/-- `(matTwoQubitE TwoQubitElemGate.z1.evalOp).det = 1`. -/
theorem det_matTwoQubitE_z1 : (matTwoQubitE TwoQubitElemGate.z1.evalOp).det = 1 := by
  rw [det_matTwoQubitE_eq_det_matKet]
  have hdiag : matKet TwoQubitElemGate.z1.evalOp = Matrix.diagonal ![1, -1, 1, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matKet, kVec, z1_evalOp_ket, b00, b01, b10, b11, inner_ket_ket_cslib]
  rw [hdiag, Matrix.det_diagonal, Fin.prod_univ_four]
  norm_num

/-- `Z ⊗ I` maps `twoQubitBasisE 0` and `twoQubitBasisE 3` orthogonally to `twoQubitBasisE 3`. -/
theorem z0_inner_twoQubitBasisE3 :
    ⟪twoQubitBasisE 3, TwoQubitElemGate.z0.evalOp (twoQubitBasisE 0)⟫_ℂ = 0 ∧
    ⟪twoQubitBasisE 3, TwoQubitElemGate.z0.evalOp (twoQubitBasisE 3)⟫_ℂ = 0 := by
  refine ⟨?_, ?_⟩ <;>
    simp [twoQubitBasisE, z0_evalOp_ket, b00, b10, b11, map_add, map_smul, inner_add_left,
      inner_add_right, inner_smul_left, inner_smul_right, inner_ket_ket_cslib]

/-- `I ⊗ Z` fixes `twoQubitBasisE 3` and mixes `twoQubitBasisE 1` and `twoQubitBasisE 2`. -/
theorem z1_twoQubitBasisE3_and_E2 :
    TwoQubitElemGate.z1.evalOp (twoQubitBasisE 3) = twoQubitBasisE 3 ∧
    ∀ ψ : Qubits 2, ⟪twoQubitBasisE 2, TwoQubitElemGate.z1.evalOp ψ⟫_ℂ =
      ((2 * Real.sqrt 2 / 3 : ℝ) : ℂ) * ⟪twoQubitBasisE 1, ψ⟫_ℂ -
        (1 / 3 : ℂ) * ⟪twoQubitBasisE 2, ψ⟫_ℂ := by
  refine ⟨?_, fun ψ ↦ ?_⟩
  · simp [twoQubitBasisE, z1_evalOp_ket, b00, b10, map_add, map_smul]
  · have hself : ∀ ξ : Qubits 2,
        ⟪twoQubitBasisE 2, TwoQubitElemGate.z1.evalOp ξ⟫_ℂ =
          ⟪TwoQubitElemGate.z1.evalOp (twoQubitBasisE 2), ξ⟫_ℂ := fun ξ ↦ by
      calc ⟪twoQubitBasisE 2, TwoQubitElemGate.z1.evalOp ξ⟫_ℂ
          = ⟪TwoQubitElemGate.z1.evalOp (twoQubitBasisE 2),
              (TwoQubitElemGate.z1.evalOp ∘ₗ TwoQubitElemGate.z1.evalOp) ξ⟫_ℂ :=
            (TwoQubitElemGate.z1.isUnitaryOp_evalOp _ _).symm
        _ = ⟪TwoQubitElemGate.z1.evalOp (twoQubitBasisE 2), ξ⟫_ℂ := by
            rw [z1_comp_self_twoQubit]; rfl
    rw [hself]
    have hz1_e2 : TwoQubitElemGate.z1.evalOp (twoQubitBasisE 2) =
        ((2 * Real.sqrt 2 / 3 : ℝ) : ℂ) • twoQubitBasisE 1 - (1 / 3 : ℂ) • twoQubitBasisE 2 := by
      have hc_r : (2 * Real.sqrt 2 / 3) * (Real.sqrt 3)⁻¹ = (4 / 3) * (Real.sqrt 6)⁻¹ := by
        have h3 : (Real.sqrt 3 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        have h2 : (Real.sqrt 2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        have hsplit6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
          rw [← Real.sqrt_mul (by norm_num)]; norm_num
        have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        rw [hsplit6]
        field_simp [h3, h2]
        nlinarith
      have hc : ((2 * Real.sqrt 2 / 3 : ℝ) : ℂ) * (((Real.sqrt 3)⁻¹ : ℝ) : ℂ) =
          (4 / 3 : ℂ) * (((Real.sqrt 6)⁻¹ : ℝ) : ℂ) := by
        have hc' := congrArg (Complex.ofReal : ℝ → ℂ) hc_r
        simpa only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat] using hc'
      have hz00 : TwoQubitElemGate.z1.evalOp (ket b00) = ket b00 := by
        simp [z1_evalOp_ket, b00]
      have hz01 : TwoQubitElemGate.z1.evalOp (ket b01) = -ket b01 := by
        simp [z1_evalOp_ket, b01]
      have hz10 : TwoQubitElemGate.z1.evalOp (ket b10) = ket b10 := by
        simp [z1_evalOp_ket, b10]
      have he1 : twoQubitBasisE 1 = (((Real.sqrt 3)⁻¹ : ℝ) : ℂ) • (ket b00 - ket b01 - ket b10) :=
        rfl
      have he2 : twoQubitBasisE 2 =
          (((Real.sqrt 6)⁻¹ : ℝ) : ℂ) • (ket b00 + (2 : ℂ) • ket b01 - ket b10) := rfl
      rw [he2, he1, map_smul, map_sub, map_add, map_smul, hz00, hz01, hz10, smul_smul, hc,
        smul_smul]
      module
    rw [hz1_e2, inner_sub_left, inner_smul_left, inner_smul_left, Complex.conj_ofReal,
      map_div₀, map_one, map_ofNat]

private theorem toffoliThreeOp_nonid_witness :
    toffoliThreeOp ≠ LinearMap.id := fun h ↦ by
  have h1 := congrFun (congrArg DFunLike.coe h) (ket ![true, true, false])
  rw [toffoliThreeOp_ket] at h1
  have h2 := congrArg (fun ψ : Qubits 3 ↦ ψ.ofLp (bitFlip 2 ![true, true, false])) h1
  have hne : bitFlip 2 (![true, true, false] : Fin 3 → Bool) ≠ ![true, true, false] := fun heq ↦ by
    have := congrFun heq 2
    rw [bitFlip_same] at this
    simp at this
  simp [ket_apply, hne] at h2

end PaperLib.Quantum
