module

public import PaperLib.InformationTheory.Quantum.PauliString
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Calderbank–Shor–Steane (CSS) Quantum Stabilizer Codes

This module formalizes binary Calderbank–Shor–Steane (CSS) parity-check pairs
`PaperLib.QuantumInformation.CSSParityPair`, the CSS orthogonality predicate
`CSSParityPair.IsCSS` ($H_X H_Z^{\mathsf{T}} = 0$ over $\mathbb{F}_2$), stabilizer generators
and codespaces on `QubitSpace n`, binary syndromes, stabilizer equivalence (`ZEquiv`, `XEquiv`),
logical operators (`IsLogicalZ`, `IsLogicalX`), code distances (`zDist`, `xDist`),
bounded-distance error correction (`zEquiv_of_zSyndrome_eq_of_add_lt`), Hilbert-space stabilizer
invariance (`pauliStringZ_toOp_eq_of_zEquiv`), and the `[[7, 1, 3]]` Steane code witness.

## Main declarations

- `PaperLib.QuantumInformation.CSSParityPair`,
  `PaperLib.QuantumInformation.CSSParityPair.IsCSS`: binary parity-check pair $(H_X, H_Z)$ and
  CSS orthogonality condition $H_X H_Z^{\mathsf{T}} = 0$.
- `PaperLib.QuantumInformation.CSSParityPair.xStab`,
  `PaperLib.QuantumInformation.CSSParityPair.zStab`,
  `PaperLib.QuantumInformation.CSSParityPair.StabilizedState`,
  `PaperLib.QuantumInformation.CSSParityPair.commutatorOp_xStab_zStab_eq_zero`: stabilizer
  generators as multi-qubit Pauli operators on `QubitSpace n` and their pairwise commutation.
- `PaperLib.QuantumInformation.inRowSpace`,
  `PaperLib.QuantumInformation.CSSParityPair.zSyndrome`,
  `PaperLib.QuantumInformation.CSSParityPair.xSyndrome`,
  `PaperLib.QuantumInformation.CSSParityPair.ZEquiv`,
  `PaperLib.QuantumInformation.CSSParityPair.XEquiv`,
  `PaperLib.QuantumInformation.CSSParityPair.pauliStringZ_toOp_eq_of_zEquiv`: binary row spaces,
  error syndromes, stabilizer equivalence, and codespace invariance under stabilizer-equivalent
  operators.
- `PaperLib.QuantumInformation.vecWeight`,
  `PaperLib.QuantumInformation.CSSParityPair.IsLogicalZ`,
  `PaperLib.QuantumInformation.CSSParityPair.IsLogicalX`,
  `PaperLib.QuantumInformation.CSSParityPair.zDist`,
  `PaperLib.QuantumInformation.CSSParityPair.xDist`,
  `PaperLib.QuantumInformation.CSSParityPair.zEquiv_of_zSyndrome_eq_of_add_lt`,
  `PaperLib.QuantumInformation.CSSParityPair.zEquiv_of_zSyndrome_eq_of_le_half_dist`: Hamming
  weight, nontrivial logical operators, minimum distances, and bounded-distance CSS decoding.
- `PaperLib.QuantumInformation.steane7Pair`, `PaperLib.QuantumInformation.steane7Pair_isCSS`,
  `PaperLib.QuantumInformation.steane7LogicalZ`,
  `PaperLib.QuantumInformation.steane7Pair_zDist`: `[[7, 1, 3]]` Steane CSS code witness.
-/

public section

namespace PaperLib.QuantumInformation

open _root_.QuantumInformation

private lemma zmod2_cases (b : ZMod 2) : b = 0 ∨ b = 1 := by
  fin_cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

section CSSDefs

/-- A binary Calderbank–Shor–Steane (CSS) parity-check pair $(H_X, H_Z)$ on $n$ physical qubits
with $m_X$ $X$-stabilizer checks and $m_Z$ $Z$-stabilizer checks. -/
@[ext]
structure CSSParityPair (n mx mz : ℕ) : Type where
  /-- Parity-check matrix whose rows generate the $X$-stabilizer checks. -/
  hx : Matrix (Fin mx) (Fin n) (ZMod 2)
  /-- Parity-check matrix whose rows generate the $Z$-stabilizer checks. -/
  hz : Matrix (Fin mz) (Fin n) (ZMod 2)

/-- CSS orthogonality condition $H_X H_Z^{\mathsf{T}} = 0$ over $\mathbb{F}_2$. -/
def CSSParityPair.IsCSS {n mx mz : ℕ} (C : CSSParityPair n mx mz) : Prop :=
  C.hx * C.hz.transpose = 0

/-- Characterization of `CSSParityPair.IsCSS`. -/
@[simp, grind =]
lemma CSSParityPair.isCSS_iff {n mx mz : ℕ} (C : CSSParityPair n mx mz) :
    C.IsCSS ↔ C.hx * C.hz.transpose = 0 := Iff.rfl

/-- Row-wise dot-product characterization of `CSSParityPair.IsCSS`. -/
lemma CSSParityPair.isCSS_iff_dotProduct {n mx mz : ℕ} (C : CSSParityPair n mx mz) :
    C.IsCSS ↔ ∀ (i : Fin mx) (j : Fin mz), C.hx i ⬝ᵥ C.hz j = 0 := by
  rw [CSSParityPair.isCSS_iff, ← Matrix.ext_iff]
  simp [Matrix.mul_apply, dotProduct]

/-- The $i$-th $X$-stabilizer generator $X(H_{X,i})$ of a CSS parity-check pair. -/
def CSSParityPair.xStab {n mx mz : ℕ} (C : CSSParityPair n mx mz) (i : Fin mx) :
    PauliString (Fin n) :=
  pauliStringX (C.hx i)

/-- The $j$-th $Z$-stabilizer generator $Z(H_{Z,j})$ of a CSS parity-check pair. -/
def CSSParityPair.zStab {n mx mz : ℕ} (C : CSSParityPair n mx mz) (j : Fin mz) :
    PauliString (Fin n) :=
  pauliStringZ (C.hz j)

@[simp, grind =]
lemma CSSParityPair.xStab_apply {n mx mz : ℕ} (C : CSSParityPair n mx mz) (i : Fin mx) :
    C.xStab i = pauliStringX (C.hx i) := by rfl

@[simp, grind =]
lemma CSSParityPair.zStab_apply {n mx mz : ℕ} (C : CSSParityPair n mx mz) (j : Fin mz) :
    C.zStab j = pauliStringZ (C.hz j) := by rfl

/-- In any CSS code, every $X$-stabilizer generator commutes with every $Z$-stabilizer generator as
unitary operators on `QubitSpace n`. -/
theorem CSSParityPair.commutatorOp_xStab_zStab_eq_zero {n mx mz : ℕ}
    {C : CSSParityPair n mx mz} (hC : C.IsCSS) (i : Fin mx) (j : Fin mz) :
    commutatorOp (C.xStab i).toOp (C.zStab j).toOp = 0 := by
  rw [commutatorOp_pauliString_toOp_eq_zero_iff, CSSParityPair.xStab_apply,
    CSSParityPair.zStab_apply, pauliCommutes_xString_zString_iff]
  exact (C.isCSS_iff_dotProduct).mp hC i j

/-- A state $\psi \in \mathrm{QubitSpace}(n)$ belongs to the CSS codespace iff every $X$- and
$Z$-stabilizer generator fixes $\psi$. -/
def CSSParityPair.StabilizedState {n mx mz : ℕ}
    (C : CSSParityPair n mx mz) (ψ : QubitSpace n) : Prop :=
  (∀ i : Fin mx, (C.xStab i).toOp ψ = ψ) ∧ (∀ j : Fin mz, (C.zStab j).toOp ψ = ψ)

@[grind =]
lemma CSSParityPair.stabilizedState_iff {n mx mz : ℕ}
    (C : CSSParityPair n mx mz) (ψ : QubitSpace n) :
    C.StabilizedState ψ ↔
      (∀ i : Fin mx, (C.xStab i).toOp ψ = ψ) ∧ (∀ j : Fin mz, (C.zStab j).toOp ψ = ψ) :=
  Iff.rfl

end CSSDefs

section SyndromesAndEquivalence

/-- Membership in the $\mathbb{F}_2$-row space of $H \in \mathbb{F}_2^{m \times n}$. -/
def inRowSpace {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) (v : Fin n → ZMod 2) : Prop :=
  ∃ c : Fin m → ZMod 2, H.transpose.mulVec c = v

/-- Definitional unfolding of `inRowSpace`. -/
lemma inRowSpace_def {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) (v : Fin n → ZMod 2) :
    inRowSpace H v ↔ ∃ c : Fin m → ZMod 2, H.transpose.mulVec c = v := Iff.rfl

@[simp]
lemma inRowSpace_zero {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) : inRowSpace H 0 :=
  ⟨0, by simp⟩

lemma inRowSpace_add {m n : ℕ} {H : Matrix (Fin m) (Fin n) (ZMod 2)}
    {u v : Fin n → ZMod 2} (hu : inRowSpace H u) (hv : inRowSpace H v) :
    inRowSpace H (u + v) := by
  obtain ⟨c₁, rfl⟩ := hu
  obtain ⟨c₂, rfl⟩ := hv
  exact ⟨c₁ + c₂, by simp [Matrix.mulVec_add]⟩

lemma inRowSpace_neg {m n : ℕ} {H : Matrix (Fin m) (Fin n) (ZMod 2)}
    {v : Fin n → ZMod 2} (hv : inRowSpace H v) : inRowSpace H (-v) := by
  obtain ⟨c, rfl⟩ := hv
  exact ⟨-c, by simp [Matrix.mulVec_neg]⟩

lemma inRowSpace_sub {m n : ℕ} {H : Matrix (Fin m) (Fin n) (ZMod 2)}
    {u v : Fin n → ZMod 2} (hu : inRowSpace H u) (hv : inRowSpace H v) :
    inRowSpace H (u - v) := by
  rw [sub_eq_add_neg]
  exact inRowSpace_add hu (inRowSpace_neg hv)

/-- The $X$-syndrome $s_Z(z) = H_X z \in \mathbb{F}_2^{m_X}$ of a pure Pauli-$Z$ error $Z(z)$. -/
def CSSParityPair.zSyndrome {n mx mz : ℕ}
    (C : CSSParityPair n mx mz) (z : Fin n → ZMod 2) : Fin mx → ZMod 2 :=
  C.hx.mulVec z

/-- The $Z$-syndrome $s_X(x) = H_Z x \in \mathbb{F}_2^{m_Z}$ of a pure Pauli-$X$ error $X(x)$. -/
def CSSParityPair.xSyndrome {n mx mz : ℕ}
    (C : CSSParityPair n mx mz) (x : Fin n → ZMod 2) : Fin mz → ZMod 2 :=
  C.hz.mulVec x

@[simp, grind =]
lemma CSSParityPair.zSyndrome_apply {n mx mz : ℕ}
    (C : CSSParityPair n mx mz) (z : Fin n → ZMod 2) :
    C.zSyndrome z = C.hx.mulVec z := by rfl

@[simp, grind =]
lemma CSSParityPair.xSyndrome_apply {n mx mz : ℕ}
    (C : CSSParityPair n mx mz) (x : Fin n → ZMod 2) :
    C.xSyndrome x = C.hz.mulVec x := by rfl

lemma CSSParityPair.zSyndrome_zero {n mx mz : ℕ} (C : CSSParityPair n mx mz) :
    C.zSyndrome 0 = 0 := by
  simp

lemma CSSParityPair.xSyndrome_zero {n mx mz : ℕ} (C : CSSParityPair n mx mz) :
    C.xSyndrome 0 = 0 := by
  simp

lemma CSSParityPair.zSyndrome_add {n mx mz : ℕ}
    (C : CSSParityPair n mx mz) (u v : Fin n → ZMod 2) :
    C.zSyndrome (u + v) = C.zSyndrome u + C.zSyndrome v := by
  simp [Matrix.mulVec_add]

lemma CSSParityPair.zSyndrome_sub {n mx mz : ℕ}
    (C : CSSParityPair n mx mz) (u v : Fin n → ZMod 2) :
    C.zSyndrome (u - v) = C.zSyndrome u - C.zSyndrome v := by
  simp [Matrix.mulVec_sub]

/-- Every $Z$-stabilizer element lies in the kernel of the $Z$-syndrome map $z \mapsto H_X z$. -/
lemma CSSParityPair.zSyndrome_eq_zero_of_inRowSpace {n mx mz : ℕ}
    {C : CSSParityPair n mx mz} (hC : C.IsCSS) {s : Fin n → ZMod 2}
    (hs : inRowSpace C.hz s) : C.zSyndrome s = 0 := by
  obtain ⟨c, rfl⟩ := hs
  rw [CSSParityPair.zSyndrome_apply, Matrix.mulVec_mulVec,
    (CSSParityPair.isCSS_iff C).mp hC, Matrix.zero_mulVec]

/-- Two pure Pauli-$Z$ strings $Z(z_1)$ and $Z(z_2)$ are $Z$-stabilizer equivalent iff
$z_1 - z_2 \in \mathrm{rowSpace}(H_Z)$. -/
def CSSParityPair.ZEquiv {n mx mz : ℕ}
    (C : CSSParityPair n mx mz) (z₁ z₂ : Fin n → ZMod 2) : Prop :=
  inRowSpace C.hz (z₁ - z₂)

/-- Two pure Pauli-$X$ strings $X(x_1)$ and $X(x_2)$ are $X$-stabilizer equivalent iff
$x_1 - x_2 \in \mathrm{rowSpace}(H_X)$. -/
def CSSParityPair.XEquiv {n mx mz : ℕ}
    (C : CSSParityPair n mx mz) (x₁ x₂ : Fin n → ZMod 2) : Prop :=
  inRowSpace C.hx (x₁ - x₂)

@[simp, grind =]
lemma CSSParityPair.zEquiv_iff {n mx mz : ℕ}
    (C : CSSParityPair n mx mz) (z₁ z₂ : Fin n → ZMod 2) :
    C.ZEquiv z₁ z₂ ↔ inRowSpace C.hz (z₁ - z₂) := Iff.rfl

@[simp, grind =]
lemma CSSParityPair.xEquiv_iff {n mx mz : ℕ}
    (C : CSSParityPair n mx mz) (x₁ x₂ : Fin n → ZMod 2) :
    C.XEquiv x₁ x₂ ↔ inRowSpace C.hx (x₁ - x₂) := Iff.rfl

lemma CSSParityPair.zEquiv_refl {n mx mz : ℕ}
    (C : CSSParityPair n mx mz) (z : Fin n → ZMod 2) : C.ZEquiv z z := by
  simp

lemma CSSParityPair.zEquiv_symm {n mx mz : ℕ}
    {C : CSSParityPair n mx mz} {z₁ z₂ : Fin n → ZMod 2} (h : C.ZEquiv z₁ z₂) :
    C.ZEquiv z₂ z₁ := by
  rw [CSSParityPair.zEquiv_iff, ← neg_sub]
  exact inRowSpace_neg h

lemma CSSParityPair.zEquiv_trans {n mx mz : ℕ}
    {C : CSSParityPair n mx mz} {z₁ z₂ z₃ : Fin n → ZMod 2}
    (h₁ : C.ZEquiv z₁ z₂) (h₂ : C.ZEquiv z₂ z₃) : C.ZEquiv z₁ z₃ := by
  have hsub : z₁ - z₃ = (z₁ - z₂) + (z₂ - z₃) := by ring
  rw [CSSParityPair.zEquiv_iff, hsub]
  exact inRowSpace_add h₁ h₂

/-- Stabilizer-equivalent $Z$-errors induce identical $X$-syndromes. -/
lemma CSSParityPair.zSyndrome_eq_of_zEquiv {n mx mz : ℕ}
    {C : CSSParityPair n mx mz} (hC : C.IsCSS) {z₁ z₂ : Fin n → ZMod 2}
    (h : C.ZEquiv z₁ z₂) : C.zSyndrome z₁ = C.zSyndrome z₂ := by
  rw [← sub_eq_zero, ← C.zSyndrome_sub]
  exact C.zSyndrome_eq_zero_of_inRowSpace hC h

private lemma pauliStringZ_mulVec_transpose_eq_self {n mx mz : ℕ}
    {C : CSSParityPair n mx mz} {ψ : QubitSpace n}
    (hψ : ∀ j : Fin mz, (C.zStab j).toOp ψ = ψ) (c : Fin mz → ZMod 2) :
    (pauliStringZ (C.hz.transpose.mulVec c)).toOp ψ = ψ := by
  let pref : Fin (mz + 1) → (Fin n → ZMod 2) :=
    Fin.induction 0 fun j acc ↦ acc + c j • C.hz j
  have hpref_fix : ∀ k : Fin (mz + 1), (pauliStringZ (pref k)).toOp ψ = ψ := by
    intro k
    induction k using Fin.induction with
    | zero => simp [pref]
    | succ j ih =>
      have hsucc : pref j.succ = pref j.castSucc + c j • C.hz j := by
        dsimp only [pref]; rw [Fin.induction_succ]
      rw [hsucc, ← pauliStringZ_toOp_comp, LinearMap.comp_apply]
      have hterm : (pauliStringZ (c j • C.hz j)).toOp ψ = ψ := by
        rcases zmod2_cases (c j) with hj | hj
        · simp [hj]
        · simpa [hj] using hψ j
      rw [hterm, ih]
  have hlast : pref (Fin.last mz) = C.hz.transpose.mulVec c := by
    ext i
    have hsum : ∀ k : Fin (mz + 1),
        pref k i = ∑ j ∈ Finset.univ.filter (fun j : Fin mz ↦ j.val < k.val),
          C.hz j i * c j := by
      intro k
      induction k using Fin.induction with
      | zero => simp [pref]
      | succ j ih =>
        have hsucc : pref j.succ = pref j.castSucc + c j • C.hz j := by
          dsimp only [pref]; rw [Fin.induction_succ]
        have hfilt : (Finset.univ.filter fun m : Fin mz ↦ m.val < j.succ.val) =
            insert j (Finset.univ.filter fun m : Fin mz ↦ m.val < j.castSucc.val) := by
          ext m
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ,
            Fin.val_castSucc, Finset.mem_insert, Fin.ext_iff]
          omega
        have hnot : j ∉ Finset.univ.filter fun m : Fin mz ↦ m.val < j.castSucc.val := by
          simp
        rw [hsucc, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ih, hfilt, Finset.sum_insert hnot]
        ring
    rw [hsum (Fin.last mz), Matrix.mulVec_apply]
    have huniv : (Finset.univ.filter fun j : Fin mz ↦ j.val < (Fin.last mz).val) =
        Finset.univ := by
      ext j
      simp
    rw [huniv]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Matrix.transpose_apply]
  rw [← hlast]
  exact hpref_fix (Fin.last mz)

/-- **Hilbert-Space Stabilizer Equivalence Theorem**: on any stabilized state $\psi$ of a CSS
code, $Z$-stabilizer-equivalent Pauli-$Z$ strings act identically on `QubitSpace n`. -/
theorem CSSParityPair.pauliStringZ_toOp_eq_of_zEquiv {n mx mz : ℕ}
    {C : CSSParityPair n mx mz} {ψ : QubitSpace n} (hψ : C.StabilizedState ψ)
    {z₁ z₂ : Fin n → ZMod 2} (hz : C.ZEquiv z₁ z₂) :
    (pauliStringZ z₁).toOp ψ = (pauliStringZ z₂).toOp ψ := by
  obtain ⟨c, hc⟩ := hz
  have hz1 : z₁ = z₂ + (z₁ - z₂) := by ring
  rw [hz1, ← pauliStringZ_toOp_comp, LinearMap.comp_apply, ← hc,
    pauliStringZ_mulVec_transpose_eq_self hψ.2 c]

end SyndromesAndEquivalence

section DistanceAndBoundedDecoding

/-- Binary Hamming weight $|\{i \in \mathrm{Fin}\,n : v_i \ne 0\}|$ of $v \in \mathbb{F}_2^n$. -/
def vecWeight {n : ℕ} (v : Fin n → ZMod 2) : ℕ :=
  (Finset.univ.filter fun i ↦ v i ≠ 0).card

/-- Definitional unfolding of `vecWeight`. -/
lemma vecWeight_def {n : ℕ} (v : Fin n → ZMod 2) :
    vecWeight v = (Finset.univ.filter fun i ↦ v i ≠ 0).card := by rfl

@[simp]
lemma vecWeight_zero (n : ℕ) : vecWeight (0 : Fin n → ZMod 2) = 0 := by
  simp [vecWeight_def]

lemma vecWeight_add_le {n : ℕ} (u v : Fin n → ZMod 2) :
    vecWeight (u + v) ≤ vecWeight u + vecWeight v := by
  rw [vecWeight_def, vecWeight_def, vecWeight_def]
  have hsub : (Finset.univ.filter fun i ↦ (u + v) i ≠ 0) ⊆
      (Finset.univ.filter fun i ↦ u i ≠ 0) ∪ (Finset.univ.filter fun i ↦ v i ≠ 0) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply, Finset.mem_union]
      at hi ⊢
    by_contra hnone
    push Not at hnone
    exact hi (by rw [hnone.1, hnone.2, add_zero])
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

@[simp]
lemma vecWeight_neg {n : ℕ} (v : Fin n → ZMod 2) : vecWeight (-v) = vecWeight v := by
  simp [vecWeight_def]

lemma vecWeight_sub_le {n : ℕ} (u v : Fin n → ZMod 2) :
    vecWeight (u - v) ≤ vecWeight u + vecWeight v := by
  rw [sub_eq_add_neg]
  exact (vecWeight_add_le u (-v)).trans_eq (by rw [vecWeight_neg])

/-- Exact agreement between `pauliWeight (pauliStringZ z)` and `vecWeight z`. -/
@[simp]
lemma pauliWeight_pauliStringZ {n : ℕ} (z : Fin n → ZMod 2) :
    pauliWeight (pauliStringZ z) = vecWeight z := by
  rw [pauliWeight_def, vecWeight_def]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, pauliStringZ_apply_eq_ite]
  split_ifs with h
  · simp [h]
  · simp [h]

/-- A vector $z \in \mathbb{F}_2^n$ defines a nontrivial logical $Z$ operator iff $H_X z = 0$ and
$z \notin \mathrm{rowSpace}(H_Z)$. -/
def CSSParityPair.IsLogicalZ {n mx mz : ℕ}
    (C : CSSParityPair n mx mz) (z : Fin n → ZMod 2) : Prop :=
  C.zSyndrome z = 0 ∧ ¬ inRowSpace C.hz z

/-- A vector $x \in \mathbb{F}_2^n$ defines a nontrivial logical $X$ operator iff $H_Z x = 0$ and
$x \notin \mathrm{rowSpace}(H_X)$. -/
def CSSParityPair.IsLogicalX {n mx mz : ℕ}
    (C : CSSParityPair n mx mz) (x : Fin n → ZMod 2) : Prop :=
  C.xSyndrome x = 0 ∧ ¬ inRowSpace C.hx x

@[simp, grind =]
lemma CSSParityPair.isLogicalZ_iff {n mx mz : ℕ}
    (C : CSSParityPair n mx mz) (z : Fin n → ZMod 2) :
    C.IsLogicalZ z ↔ C.zSyndrome z = 0 ∧ ¬ inRowSpace C.hz z := Iff.rfl

@[simp, grind =]
lemma CSSParityPair.isLogicalX_iff {n mx mz : ℕ}
    (C : CSSParityPair n mx mz) (x : Fin n → ZMod 2) :
    C.IsLogicalX x ↔ C.xSyndrome x = 0 ∧ ¬ inRowSpace C.hx x := Iff.rfl

/-- Minimum $Z$-distance $d_Z(C) = \min \{ w(z) : H_X z = 0,\ z \notin \mathrm{rowSpace}(H_Z) \}$.
-/
noncomputable def CSSParityPair.zDist {n mx mz : ℕ} (C : CSSParityPair n mx mz) : ℕ :=
  sInf {w : ℕ | ∃ z : Fin n → ZMod 2, C.IsLogicalZ z ∧ vecWeight z = w}

/-- Minimum $X$-distance $d_X(C) = \min \{ w(x) : H_Z x = 0,\ x \notin \mathrm{rowSpace}(H_X) \}$.
-/
noncomputable def CSSParityPair.xDist {n mx mz : ℕ} (C : CSSParityPair n mx mz) : ℕ :=
  sInf {w : ℕ | ∃ x : Fin n → ZMod 2, C.IsLogicalX x ∧ vecWeight x = w}

lemma CSSParityPair.zDist_le_of_isLogicalZ {n mx mz : ℕ}
    {C : CSSParityPair n mx mz} {z : Fin n → ZMod 2} (hz : C.IsLogicalZ z) :
    C.zDist ≤ vecWeight z :=
  Nat.sInf_le ⟨z, hz, rfl⟩

lemma CSSParityPair.le_zDist_of_forall_isLogicalZ {n mx mz : ℕ}
    (C : CSSParityPair n mx mz) (hne : ∃ z : Fin n → ZMod 2, C.IsLogicalZ z) {d : ℕ}
    (hd : ∀ z : Fin n → ZMod 2, C.IsLogicalZ z → d ≤ vecWeight z) :
    d ≤ C.zDist := by
  obtain ⟨z₀, hz₀⟩ := hne
  exact le_csInf ⟨vecWeight z₀, z₀, hz₀, rfl⟩ fun w ⟨z, hz, hw⟩ ↦ hw ▸ hd z hz

/-- **Bounded-Distance CSS Error-Correction Theorem**: if an error $e$ and recovery $r$ produce
identical $X$-syndromes and satisfy $w(e) + w(r) < d_Z(C)$, then $e$ and $r$ are $Z$-stabilizer
equivalent. -/
theorem CSSParityPair.zEquiv_of_zSyndrome_eq_of_add_lt {n mx mz : ℕ}
    {C : CSSParityPair n mx mz} {e r : Fin n → ZMod 2}
    (hsyn : C.zSyndrome r = C.zSyndrome e)
    (hwt : vecWeight e + vecWeight r < C.zDist) :
    C.ZEquiv e r := by
  by_contra hne
  have hsyn_sub : C.zSyndrome (e - r) = 0 := by
    rw [C.zSyndrome_sub, hsyn, sub_self]
  have hlog : C.IsLogicalZ (e - r) := ⟨hsyn_sub, hne⟩
  have hle : C.zDist ≤ vecWeight (e - r) := C.zDist_le_of_isLogicalZ hlog
  have htri : vecWeight (e - r) ≤ vecWeight e + vecWeight r := vecWeight_sub_le e r
  omega

/-- **Half-Distance CSS Error-Correction Corollary**: when $2t + 1 \le d_Z(C)$, any recovery $r$ of
weight $\le t$ matching the syndrome of a channel error $e$ of weight $\le t$ is $Z$-stabilizer
equivalent to $e$ (and acts identically on every stabilized code state). -/
theorem CSSParityPair.zEquiv_of_zSyndrome_eq_of_le_half_dist {n mx mz : ℕ}
    {C : CSSParityPair n mx mz} {t : ℕ} {e r : Fin n → ZMod 2}
    (ht : 2 * t + 1 ≤ C.zDist) (he : vecWeight e ≤ t) (hr : vecWeight r ≤ t)
    (hsyn : C.zSyndrome r = C.zSyndrome e) :
    C.ZEquiv e r :=
  C.zEquiv_of_zSyndrome_eq_of_add_lt hsyn (by omega)

end DistanceAndBoundedDecoding

section SteaneWitness

/-- Parity-check pair of the `[[7, 1, 3]]` Steane CSS quantum error-correcting code. -/
@[expose]
def steane7Pair : CSSParityPair 7 3 3 where
  hx := Matrix.of fun (i : Fin 3) (j : Fin 7) ↦
    if ((j.val + 1) / 2 ^ i.val) % 2 = 1 then 1 else 0
  hz := Matrix.of fun (i : Fin 3) (j : Fin 7) ↦
    if ((j.val + 1) / 2 ^ i.val) % 2 = 1 then 1 else 0

/-- The `[[7, 1, 3]]` Steane code satisfies the CSS orthogonality condition
$H_X H_Z^{\mathsf{T}} = 0$. -/
theorem steane7Pair_isCSS : steane7Pair.IsCSS := by
  rw [CSSParityPair.isCSS_iff_dotProduct]
  decide

/-- Weight-$3$ logical $Z$ operator $(1, 1, 1, 0, 0, 0, 0)$ of the `[[7, 1, 3]]` Steane code. -/
@[expose]
def steane7LogicalZ : Fin 7 → ZMod 2 :=
  fun j ↦ if j.val < 3 then 1 else 0

private lemma steane7_inRowSpace_card_four {v : Fin 7 → ZMod 2}
    (hv : inRowSpace steane7Pair.hz v) : v = 0 ∨ vecWeight v = 4 := by
  obtain ⟨c, rfl⟩ := hv
  set c₀ := c 0
  set c₁ := c 1
  set c₂ := c 2
  have hc_eq : steane7Pair.hz.transpose.mulVec c =
      c₀ • steane7Pair.hz 0 + c₁ • steane7Pair.hz 1 + c₂ • steane7Pair.hz 2 := by
    ext j
    simp [steane7Pair, Matrix.mulVec_apply, dotProduct, Fin.sum_univ_three, c₀, c₁, c₂]
  rw [hc_eq]
  rcases zmod2_cases c₀ with h₀ | h₀ <;>
    rcases zmod2_cases c₁ with h₁ | h₁ <;>
    rcases zmod2_cases c₂ with h₂ | h₂
  · left; simp [h₀, h₁, h₂]
  all_goals
    right
    rw [h₀, h₁, h₂]
    decide

/-- `steane7LogicalZ` is a nontrivial logical $Z$ operator of weight $3$ on `steane7Pair`. -/
theorem isLogicalZ_steane7LogicalZ :
    steane7Pair.IsLogicalZ steane7LogicalZ ∧ vecWeight steane7LogicalZ = 3 := by
  refine ⟨⟨?_, ?_⟩, by decide⟩
  · decide
  · intro hin
    rcases steane7_inRowSpace_card_four hin with h0 | h4
    · exact absurd h0 (by decide)
    · have h3 : vecWeight steane7LogicalZ = 3 := by decide
      omega

private lemma steane7_col_ne_zero (a : Fin 7) :
    ∃ i : Fin 3, steane7Pair.hx i a ≠ 0 := by
  revert a
  decide

private lemma steane7_col_add_ne_zero (a b : Fin 7) (hab : a ≠ b) :
    ∃ i : Fin 3, steane7Pair.hx i a + steane7Pair.hx i b ≠ 0 := by
  revert a b
  decide

private lemma steane7_syndrome_ne_zero_of_weight_one_or_two {z : Fin 7 → ZMod 2}
    (h12 : vecWeight z = 1 ∨ vecWeight z = 2) : steane7Pair.zSyndrome z ≠ 0 := by
  let S : Finset (Fin 7) := Finset.univ.filter fun i ↦ z i ≠ 0
  have hz_single : ∀ i : Fin 7, z i ≠ 0 → z i = 1 := fun i hi ↦
    (zmod2_cases (z i)).resolve_left hi
  have hz_zero : ∀ i : Fin 7, i ∉ S → z i = 0 := fun i hi ↦ by
    by_contra hne
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
  rcases h12 with h1 | h2
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
    have haS : a ∈ S := by dsimp only [S]; rw [ha]; exact Finset.mem_singleton_self a
    have hza : z a = 1 := hz_single a (Finset.mem_filter.mp haS).2
    obtain ⟨i, hi⟩ := steane7_col_ne_zero a
    intro h0
    have hentry : steane7Pair.zSyndrome z i = 0 := congrFun h0 i
    have hsum : steane7Pair.zSyndrome z i = steane7Pair.hx i a := by
      rw [CSSParityPair.zSyndrome_apply, Matrix.mulVec_apply, dotProduct,
        Finset.sum_eq_single a]
      · simp [hza]
      · intro j _ hja
        have hjnot : j ∉ S := by dsimp only [S]; rw [ha, Finset.mem_singleton]; exact hja
        simp [hz_zero j hjnot]
      · simp
    exact hi (hsum ▸ hentry)
  · obtain ⟨a, b, hab, hab_eq⟩ := Finset.card_eq_two.mp h2
    have haS : a ∈ S := by dsimp only [S]; rw [hab_eq]; exact Finset.mem_insert_self a {b}
    have hbS : b ∈ S := by
      dsimp only [S]; rw [hab_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    have hza : z a = 1 := hz_single a (Finset.mem_filter.mp haS).2
    have hzb : z b = 1 := hz_single b (Finset.mem_filter.mp hbS).2
    obtain ⟨i, hi⟩ := steane7_col_add_ne_zero a b hab
    intro h0
    have hentry : steane7Pair.zSyndrome z i = 0 := congrFun h0 i
    have hsum : steane7Pair.zSyndrome z i = steane7Pair.hx i a + steane7Pair.hx i b := by
      rw [CSSParityPair.zSyndrome_apply, Matrix.mulVec_apply, dotProduct,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ a),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
      have hrest : ∑ x ∈ (Finset.univ.erase a).erase b, steane7Pair.hx i x * z x = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hjb : j ≠ b := (Finset.mem_erase.mp hj).1
        have hja : j ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        have hjnot : j ∉ S := by
          dsimp only [S]
          rw [hab_eq, Finset.mem_insert, Finset.mem_singleton]
          exact not_or.mpr ⟨hja, hjb⟩
        simp [hz_zero j hjnot]
      simp [hza, hzb, hrest]
    exact hi (hsum ▸ hentry)

/-- The `[[7, 1, 3]]` Steane code has exact $Z$-distance $d_Z = 3$. -/
theorem steane7Pair_zDist : steane7Pair.zDist = 3 := by
  refine le_antisymm ?_ ?_
  · calc
      steane7Pair.zDist ≤ vecWeight steane7LogicalZ :=
        steane7Pair.zDist_le_of_isLogicalZ isLogicalZ_steane7LogicalZ.1
      _ = 3 := isLogicalZ_steane7LogicalZ.2
  · refine steane7Pair.le_zDist_of_forall_isLogicalZ
      ⟨steane7LogicalZ, isLogicalZ_steane7LogicalZ.1⟩ fun z hz ↦ ?_
    by_contra hlt
    have hlt3 : vecWeight z < 3 := by omega
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt3 with hlt2 | h2
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hlt2 with h0 | h1
      · have hw0 : vecWeight z = 0 := by omega
        have hz0 : z = 0 := by
          ext i
          by_contra hi
          have hpos : 0 < vecWeight z :=
            Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
          omega
        exact hz.2 (hz0 ▸ inRowSpace_zero steane7Pair.hz)
      · exact steane7_syndrome_ne_zero_of_weight_one_or_two (Or.inl h1) hz.1
    · exact steane7_syndrome_ne_zero_of_weight_one_or_two (Or.inr h2) hz.1

/-- Non-vacuity witness: `steane7Pair` is a valid CSS code of distance $3$ correcting every
single-qubit $Z$ error on `QubitSpace 7`. -/
theorem steane7Pair_corrects_single_zError
    {e r : Fin 7 → ZMod 2} (he : vecWeight e ≤ 1) (hr : vecWeight r ≤ 1)
    (hsyn : steane7Pair.zSyndrome r = steane7Pair.zSyndrome e)
    {ψ : QubitSpace 7} (hψ : steane7Pair.StabilizedState ψ) :
    steane7Pair.IsCSS ∧ steane7Pair.ZEquiv e r ∧
      (pauliStringZ e).toOp ψ = (pauliStringZ r).toOp ψ := by
  have heq : steane7Pair.ZEquiv e r :=
    steane7Pair.zEquiv_of_zSyndrome_eq_of_le_half_dist (t := 1)
      (by rw [steane7Pair_zDist]) he hr hsyn
  exact ⟨steane7Pair_isCSS, heq, steane7Pair.pauliStringZ_toOp_eq_of_zEquiv hψ heq⟩

end SteaneWitness

end PaperLib.QuantumInformation
