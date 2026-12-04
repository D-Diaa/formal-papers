module

public import PaperLib.NumberTheory.ChiralDeRham.SuperVertex

/-!
# Canonical Bosonic–Fermionic Ghost Pairings and Sharp OPEs

This module develops the mode-algebraic axioms and sharp operator product expansion (OPE) pole
bounds for the Malikov–Schechtman–Vaintrob (MSV) bosonic `βγ` and fermionic `bc` ghost systems over
an arbitrary commutative ring `R`:
1. **`VertexOperator.IsBetaGammaBcPairing`**: canonical Heisenberg/Weyl bosonic commutation
   relations `[a_i[[m]], b^j[[n]]] = δ_{i, j} δ_{m + n, -1}`, square-zero Clifford/Grassmann
   fermionic anticommutation relations `{φ_i[[m]], ψ^j[[n]]}_+ = δ_{i, j} δ_{m + n, -1}`, and mutual
   commutation of bosonic and fermionic modes without requiring `[DecidableEq ι]`.
2. **Sharp locality and `(1, 1)`-super-locality pole bounds**: order-`0` mutual locality or
   `(1, 1)`-super-locality for all non-conjugate and off-diagonal pairs, order-`1` locality for
   `(a i, b j)` and `(1, 1)`-super-locality for `(φ i, ψ j)`, and non-order-`0` sharpness on any
   nontrivial module `V`.
3. **Singular OPE residues and negative witness**: exact diagonal `0`-th (super-)residue products
   equal to `constField 1`, vanishing of off-diagonal and higher (`k ≥ 1`) residue products, and
   `not_isBetaGammaBcPairing_zero` on nontrivial modules and nonempty index types.

## Main declarations

- `VertexOperator.IsBetaGammaBcPairing`, `VertexOperator.isBetaGammaBcPairing_iff`: bosonic–
  fermionic `βγ`–`bc` ghost pairing axioms and explicit characterization.
- `VertexOperator.isLocalOfOrder_a_b_one`, `VertexOperator.not_isLocalOfOrder_a_b_zero`,
  `VertexOperator.isSuperLocalOfOrder_φ_ψ_one`, `VertexOperator.not_isSuperLocalOfOrder_φ_ψ_zero`:
  sharp order-`1` locality and `(1, 1)`-super-locality pole bounds.
- `VertexOperator.nonnegResidueProduct_zero_a_b_same`,
  `VertexOperator.superResidueProduct_zero_φ_ψ_same`,
  `VertexOperator.nonnegResidueProduct_a_b_eq_zero_of_one_le`,
  `VertexOperator.superResidueProduct_φ_ψ_eq_zero_of_one_le`: singular OPE residues and higher
  residue vanishing.
- `VertexOperator.not_isBetaGammaBcPairing_zero`: negative witness for the zero field quadruple.
-/

@[expose] public section

noncomputable section

open Finset
open scoped VertexOperator

namespace VertexOperator

private theorem one_end_ne_zero (R V : Type*) [Semiring R] [AddCommMonoid V] [Module R V]
    [Nontrivial V] : (1 : Module.End R V) ≠ 0 := fun h1 ↦ by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  exact hv (by simpa using LinearMap.congr_fun h1 v)

/-! ### Canonical bosonic–fermionic ghost pairings and sharp OPEs -/

/-- A **bosonic–fermionic (`βγ`–`bc`) ghost pairing** on `ι`-indexed vertex operator families
`a, b, φ, ψ : ι → VertexOperator R V`: `(a, b)` satisfy canonical Heisenberg/Weyl bosonic mode
commutation relations `[a_i[[m]], b^j[[n]]] = δ_{i, j} δ_{m + n, -1}`, `(φ, ψ)` satisfy square-zero
Clifford/Grassmann mode anticommutation relations
`{φ_i[[m]], ψ^j[[n]]}_+ = δ_{i, j} δ_{m + n, -1}`, and all bosonic modes commute with all
fermionic modes. -/
class IsBetaGammaBcPairing {R V ι : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (a b φ ψ : ι → VertexOperator R V) : Prop where
  /-- Bosonic momentum modes `a_i[[m]]` and `a_j[[n]]` commute. -/
  comm_a_a : ∀ (i j : ι) (m n : ℤ), (a i)[[m]] * (a j)[[n]] - (a j)[[n]] * (a i)[[m]] = 0
  /-- Bosonic coordinate modes `b^i[[m]]` and `b^j[[n]]` commute. -/
  comm_b_b : ∀ (i j : ι) (m n : ℤ), (b i)[[m]] * (b j)[[n]] - (b j)[[n]] * (b i)[[m]] = 0
  /-- Diagonal bosonic Weyl pairing `[a_i[[m]], b^i[[n]]] = δ_{m + n, -1}`. -/
  comm_a_b_same :
    ∀ (i : ι) (m n : ℤ), (a i)[[m]] * (b i)[[n]] - (b i)[[n]] * (a i)[[m]] =
      if m + n = -1 then 1 else 0
  /-- Off-diagonal bosonic modes `a_i[[m]]` and `b^j[[n]]` (`i ≠ j`) commute. -/
  comm_a_b_ne :
    ∀ {i j : ι}, i ≠ j → ∀ (m n : ℤ), (a i)[[m]] * (b j)[[n]] - (b j)[[n]] * (a i)[[m]] = 0
  /-- Every fermionic mode `φ_i[[m]]` is square-zero. -/
  φ_sq : ∀ (i : ι) (m : ℤ), (φ i)[[m]] * (φ i)[[m]] = 0
  /-- Every fermionic mode `ψ^i[[m]]` is square-zero. -/
  ψ_sq : ∀ (i : ι) (m : ℤ), (ψ i)[[m]] * (ψ i)[[m]] = 0
  /-- Fermionic contraction modes `φ_i[[m]]` and `φ_j[[n]]` anticommute. -/
  anticomm_φ_φ : ∀ (i j : ι) (m n : ℤ), (φ i)[[m]] * (φ j)[[n]] + (φ j)[[n]] * (φ i)[[m]] = 0
  /-- Fermionic differential modes `ψ^i[[m]]` and `ψ^j[[n]]` anticommute. -/
  anticomm_ψ_ψ : ∀ (i j : ι) (m n : ℤ), (ψ i)[[m]] * (ψ j)[[n]] + (ψ j)[[n]] * (ψ i)[[m]] = 0
  /-- Diagonal fermionic Clifford pairing `{φ_i[[m]], ψ^i[[n]]}_+ = δ_{m + n, -1}`. -/
  anticomm_φ_ψ_same :
    ∀ (i : ι) (m n : ℤ), (φ i)[[m]] * (ψ i)[[n]] + (ψ i)[[n]] * (φ i)[[m]] =
      if m + n = -1 then 1 else 0
  /-- Off-diagonal fermionic modes `φ_i[[m]]` and `ψ^j[[n]]` (`i ≠ j`) anticommute. -/
  anticomm_φ_ψ_ne :
    ∀ {i j : ι}, i ≠ j → ∀ (m n : ℤ), (φ i)[[m]] * (ψ j)[[n]] + (ψ j)[[n]] * (φ i)[[m]] = 0
  /-- Bosonic `a_i[[m]]` and fermionic `φ_j[[n]]` commute. -/
  comm_a_φ : ∀ (i j : ι) (m n : ℤ), (a i)[[m]] * (φ j)[[n]] - (φ j)[[n]] * (a i)[[m]] = 0
  /-- Bosonic `a_i[[m]]` and fermionic `ψ^j[[n]]` commute. -/
  comm_a_ψ : ∀ (i j : ι) (m n : ℤ), (a i)[[m]] * (ψ j)[[n]] - (ψ j)[[n]] * (a i)[[m]] = 0
  /-- Bosonic `b^i[[m]]` and fermionic `φ_j[[n]]` commute. -/
  comm_b_φ : ∀ (i j : ι) (m n : ℤ), (b i)[[m]] * (φ j)[[n]] - (φ j)[[n]] * (b i)[[m]] = 0
  /-- Bosonic `b^i[[m]]` and fermionic `ψ^j[[n]]` commute. -/
  comm_b_ψ : ∀ (i j : ι) (m n : ℤ), (b i)[[m]] * (ψ j)[[n]] - (ψ j)[[n]] * (b i)[[m]] = 0

section PairingOPE
variable {R V ι : Type*} [CommRing R] [AddCommGroup V] [Module R V]
variable {a b φ ψ : ι → VertexOperator R V}

/-- Explicit characterization of `IsBetaGammaBcPairing` in terms of its 14 mode identities over a
commutative ring `R`, an `R`-module `V`, and an index type `ι`. -/
@[grind =] theorem isBetaGammaBcPairing_iff :
    IsBetaGammaBcPairing a b φ ψ ↔
      (∀ (i j : ι) (m n : ℤ), (a i)[[m]] * (a j)[[n]] - (a j)[[n]] * (a i)[[m]] = 0) ∧
      (∀ (i j : ι) (m n : ℤ), (b i)[[m]] * (b j)[[n]] - (b j)[[n]] * (b i)[[m]] = 0) ∧
      (∀ (i : ι) (m n : ℤ), (a i)[[m]] * (b i)[[n]] - (b i)[[n]] * (a i)[[m]] =
        if m + n = -1 then 1 else 0) ∧
      (∀ {i j : ι}, i ≠ j → ∀ (m n : ℤ), (a i)[[m]] * (b j)[[n]] - (b j)[[n]] * (a i)[[m]] = 0) ∧
      (∀ (i : ι) (m : ℤ), (φ i)[[m]] * (φ i)[[m]] = 0) ∧
      (∀ (i : ι) (m : ℤ), (ψ i)[[m]] * (ψ i)[[m]] = 0) ∧
      (∀ (i j : ι) (m n : ℤ), (φ i)[[m]] * (φ j)[[n]] + (φ j)[[n]] * (φ i)[[m]] = 0) ∧
      (∀ (i j : ι) (m n : ℤ), (ψ i)[[m]] * (ψ j)[[n]] + (ψ j)[[n]] * (ψ i)[[m]] = 0) ∧
      (∀ (i : ι) (m n : ℤ), (φ i)[[m]] * (ψ i)[[n]] + (ψ i)[[n]] * (φ i)[[m]] =
        if m + n = -1 then 1 else 0) ∧
      (∀ {i j : ι}, i ≠ j → ∀ (m n : ℤ), (φ i)[[m]] * (ψ j)[[n]] + (ψ j)[[n]] * (φ i)[[m]] = 0) ∧
      (∀ (i j : ι) (m n : ℤ), (a i)[[m]] * (φ j)[[n]] - (φ j)[[n]] * (a i)[[m]] = 0) ∧
      (∀ (i j : ι) (m n : ℤ), (a i)[[m]] * (ψ j)[[n]] - (ψ j)[[n]] * (a i)[[m]] = 0) ∧
      (∀ (i j : ι) (m n : ℤ), (b i)[[m]] * (φ j)[[n]] - (φ j)[[n]] * (b i)[[m]] = 0) ∧
      (∀ (i j : ι) (m n : ℤ), (b i)[[m]] * (ψ j)[[n]] - (ψ j)[[n]] * (b i)[[m]] = 0) :=
  ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ ↦
     ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ ↦
     ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩⟩

section WithPairing
variable [IsBetaGammaBcPairing a b φ ψ]

private theorem isLocalOfOrder_zero_of_comm {A B : VertexOperator R V}
    (h : ∀ m n : ℤ, A[[m]] * B[[n]] - B[[n]] * A[[m]] = 0) : A.IsLocalOfOrder B 0 :=
  isLocalOfOrder_iff.mpr fun m n ↦ by simp [h]

private theorem isSuperLocalOfOrder_zero_of_anticomm {A B : VertexOperator R V}
    (h : ∀ m n : ℤ, A[[m]] * B[[n]] + B[[n]] * A[[m]] = 0) : A.IsSuperLocalOfOrder 1 1 B 0 :=
  isSuperLocalOfOrder_one_one_iff.mpr fun m n ↦ by simp [h]

include b φ ψ in
/-- Any two bosonic `a`-fields in a `βγ`–`bc` ghost pairing are mutually local of order `0`. -/
theorem isLocalOfOrder_a_a_zero (i j : ι) : (a i).IsLocalOfOrder (a j) 0 :=
  isLocalOfOrder_zero_of_comm (IsBetaGammaBcPairing.comm_a_a (b := b) (φ := φ) (ψ := ψ) i j)

include a φ ψ in
/-- Any two bosonic `b`-fields in a `βγ`–`bc` ghost pairing are mutually local of order `0`. -/
theorem isLocalOfOrder_b_b_zero (i j : ι) : (b i).IsLocalOfOrder (b j) 0 :=
  isLocalOfOrder_zero_of_comm (IsBetaGammaBcPairing.comm_b_b (a := a) (φ := φ) (ψ := ψ) i j)

include a b ψ in
/-- Any two fermionic `φ`-fields in a `βγ`–`bc` ghost pairing are `(1, 1)`-super-local of order
`0`. -/
theorem isSuperLocalOfOrder_φ_φ_zero (i j : ι) : (φ i).IsSuperLocalOfOrder 1 1 (φ j) 0 :=
  isSuperLocalOfOrder_zero_of_anticomm
    (IsBetaGammaBcPairing.anticomm_φ_φ (a := a) (b := b) (ψ := ψ) i j)

include a b φ in
/-- Any two fermionic `ψ`-fields in a `βγ`–`bc` ghost pairing are `(1, 1)`-super-local of order
`0`. -/
theorem isSuperLocalOfOrder_ψ_ψ_zero (i j : ι) : (ψ i).IsSuperLocalOfOrder 1 1 (ψ j) 0 :=
  isSuperLocalOfOrder_zero_of_anticomm
    (IsBetaGammaBcPairing.anticomm_ψ_ψ (a := a) (b := b) (φ := φ) i j)

include b ψ in
/-- Every bosonic `a`-field and fermionic `φ`-field in a `βγ`–`bc` ghost pairing are mutually
local of order `0`. -/
theorem isLocalOfOrder_a_φ_zero (i j : ι) : (a i).IsLocalOfOrder (φ j) 0 :=
  isLocalOfOrder_zero_of_comm (IsBetaGammaBcPairing.comm_a_φ (b := b) (ψ := ψ) i j)

include b φ in
/-- Every bosonic `a`-field and fermionic `ψ`-field in a `βγ`–`bc` ghost pairing are mutually
local of order `0`. -/
theorem isLocalOfOrder_a_ψ_zero (i j : ι) : (a i).IsLocalOfOrder (ψ j) 0 :=
  isLocalOfOrder_zero_of_comm (IsBetaGammaBcPairing.comm_a_ψ (b := b) (φ := φ) i j)

include a ψ in
/-- Every bosonic `b`-field and fermionic `φ`-field in a `βγ`–`bc` ghost pairing are mutually
local of order `0`. -/
theorem isLocalOfOrder_b_φ_zero (i j : ι) : (b i).IsLocalOfOrder (φ j) 0 :=
  isLocalOfOrder_zero_of_comm (IsBetaGammaBcPairing.comm_b_φ (a := a) (ψ := ψ) i j)

include a φ in
/-- Every bosonic `b`-field and fermionic `ψ`-field in a `βγ`–`bc` ghost pairing are mutually
local of order `0`. -/
theorem isLocalOfOrder_b_ψ_zero (i j : ι) : (b i).IsLocalOfOrder (ψ j) 0 :=
  isLocalOfOrder_zero_of_comm (IsBetaGammaBcPairing.comm_b_ψ (a := a) (φ := φ) i j)

include φ ψ in
/-- Off-diagonal bosonic fields `a i` and `b j` (`i ≠ j`) in a `βγ`–`bc` ghost pairing are local
of order `0`. -/
theorem isLocalOfOrder_a_b_zero_of_ne {i j : ι} (hij : i ≠ j) : (a i).IsLocalOfOrder (b j) 0 :=
  isLocalOfOrder_zero_of_comm (IsBetaGammaBcPairing.comm_a_b_ne (φ := φ) (ψ := ψ) hij)

include φ ψ in
/-- Every bosonic pair `(a i, b j)` in a `βγ`–`bc` ghost pairing is mutually local of order `1`. -/
theorem isLocalOfOrder_a_b_one (i j : ι) : (a i).IsLocalOfOrder (b j) 1 := by
  classical
  by_cases hij : i = j
  · subst hij
    rw [isLocalOfOrder_iff]; intro m n
    rw [sum_antidiagonal_choose_succ_nsmul
      (fun x y ↦ (-1 : ℤ) ^ y •
        ((a i)[[m + x]] * (b i)[[n + y]] - (b i)[[n + y]] * (a i)[[m + x]])) 0]
    simp only [HasAntidiagonal.antidiagonal_zero, sum_singleton, Nat.choose_self, Nat.cast_zero,
      add_zero, zero_add, Nat.cast_one, pow_zero, pow_one, one_smul, neg_one_smul,
      IsBetaGammaBcPairing.comm_a_b_same (φ := φ) (ψ := ψ)]
    rw [show m + (n + 1) = m + 1 + n by omega, neg_add_cancel]
  · exact (isLocalOfOrder_a_b_zero_of_ne (a := a) (b := b) (φ := φ) (ψ := ψ) hij).succ

include φ ψ in
/-- On a nontrivial `R`-module `V`, the diagonal bosonic pair `(a i, b i)` in a `βγ`–`bc` ghost
pairing is not local of order `0` (so its minimal locality pole order is `1`). -/
theorem not_isLocalOfOrder_a_b_zero [Nontrivial V] (i : ι) : ¬ (a i).IsLocalOfOrder (b i) 0 := by
  intro h
  have h0 := isLocalOfOrder_iff.mp h 0 (-1)
  simp only [HasAntidiagonal.antidiagonal_zero, sum_singleton, Nat.choose_self, Nat.cast_zero,
    add_zero, pow_zero, one_smul, IsBetaGammaBcPairing.comm_a_b_same (φ := φ) (ψ := ψ)] at h0
  exact one_end_ne_zero R V (by simp at h0)

include a b in
/-- Off-diagonal fermionic fields `φ i` and `ψ j` (`i ≠ j`) in a `βγ`–`bc` ghost pairing are
`(1, 1)`-super-local of order `0`. -/
theorem isSuperLocalOfOrder_φ_ψ_zero_of_ne {i j : ι} (hij : i ≠ j) :
    (φ i).IsSuperLocalOfOrder 1 1 (ψ j) 0 := by
  rw [isSuperLocalOfOrder_one_one_iff]; intro m n
  simp [IsBetaGammaBcPairing.anticomm_φ_ψ_ne (a := a) (b := b) hij]

include a b in
/-- Every fermionic pair `(φ i, ψ j)` in a `βγ`–`bc` ghost pairing is `(1, 1)`-super-local of
order `1`. -/
theorem isSuperLocalOfOrder_φ_ψ_one (i j : ι) : (φ i).IsSuperLocalOfOrder 1 1 (ψ j) 1 := by
  classical
  by_cases hij : i = j
  · subst hij
    rw [isSuperLocalOfOrder_one_one_iff]; intro m n
    rw [sum_antidiagonal_choose_succ_nsmul
      (fun x y ↦ (-1 : ℤ) ^ y •
        ((φ i)[[m + x]] * (ψ i)[[n + y]] + (ψ i)[[n + y]] * (φ i)[[m + x]])) 0]
    simp only [HasAntidiagonal.antidiagonal_zero, sum_singleton, Nat.choose_self, Nat.cast_zero,
      add_zero, zero_add, Nat.cast_one, pow_zero, pow_one, one_smul, neg_one_smul,
      IsBetaGammaBcPairing.anticomm_φ_ψ_same (a := a) (b := b)]
    rw [show m + (n + 1) = m + 1 + n by omega, neg_add_cancel]
  · exact (isSuperLocalOfOrder_φ_ψ_zero_of_ne (a := a) (b := b) (φ := φ) (ψ := ψ) hij).succ

include a b in
/-- On a nontrivial `R`-module `V`, the diagonal fermionic pair `(φ i, ψ i)` in a `βγ`–`bc` ghost
pairing is not `(1, 1)`-super-local of order `0`. -/
theorem not_isSuperLocalOfOrder_φ_ψ_zero [Nontrivial V] (i : ι) :
    ¬ (φ i).IsSuperLocalOfOrder 1 1 (ψ i) 0 := by
  intro h
  have h0 := isSuperLocalOfOrder_one_one_iff.mp h 0 (-1)
  simp only [HasAntidiagonal.antidiagonal_zero, sum_singleton, Nat.choose_self, Nat.cast_zero,
    add_zero, pow_zero, one_smul, IsBetaGammaBcPairing.anticomm_φ_ψ_same (a := a) (b := b)] at h0
  exact one_end_ne_zero R V (by simp at h0)

include φ ψ in
/-- Singular `0`-th bosonic residue product on the diagonal:
`nonnegResidueProduct 0 (a i) (b i) = constField 1`. -/
theorem nonnegResidueProduct_zero_a_b_same (i : ι) :
    nonnegResidueProduct 0 (a i) (b i) = constField 1 := ext_ncoeff fun _ ↦ by
  simp [IsBetaGammaBcPairing.comm_a_b_same (φ := φ) (ψ := ψ), ncoeff_constField]

include φ ψ in
/-- Off-diagonal `0`-th bosonic residue product vanishes (`i ≠ j`). -/
theorem nonnegResidueProduct_zero_a_b_of_ne {i j : ι} (hij : i ≠ j) :
    nonnegResidueProduct 0 (a i) (b j) = 0 :=
  (isLocalOfOrder_a_b_zero_of_ne (a := a) (b := b) (φ := φ) (ψ := ψ)
    hij).nonnegResidueProduct_eq_zero (Nat.zero_le 0)

include a b in
/-- Singular `0`-th fermionic super-residue product on the diagonal:
`superResidueProduct 1 1 0 (φ i) (ψ i) = constField 1`. -/
theorem superResidueProduct_zero_φ_ψ_same (i : ι) :
    superResidueProduct 1 1 0 (φ i) (ψ i) = constField 1 := ext_ncoeff fun _ ↦ by
  simp [IsBetaGammaBcPairing.anticomm_φ_ψ_same (a := a) (b := b), ncoeff_constField]

include a b in
/-- Off-diagonal `0`-th fermionic super-residue product vanishes (`i ≠ j`). -/
theorem superResidueProduct_zero_φ_ψ_of_ne {i j : ι} (hij : i ≠ j) :
    superResidueProduct 1 1 0 (φ i) (ψ j) = 0 :=
  (isSuperLocalOfOrder_φ_ψ_zero_of_ne (a := a) (b := b) (φ := φ) (ψ := ψ)
    hij).superResidueProduct_eq_zero (Nat.zero_le 0)

include φ ψ in
/-- All higher bosonic residue products (`1 ≤ k`) between `a i` and `b j` vanish. -/
theorem nonnegResidueProduct_a_b_eq_zero_of_one_le (i j : ι) {k : ℕ} (hk : 1 ≤ k) :
    nonnegResidueProduct k (a i) (b j) = 0 :=
  (isLocalOfOrder_a_b_one (a := a) (b := b) (φ := φ) (ψ := ψ) i j).nonnegResidueProduct_eq_zero hk

include a b in
/-- All higher fermionic super-residue products (`1 ≤ k`) between `φ i` and `ψ j` vanish. -/
theorem superResidueProduct_φ_ψ_eq_zero_of_one_le (i j : ι) {k : ℕ} (hk : 1 ≤ k) :
    superResidueProduct 1 1 k (φ i) (ψ j) = 0 :=
  (isSuperLocalOfOrder_φ_ψ_one (a := a) (b := b) (φ := φ) (ψ := ψ)
    i j).superResidueProduct_eq_zero hk

end WithPairing

/-- Negative witness on any nontrivial `R`-module `V` and nonempty index type `ι`: the identically
zero field quadruple does not satisfy `IsBetaGammaBcPairing`. -/
theorem not_isBetaGammaBcPairing_zero [Nontrivial V] [Nonempty ι] :
    ¬ IsBetaGammaBcPairing (0 : ι → VertexOperator R V) 0 0 0 := fun h ↦ by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have h0 := @IsBetaGammaBcPairing.comm_a_b_same R V ι _ _ _ 0 0 0 0 h i 0 (-1)
  simp only [Pi.zero_apply, map_zero, zero_mul, sub_self, zero_add, ↓reduceIte] at h0
  exact one_end_ne_zero R V h0.symm

end PairingOPE

end VertexOperator
