module

public import PaperLib.InformationTheory.Coding.PauliString

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic.FinCases

/-!
# Binary Quantum Error-Correcting Codes and the CRSS Stabilizer Construction

This module develops the theory of binary quantum error-correcting codes and the
Calderbank–Rains–Shor–Sloane (CRSS) stabilizer construction on `QubitSpace n`, bridging
the symplectic geometry of binary linear codes (`SymplecticCode`) with multi-qubit Pauli
string operators (`PauliString`):

1. Canonical `[[n, k, d]]_2` quantum error-correcting code predicates `IsBinaryQECC` and
   `IsPureBinaryQECC`, monotonicity in distance, purity-implies-QECC, and the length bound
   `k ≤ n`.
2. The CRSS stabilizer construction under standard Lean axioms from a symplectic self-orthogonal
   binary code `C ≤ Fin n ⊕ Fin n → ZMod 2`, proving
   `exists_isBinaryQECC_of_isSymplecticSelfOrthogonal`,
   `exists_isPureBinaryQECC_of_isSymplecticSelfOrthogonal`, minimum-distance corollaries via
   `Set.symplecticMinDist` and `Set.enatSymplecticMinDist`, and `Fin (2 * n)` formulations via
   `Coding.fin2MulLinearEquivSum`.
3. CRSS propagation rules (Theorem 6 of Calderbank–Rains–Shor–Sloane 1998): subcode dimension
   reduction `exists_sub_one`, ancilla lengthening `exists_lengthen`, and pure puncturing
   `exists_puncture`, together with sharpness counterexamples separating both `2 ≤ d` and purity.

## Main declarations

* `QuantumInformation.IsBinaryQECC`, `QuantumInformation.IsPureBinaryQECC`,
  `QuantumInformation.isBinaryQECC_iff`, `QuantumInformation.isPureBinaryQECC_iff`,
  `QuantumInformation.IsPureBinaryQECC.isBinaryQECC`,
  `QuantumInformation.IsBinaryQECC.anti_dist`, `QuantumInformation.IsPureBinaryQECC.anti_dist`,
  `QuantumInformation.IsBinaryQECC.finrank_eq`, `QuantumInformation.IsPureBinaryQECC.finrank_eq`,
  `QuantumInformation.IsBinaryQECC.le_length`, `QuantumInformation.IsPureBinaryQECC.le_length`.
* `QuantumInformation.exists_isBinaryQECC_of_isSymplecticSelfOrthogonal`,
  `QuantumInformation.exists_isPureBinaryQECC_of_isSymplecticSelfOrthogonal`,
  `QuantumInformation.exists_isBinaryQECC_of_le_symplecticMinDist`,
  `QuantumInformation.exists_isBinaryQECC_of_le_enatSymplecticMinDist`,
  `QuantumInformation.exists_isPureBinaryQECC_of_le_symplecticMinDist`,
  `QuantumInformation.exists_isPureBinaryQECC_of_le_enatSymplecticMinDist`,
  `QuantumInformation.exists_isBinaryQECC_of_isFinSymplecticSelfOrthogonal`,
  `QuantumInformation.exists_isPureBinaryQECC_of_isFinSymplecticSelfOrthogonal`.
* `QuantumInformation.IsBinaryQECC.exists_sub_one`,
  `QuantumInformation.IsPureBinaryQECC.exists_sub_one`,
  `QuantumInformation.IsBinaryQECC.exists_lengthen`,
  `QuantumInformation.IsPureBinaryQECC.exists_puncture`,
  `QuantumInformation.IsPureBinaryQECC.exists_puncture_isBinaryQECC`,
  `QuantumInformation.exists_isPureBinaryQECC_two_one_one_and_not_puncture`,
  `QuantumInformation.exists_impure_isBinaryQECC_two_zero_three_and_not_puncture`,
  `QuantumInformation.exists_isBinaryQECC_not_isPureBinaryQECC`.

## Source notes

None.
-/

public section

namespace QuantumInformation

open PaperLib.Coding TauCeti Finset Module
open scoped InnerProductSpace

/-! ### Binary quantum error-correcting code predicates `[[n, k, d]]_2` -/

section BinaryQECC

private lemma zmod_two_eq_zero_or_one : ∀ z : ZMod 2, z = 0 ∨ z = 1
  | ⟨0, _⟩ => .inl rfl
  | ⟨1, _⟩ => .inr rfl

private lemma comp_rearrange {V : Type*} [AddCommMonoid V] [Module ℂ V]
    {A B C D : V →ₗ[ℂ] V} (hBC : B ∘ₗ C = C ∘ₗ B) :
    (A ∘ₗ B) ∘ₗ (C ∘ₗ D) = (A ∘ₗ C) ∘ₗ (B ∘ₗ D) := by
  ext ψ
  simp only [LinearMap.comp_apply]
  rw [← LinearMap.comp_apply B C, hBC, LinearMap.comp_apply]

/-- A subspace `Q ≤ QubitSpace n` is a binary `[[n, k, d]]_2` quantum error-correcting code if
`dim_ℂ Q = 2^k` and every Pauli error `e` of symplectic weight `< d` satisfies the Knill–Laflamme
condition `⟪ψ, E(e) φ⟫ = c_e ⟪ψ, φ⟫` on `Q`. -/
def IsBinaryQECC {n : ℕ} (Q : Submodule ℂ (QubitSpace n)) (k d : ℕ) : Prop :=
  Module.finrank ℂ Q = 2 ^ k ∧
    ∀ e : Fin n ⊕ Fin n → ZMod 2, symplecticWeight e < d →
      ∃ c : ℂ, ∀ ψ ∈ Q, ∀ φ ∈ Q, ⟪ψ, pauliStringOp e φ⟫_ℂ = c * ⟪ψ, φ⟫_ℂ

/-- A subspace `Q ≤ QubitSpace n` is a **pure** binary `[[n, k, d]]_2` quantum error-correcting
code if `dim_ℂ Q = 2^k` and every nontrivial Pauli error `e` of symplectic weight `0 < w_s(e) < d`
acts with zero matrix elements on `Q`. -/
def IsPureBinaryQECC {n : ℕ} (Q : Submodule ℂ (QubitSpace n)) (k d : ℕ) : Prop :=
  Module.finrank ℂ Q = 2 ^ k ∧
    ∀ e : Fin n ⊕ Fin n → ZMod 2,
      0 < symplecticWeight e → symplecticWeight e < d →
      ∀ ψ ∈ Q, ∀ φ ∈ Q, ⟪ψ, pauliStringOp e φ⟫_ℂ = 0

/-- Characterization of `IsBinaryQECC`. -/
theorem isBinaryQECC_iff {n : ℕ} (Q : Submodule ℂ (QubitSpace n)) (k d : ℕ) :
    IsBinaryQECC Q k d ↔
      Module.finrank ℂ Q = 2 ^ k ∧
        ∀ e : Fin n ⊕ Fin n → ZMod 2, symplecticWeight e < d →
          ∃ c : ℂ, ∀ ψ ∈ Q, ∀ φ ∈ Q, ⟪ψ, pauliStringOp e φ⟫_ℂ = c * ⟪ψ, φ⟫_ℂ := by rfl

/-- Characterization of `IsPureBinaryQECC`. -/
theorem isPureBinaryQECC_iff {n : ℕ} (Q : Submodule ℂ (QubitSpace n)) (k d : ℕ) :
    IsPureBinaryQECC Q k d ↔
      Module.finrank ℂ Q = 2 ^ k ∧
        ∀ e : Fin n ⊕ Fin n → ZMod 2,
          0 < symplecticWeight e → symplecticWeight e < d →
          ∀ ψ ∈ Q, ∀ φ ∈ Q, ⟪ψ, pauliStringOp e φ⟫_ℂ = 0 := by rfl

/-- Every pure binary `[[n, k, d]]_2` quantum code is a binary `[[n, k, d]]_2` quantum code. -/
theorem IsPureBinaryQECC.isBinaryQECC {n k d : ℕ} {Q : Submodule ℂ (QubitSpace n)}
    (hQ : IsPureBinaryQECC Q k d) : IsBinaryQECC Q k d := by
  refine ⟨hQ.1, fun e hed ↦ ?_⟩
  rcases Nat.eq_zero_or_pos (symplecticWeight e) with hw0 | hwpos
  · exact ⟨1, fun ψ _ φ _ ↦ by
      rw [symplecticWeight_eq_zero_iff.mp hw0, pauliStringOp_zero, LinearMap.id_apply,
        one_mul]⟩
  · exact ⟨0, fun ψ hψ φ hφ ↦ by rw [hQ.2 e hwpos hed ψ hψ φ hφ, zero_mul]⟩

/-- Monotonicity in distance: a `[[n, k, d]]_2` code is also a `[[n, k, d']]_2` code for
`d' ≤ d`. -/
theorem IsBinaryQECC.anti_dist {n k d d' : ℕ} {Q : Submodule ℂ (QubitSpace n)}
    (hd : d' ≤ d) (hQ : IsBinaryQECC Q k d) : IsBinaryQECC Q k d' :=
  ⟨hQ.1, fun e he ↦ hQ.2 e (lt_of_lt_of_le he hd)⟩

/-- Monotonicity in distance for pure binary quantum codes. -/
theorem IsPureBinaryQECC.anti_dist {n k d d' : ℕ} {Q : Submodule ℂ (QubitSpace n)}
    (hd : d' ≤ d) (hQ : IsPureBinaryQECC Q k d) : IsPureBinaryQECC Q k d' :=
  ⟨hQ.1, fun e h0 he ↦ hQ.2 e h0 (lt_of_lt_of_le he hd)⟩

/-- Dimension equation for a `[[n, k, d]]_2` quantum code. -/
theorem IsBinaryQECC.finrank_eq {n k d : ℕ} {Q : Submodule ℂ (QubitSpace n)}
    (hQ : IsBinaryQECC Q k d) : Module.finrank ℂ Q = 2 ^ k := hQ.1

/-- Dimension equation for a pure `[[n, k, d]]_2` quantum code. -/
theorem IsPureBinaryQECC.finrank_eq {n k d : ℕ} {Q : Submodule ℂ (QubitSpace n)}
    (hQ : IsPureBinaryQECC Q k d) : Module.finrank ℂ Q = 2 ^ k := hQ.1

private lemma finrank_qubitSpace (n : ℕ) : Module.finrank ℂ (QubitSpace n) = 2 ^ n := by
  change Module.finrank ℂ (EuclideanSpace ℂ (Fin n → Bool)) = 2 ^ n
  rw [finrank_euclideanSpace, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]

/-- The logical qubit count of any `[[n, k, d]]_2` quantum code satisfies `k ≤ n`. -/
theorem IsBinaryQECC.le_length {n k d : ℕ} {Q : Submodule ℂ (QubitSpace n)}
    (hQ : IsBinaryQECC Q k d) : k ≤ n := by
  have hle : 2 ^ k ≤ 2 ^ n := by
    rw [← hQ.1, ← finrank_qubitSpace n]
    exact Submodule.finrank_le Q
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hle

/-- The logical qubit count of any pure `[[n, k, d]]_2` quantum code satisfies `k ≤ n`. -/
theorem IsPureBinaryQECC.le_length {n k d : ℕ} {Q : Submodule ℂ (QubitSpace n)}
    (hQ : IsPureBinaryQECC Q k d) : k ≤ n :=
  hQ.isBinaryQECC.le_length

end BinaryQECC

/-! ### Calderbank–Rains–Shor–Sloane (CRSS) stabilizer construction -/

section CRSS

private noncomputable def siteStab {n : ℕ} {C : Submodule (ZMod 2) (Fin n ⊕ Fin n → ZMod 2)}
    {k : ℕ} (b : Basis (Fin k) (ZMod 2) C) (j : Fin k) (c : ZMod 2) :
    QubitSpace n →ₗ[ℂ] QubitSpace n :=
  if c = 0 then LinearMap.id else pauliStringOp (b j : Fin n ⊕ Fin n → ZMod 2)

private lemma siteStab_eq_pauliStringOp {n : ℕ}
    {C : Submodule (ZMod 2) (Fin n ⊕ Fin n → ZMod 2)} {k : ℕ}
    (b : Basis (Fin k) (ZMod 2) C) (j : Fin k) (c : ZMod 2) :
    siteStab b j c = pauliStringOp (c • (b j : Fin n ⊕ Fin n → ZMod 2)) := by
  rcases zmod_two_eq_zero_or_one c with rfl | rfl <;> simp [siteStab]

private lemma siteStab_add {n : ℕ} {C : Submodule (ZMod 2) (Fin n ⊕ Fin n → ZMod 2)}
    {k : ℕ} (b : Basis (Fin k) (ZMod 2) C) (j : Fin k) (c₁ c₂ : ZMod 2) :
    siteStab b j (c₁ + c₂) = siteStab b j c₁ ∘ₗ siteStab b j c₂ := by
  have h2 : (1 + 1 : ZMod 2) = 0 := by decide
  rcases zmod_two_eq_zero_or_one c₁ with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one c₂ with rfl | rfl <;> simp [siteStab, h2]

private lemma siteStab_comm {n : ℕ} {C : Submodule (ZMod 2) (Fin n ⊕ Fin n → ZMod 2)}
    (hSO : PaperLib.Submodule.IsSymplecticSelfOrthogonal C) {k : ℕ}
    (b : Basis (Fin k) (ZMod 2) C) (j₁ j₂ : Fin k) (c₁ c₂ : ZMod 2) :
    siteStab b j₁ c₁ ∘ₗ siteStab b j₂ c₂ = siteStab b j₂ c₂ ∘ₗ siteStab b j₁ c₁ := by
  rw [siteStab_eq_pauliStringOp, siteStab_eq_pauliStringOp]
  exact (commute_pauliStringOp_iff _ _).mpr
    ((PaperLib.Submodule.isSymplecticSelfOrthogonal_iff.mp hSO) _ (C.smul_mem c₁ (b j₁).2)
      _ (C.smul_mem c₂ (b j₂).2))

private noncomputable def stabFold {n : ℕ} {C : Submodule (ZMod 2) (Fin n ⊕ Fin n → ZMod 2)}
    {k : ℕ} (b : Basis (Fin k) (ZMod 2) C) (g : Fin k → ZMod 2) :
    List (Fin k) → (QubitSpace n →ₗ[ℂ] QubitSpace n)
  | [] => LinearMap.id
  | j :: l => siteStab b j (g j) ∘ₗ stabFold b g l

private lemma siteStab_comm_stabFold {n : ℕ} {C : Submodule (ZMod 2) (Fin n ⊕ Fin n → ZMod 2)}
    (hSO : PaperLib.Submodule.IsSymplecticSelfOrthogonal C) {k : ℕ}
    (b : Basis (Fin k) (ZMod 2) C) (j₀ : Fin k) (c₀ : ZMod 2) (g : Fin k → ZMod 2)
    (l : List (Fin k)) :
    siteStab b j₀ c₀ ∘ₗ stabFold b g l = stabFold b g l ∘ₗ siteStab b j₀ c₀ := by
  induction l with
  | nil => simp [stabFold]
  | cons j l ih =>
    rw [stabFold, ← LinearMap.comp_assoc, siteStab_comm hSO b j₀ j c₀ (g j),
      LinearMap.comp_assoc, ih, ← LinearMap.comp_assoc]

private lemma stabFold_zero {n : ℕ} {C : Submodule (ZMod 2) (Fin n ⊕ Fin n → ZMod 2)}
    {k : ℕ} (b : Basis (Fin k) (ZMod 2) C) (l : List (Fin k)) :
    stabFold b 0 l = LinearMap.id := by
  induction l with
  | nil => rfl
  | cons j l ih => simp [stabFold, siteStab, ih]

private lemma stabFold_add {n : ℕ} {C : Submodule (ZMod 2) (Fin n ⊕ Fin n → ZMod 2)}
    (hSO : PaperLib.Submodule.IsSymplecticSelfOrthogonal C) {k : ℕ}
    (b : Basis (Fin k) (ZMod 2) C) (g₁ g₂ : Fin k → ZMod 2) (l : List (Fin k)) :
    stabFold b (g₁ + g₂) l = stabFold b g₁ l ∘ₗ stabFold b g₂ l := by
  induction l with
  | nil => simp [stabFold]
  | cons j l ih =>
    rw [stabFold, Pi.add_apply, siteStab_add, ih,
      comp_rearrange (siteStab_comm_stabFold hSO b j (g₂ j) g₁ l)]
    rfl

private lemma isSymmetric_comp_of_comm {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℂ H] {A B : H →ₗ[ℂ] H} (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (hcomm : A ∘ₗ B = B ∘ₗ A) : (A ∘ₗ B).IsSymmetric := by
  intro ψ φ
  calc ⟪(A ∘ₗ B) ψ, φ⟫_ℂ = ⟪B ψ, A φ⟫_ℂ := hA (B ψ) φ
    _ = ⟪ψ, (B ∘ₗ A) φ⟫_ℂ := hB ψ (A φ)
    _ = ⟪ψ, (A ∘ₗ B) φ⟫_ℂ := by rw [hcomm]

private lemma isSymmetric_stabFold {n : ℕ} {C : Submodule (ZMod 2) (Fin n ⊕ Fin n → ZMod 2)}
    (hSO : PaperLib.Submodule.IsSymplecticSelfOrthogonal C) {k : ℕ}
    (b : Basis (Fin k) (ZMod 2) C) (g : Fin k → ZMod 2) (l : List (Fin k)) :
    (stabFold b g l).IsSymmetric := by
  induction l with
  | nil => intro ψ φ; rfl
  | cons j l ih =>
    rw [stabFold]
    refine isSymmetric_comp_of_comm ?_ ih (siteStab_comm_stabFold hSO b j (g j) g l)
    rw [siteStab_eq_pauliStringOp]; exact isSymmetric_pauliStringOp _

private lemma stabFold_eq_sign_pauliStringOp {n : ℕ}
    {C : Submodule (ZMod 2) (Fin n ⊕ Fin n → ZMod 2)}
    (hSO : PaperLib.Submodule.IsSymplecticSelfOrthogonal C) {k : ℕ}
    (b : Basis (Fin k) (ZMod 2) C) (g : Fin k → ZMod 2) {l : List (Fin k)} (hl : l.Nodup) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
      stabFold b g l =
        s • pauliStringOp (∑ j ∈ l.toFinset, g j • (b j : Fin n ⊕ Fin n → ZMod 2)) := by
  induction l with
  | nil => exact ⟨1, .inl rfl, by simp [stabFold]⟩
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    obtain ⟨s', hs', ih'⟩ := ih hl.2
    let w' : Fin n ⊕ Fin n → ZMod 2 := ∑ j ∈ l.toFinset, g j • (b j : Fin n ⊕ Fin n → ZMod 2)
    have hform : symplecticForm (g i • (b i : Fin n ⊕ Fin n → ZMod 2)) w' = 0 :=
      (PaperLib.Submodule.isSymplecticSelfOrthogonal_iff.mp hSO) _ (C.smul_mem (g i) (b i).2)
        _ (C.sum_mem fun j _ ↦ C.smul_mem (g j) (b j).2)
    obtain ⟨s₁, hs₁, hcomp⟩ := exists_sign_pauliStringOp_comp hform
    refine ⟨s₁ * s', by rcases hs₁ with rfl | rfl <;> rcases hs' with rfl | rfl <;> simp, ?_⟩
    rw [stabFold, siteStab_eq_pauliStringOp, ih', LinearMap.comp_smul, hcomp, smul_smul,
      mul_comm s₁ s', List.toFinset_cons, Finset.sum_insert (List.mem_toFinset.not.mpr hl.1)]

private lemma parseval_finrank_range_of_proj {n : ℕ} {P : QubitSpace n →ₗ[ℂ] QubitSpace n}
    (hP_idem : P ∘ₗ P = P) (hP_sym : P.IsSymmetric) :
    (Module.finrank ℂ (LinearMap.range P) : ℂ) =
      ∑ x : Fin n → Bool, ⟪ket x, P (ket x)⟫_ℂ := by
  classical
  let Q := LinearMap.range P
  let f := stdOrthonormalBasis ℂ Q
  have hinner_eq : ∀ x : Fin n → Bool,
      ⟪ket x, P (ket x)⟫_ℂ =
        (‖(⟨P (ket x), LinearMap.mem_range_self P (ket x)⟩ : Q)‖ ^ 2 : ℂ) := by
    intro x
    let px : Q := ⟨P (ket x), LinearMap.mem_range_self P (ket x)⟩
    have h1 : ⟪ket x, P (ket x)⟫_ℂ = ⟪P (ket x), P (ket x)⟫_ℂ := by
      calc ⟪ket x, P (ket x)⟫_ℂ = ⟪ket x, P (P (ket x))⟫_ℂ := by
            rw [← LinearMap.comp_apply, hP_idem]
        _ = ⟪P (ket x), P (ket x)⟫_ℂ := (hP_sym _ _).symm
    rw [h1]
    exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) px
  have hsum_real : ∑ x : Fin n → Bool,
      ‖(⟨P (ket x), LinearMap.mem_range_self P (ket x)⟩ : Q)‖ ^ 2 =
      (Module.finrank ℂ Q : ℝ) := by
    have hterm : ∀ x : Fin n → Bool,
        ‖(⟨P (ket x), LinearMap.mem_range_self P (ket x)⟩ : Q)‖ ^ 2 =
          ∑ j : Fin (Module.finrank ℂ Q), ‖⟪(f j : QubitSpace n), ket x⟫_ℂ‖ ^ 2 := by
      intro x
      let px : Q := ⟨P (ket x), LinearMap.mem_range_self P (ket x)⟩
      rw [← f.sum_sq_norm_inner_right px]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hPfj : P (f j : QubitSpace n) = (f j : QubitSpace n) := by
        obtain ⟨y, hy⟩ := (f j).2
        rw [← hy, ← LinearMap.comp_apply, hP_idem]
      have hin : ⟪f j, px⟫_ℂ = ⟪(f j : QubitSpace n), ket x⟫_ℂ := by
        calc ⟪f j, px⟫_ℂ = ⟪(f j : QubitSpace n), P (ket x)⟫_ℂ := rfl
          _ = ⟪P (f j : QubitSpace n), ket x⟫_ℂ := (hP_sym _ _).symm
          _ = ⟪(f j : QubitSpace n), ket x⟫_ℂ := by rw [hPfj]
      rw [hin]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    have hnorm_j : ∀ j : Fin (Module.finrank ℂ Q),
        ∑ x : Fin n → Bool, ‖⟪(f j : QubitSpace n), ket x⟫_ℂ‖ ^ 2 = 1 := by
      intro j
      let eb := EuclideanSpace.basisFun (Fin n → Bool) ℂ
      have heq : ∑ x : Fin n → Bool, ‖⟪(f j : QubitSpace n), ket x⟫_ℂ‖ ^ 2 =
          ∑ x : Fin n → Bool, ‖⟪eb x, (f j : QubitSpace n)⟫_ℂ‖ ^ 2 :=
        Finset.sum_congr rfl fun x _ ↦ by
          rw [← ket_eq_basisFun x, ← inner_conj_symm, Complex.norm_conj]
      rw [heq, eb.sum_sq_norm_inner_right]
      have hfnorm : ‖(f j : QubitSpace n)‖ = 1 := f.orthonormal.1 j
      rw [hfnorm, one_pow]
    simp_rw [hnorm_j, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  calc (Module.finrank ℂ Q : ℂ) = ((Module.finrank ℂ Q : ℝ) : ℂ) := rfl
    _ = ((∑ x : Fin n → Bool,
          ‖(⟨P (ket x), LinearMap.mem_range_self P (ket x)⟩ : Q)‖ ^ 2 : ℝ) : ℂ) := by
        rw [hsum_real]
    _ = ∑ x : Fin n → Bool, ⟪ket x, P (ket x)⟫_ℂ := by
        push_cast; exact Finset.sum_congr rfl fun x _ ↦ (hinner_eq x).symm

private lemma exists_crss_stabilizer_subspace {n : ℕ}
    {C : Submodule (ZMod 2) (Fin n ⊕ Fin n → ZMod 2)}
    (hSO : PaperLib.Submodule.IsSymplecticSelfOrthogonal C) :
    ∃ Q : Submodule ℂ (QubitSpace n),
      Module.finrank ℂ Q = 2 ^ (n - Module.finrank (ZMod 2) C) ∧
      (∀ e ∈ C, ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
        ∀ ψ ∈ Q, ∀ φ ∈ Q, ⟪ψ, pauliStringOp e φ⟫_ℂ = s * ⟪ψ, φ⟫_ℂ) ∧
      (∀ e ∉ PaperLib.Submodule.symplecticDual C,
        ∀ ψ ∈ Q, ∀ φ ∈ Q, ⟪ψ, pauliStringOp e φ⟫_ℂ = 0) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let k : ℕ := Module.finrank (ZMod 2) C
  let b : Basis (Fin k) (ZMod 2) C := Module.finBasis (ZMod 2) C
  let S : C → (QubitSpace n →ₗ[ℂ] QubitSpace n) :=
    fun v ↦ stabFold b (fun j ↦ b.repr v j) (List.finRange k)
  have hS_zero : S 0 = LinearMap.id := by
    have h0 : (fun j : Fin k ↦ b.repr (0 : C) j) = 0 := by ext j; simp
    change stabFold b (fun j ↦ b.repr (0 : C) j) (List.finRange k) = LinearMap.id
    rw [h0, stabFold_zero]
  have hS_add : ∀ u v : C, S (u + v) = S u ∘ₗ S v := fun u v ↦ by
    have hadd : (fun j : Fin k ↦ b.repr (u + v) j) =
        (fun j : Fin k ↦ b.repr u j) + (fun j : Fin k ↦ b.repr v j) := by ext j; simp
    change stabFold b (fun j ↦ b.repr (u + v) j) (List.finRange k) = _
    rw [hadd, stabFold_add hSO]
  have hS_sym : ∀ v : C, (S v).IsSymmetric :=
    fun v ↦ isSymmetric_stabFold hSO b _ (List.finRange k)
  have hS_sign : ∀ v : C, ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ S v = s • pauliStringOp v.1 := by
    intro v
    obtain ⟨s, hs, heq⟩ :=
      stabFold_eq_sign_pauliStringOp hSO b (fun j ↦ b.repr v j) (List.nodup_finRange k)
    refine ⟨s, hs, ?_⟩
    have hfin : (List.finRange k).toFinset = Finset.univ := by ext j; simp
    have hsum : ∑ j ∈ (List.finRange k).toFinset, b.repr v j • (b j : Fin n ⊕ Fin n → ZMod 2) =
        v.1 := by
      rw [hfin]
      have hsub := map_sum C.subtype (fun j : Fin k ↦ b.repr v j • b j) Finset.univ
      simpa [b.sum_repr v] using hsub.symm
    dsimp only [S]
    rw [heq, hsum]
  let P : QubitSpace n →ₗ[ℂ] QubitSpace n := ((Fintype.card C : ℂ)⁻¹) • ∑ v : C, S v
  have hC_card : Fintype.card C = 2 ^ k := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod 2) (V := C),
      Nat.card_zmod 2]
  have hC_ne : (Fintype.card C : ℂ) ≠ 0 := by
    rw [hC_card]; exact Nat.cast_ne_zero.mpr (pow_ne_zero _ two_ne_zero)
  have hSuP : ∀ u : C, S u ∘ₗ P = P := by
    intro u
    refine LinearMap.ext fun ψ ↦ ?_
    simp only [P, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply, map_smul,
      map_sum]
    congr 1
    have heq : (∑ v : C, (S u) ((S v) ψ)) = ∑ v : C, S (u + v) ψ :=
      Finset.sum_congr rfl fun v _ ↦ by rw [← LinearMap.comp_apply, hS_add u v]
    rw [heq]
    exact Fintype.sum_equiv (Equiv.addLeft u) _ _ fun _ ↦ rfl
  have hP_idem : P ∘ₗ P = P := by
    refine LinearMap.ext fun ψ ↦ ?_
    calc (P ∘ₗ P) ψ = ((Fintype.card C : ℂ)⁻¹) • ∑ u : C, S u (P ψ) := by
          simp [P, LinearMap.sum_apply]
      _ = ((Fintype.card C : ℂ)⁻¹) • ∑ u : C, (S u ∘ₗ P) ψ := rfl
      _ = P ψ := by
          simp_rw [hSuP]
          rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
            inv_mul_cancel₀ hC_ne, one_smul]
  have hP_sym : P.IsSymmetric := by
    intro ψ φ
    simp only [P, LinearMap.smul_apply, LinearMap.sum_apply, inner_smul_left, inner_smul_right,
      sum_inner, inner_sum, map_inv₀, map_natCast]
    congr 1
    exact Finset.sum_congr rfl fun v _ ↦ hS_sym v ψ φ
  let Q : Submodule ℂ (QubitSpace n) := LinearMap.range P
  refine ⟨Q, ?_, ?_, ?_⟩
  · have htr_sum : ∑ x : Fin n → Bool, ⟪ket x, P (ket x)⟫_ℂ =
        ((Fintype.card C : ℂ)⁻¹) * ∑ v : C, ∑ x : Fin n → Bool, ⟪ket x, S v (ket x)⟫_ℂ := by
      dsimp only [P]
      simp_rw [LinearMap.smul_apply, LinearMap.sum_apply, inner_smul_right, inner_sum,
        ← Finset.mul_sum]
      rw [Finset.sum_comm]
    have hv_sum : ∑ v : C, ∑ x : Fin n → Bool, ⟪ket x, S v (ket x)⟫_ℂ = (2 ^ n : ℂ) := by
      rw [Finset.sum_eq_single (0 : C)]
      · simp_rw [hS_zero, LinearMap.id_apply, inner_ket_self, Finset.sum_const,
          Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul,
          mul_one, Nat.cast_pow, Nat.cast_ofNat]
      · intro v _ hv0
        obtain ⟨s, _, hSv⟩ := hS_sign v
        have hv1 : (v : Fin n ⊕ Fin n → ZMod 2) ≠ 0 := fun h ↦ hv0 (Subtype.ext h)
        simp_rw [hSv, LinearMap.smul_apply, inner_smul_right, ← Finset.mul_sum,
          sum_inner_ket_pauliStringOp, ite_eq_right_iff.mpr fun h ↦ absurd h hv1, mul_zero]
      · intro h; exact False.elim (h (Finset.mem_univ 0))
    have hfin_eq : (Module.finrank ℂ Q : ℂ) = ((Fintype.card C : ℂ)⁻¹) * (2 ^ n : ℂ) := by
      rw [parseval_finrank_range_of_proj hP_idem hP_sym, htr_sum, hv_sum]
    have hk_le : k ≤ n := by simpa only [Fintype.card_fin] using hSO.finrank_le_card
    have hmul : (2 ^ k : ℂ) * (Module.finrank ℂ Q : ℂ) = (2 ^ k : ℂ) * (2 ^ (n - k) : ℂ) := by
      calc (2 ^ k : ℂ) * (Module.finrank ℂ Q : ℂ)
          = (Fintype.card C : ℂ) * (((Fintype.card C : ℂ)⁻¹) * (2 ^ n : ℂ)) := by
            rw [hfin_eq, hC_card]; push_cast; rfl
        _ = (2 ^ n : ℂ) := by rw [← mul_assoc, mul_inv_cancel₀ hC_ne, one_mul]
        _ = (2 ^ (k + (n - k)) : ℂ) := by rw [Nat.add_sub_cancel' hk_le]
        _ = (2 ^ k : ℂ) * (2 ^ (n - k) : ℂ) := by rw [pow_add]
    have h2k_ne : (2 ^ k : ℂ) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hcast : (Module.finrank ℂ Q : ℂ) = ((2 ^ (n - k) : ℕ) : ℂ) := by
      simpa using mul_left_cancel₀ h2k_ne hmul
    exact Nat.cast_injective hcast
  · intro e heC
    obtain ⟨s, hs, hSu⟩ := hS_sign ⟨e, heC⟩
    have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hpe : pauliStringOp e = s • S ⟨e, heC⟩ := by rw [hSu, smul_smul, hss, one_smul]
    refine ⟨s, hs, fun ψ _ φ ⟨φ₀, hφ₀⟩ ↦ ?_⟩
    have hSuφ : S ⟨e, heC⟩ (P φ₀) = P φ₀ := by rw [← LinearMap.comp_apply, hSuP ⟨e, heC⟩]
    rw [← hφ₀, hpe, LinearMap.smul_apply, hSuφ, inner_smul_right]
  · intro e heDual ψ ⟨ψ₀, hψ₀⟩ φ ⟨φ₀, hφ₀⟩
    rw [PaperLib.Submodule.mem_symplecticDual] at heDual
    push Not at heDual
    obtain ⟨w, hwC, hwform⟩ := heDual
    let u : C := ⟨w, hwC⟩
    obtain ⟨s, _, hSu⟩ := hS_sign u
    have h1 : symplecticForm w e = 1 := (zmod_two_eq_zero_or_one _).resolve_left hwform
    have hanti : pauliStringOp w ∘ₗ pauliStringOp e = -(pauliStringOp e ∘ₗ pauliStringOp w) := by
      rw [pauliStringOp_comp_comm w e, h1, show (1 : ZMod 2).val = 1 from rfl, pow_one,
        neg_one_smul]
    have hantiS : S u ∘ₗ pauliStringOp e = -(pauliStringOp e ∘ₗ S u) := by
      rw [hSu, LinearMap.smul_comp, hanti, LinearMap.comp_smul, smul_neg]
    have hSuψ : S u (P ψ₀) = P ψ₀ := by rw [← LinearMap.comp_apply, hSuP u]
    have hSuφ : S u (P φ₀) = P φ₀ := by rw [← LinearMap.comp_apply, hSuP u]
    have hneg : ⟪P ψ₀, pauliStringOp e (P φ₀)⟫_ℂ = -⟪P ψ₀, pauliStringOp e (P φ₀)⟫_ℂ := by
      calc ⟪P ψ₀, pauliStringOp e (P φ₀)⟫_ℂ
          = ⟪S u (P ψ₀), pauliStringOp e (P φ₀)⟫_ℂ := by rw [hSuψ]
        _ = ⟪P ψ₀, S u (pauliStringOp e (P φ₀))⟫_ℂ := hS_sym u _ _
        _ = ⟪P ψ₀, (-(pauliStringOp e ∘ₗ S u)) (P φ₀)⟫_ℂ := by
            rw [← LinearMap.comp_apply, hantiS]
        _ = -⟪P ψ₀, pauliStringOp e (P φ₀)⟫_ℂ := by
            change ⟪P ψ₀, -(pauliStringOp e (S u (P φ₀)))⟫_ℂ = _; rw [hSuφ, inner_neg_right]
    have h2 : (2 : ℂ) * ⟪P ψ₀, pauliStringOp e (P φ₀)⟫_ℂ = 0 := by linear_combination hneg
    rw [← hψ₀, ← hφ₀]
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- **Calderbank–Rains–Shor–Sloane (CRSS) Stabilizer Code Construction**:
any symplectic self-orthogonal binary linear code `C ≤ Fin n ⊕ Fin n → ZMod 2` of dimension
`k = finrank (ZMod 2) C` whose dual `C^{⊥_s}` has no codeword outside `C` of symplectic weight
`< d` yields an `[[n, n - k, d]]_2` binary quantum error-correcting code `Q ≤ QubitSpace n`. -/
theorem exists_isBinaryQECC_of_isSymplecticSelfOrthogonal {n d : ℕ}
    {C : Submodule (ZMod 2) (Fin n ⊕ Fin n → ZMod 2)}
    (hSO : PaperLib.Submodule.IsSymplecticSelfOrthogonal C)
    (hd : ∀ w ∈ PaperLib.Submodule.symplecticDual C, w ∉ C → d ≤ symplecticWeight w) :
    ∃ Q : Submodule ℂ (QubitSpace n), IsBinaryQECC Q (n - Module.finrank (ZMod 2) C) d := by
  obtain ⟨Q, hdim, hinC, houtDual⟩ := exists_crss_stabilizer_subspace hSO
  refine ⟨Q, hdim, fun e hed ↦ ?_⟩
  by_cases heC : e ∈ C
  · obtain ⟨s, _, hs⟩ := hinC e heC
    exact ⟨s, hs⟩
  · have heDual : e ∉ PaperLib.Submodule.symplecticDual C := fun h ↦
      Nat.not_le.mpr hed (hd e h heC)
    exact ⟨0, fun ψ hψ φ hφ ↦ by rw [houtDual e heDual ψ hψ φ hφ, zero_mul]⟩

/-- **Pure Calderbank–Rains–Shor–Sloane (CRSS) Stabilizer Theorem**:
if `C ≤ C^{⊥_s}` and every nonzero word in `C^{⊥_s}` has symplectic weight `≥ d`, then the CRSS
stabilizer construction yields a pure `[[n, n - dim C, d]]_2` binary quantum code. -/
theorem exists_isPureBinaryQECC_of_isSymplecticSelfOrthogonal {n d : ℕ}
    {C : Submodule (ZMod 2) (Fin n ⊕ Fin n → ZMod 2)}
    (hSO : PaperLib.Submodule.IsSymplecticSelfOrthogonal C)
    (hd : ∀ w ∈ PaperLib.Submodule.symplecticDual C, w ≠ 0 → d ≤ symplecticWeight w) :
    ∃ Q : Submodule ℂ (QubitSpace n),
      IsPureBinaryQECC Q (n - Module.finrank (ZMod 2) C) d := by
  obtain ⟨Q, hdim, _, houtDual⟩ := exists_crss_stabilizer_subspace hSO
  refine ⟨Q, hdim, fun e hw0 hed ψ hψ φ hφ ↦ ?_⟩
  have heDual : e ∉ PaperLib.Submodule.symplecticDual C := fun h ↦
    Nat.not_le.mpr hed (hd e h (symplecticWeight_pos_iff.mp hw0))
  exact houtDual e heDual ψ hψ φ hφ

private lemma exists_symplecticDist_eq_symplecticWeight_of_mem_sdiff {n : ℕ}
    {C : Submodule (ZMod 2) (Fin n ⊕ Fin n → ZMod 2)}
    (hSO : PaperLib.Submodule.IsSymplecticSelfOrthogonal C) {w : Fin n ⊕ Fin n → ZMod 2}
    (hwDual : w ∈ PaperLib.Submodule.symplecticDual C) (hwC : w ∉ C) :
    ∃ x ∈ (PaperLib.Submodule.symplecticDual C : Set (Fin n ⊕ Fin n → ZMod 2)) \
        (C : Set (Fin n ⊕ Fin n → ZMod 2)),
      ∃ y ∈ (PaperLib.Submodule.symplecticDual C : Set (Fin n ⊕ Fin n → ZMod 2)) \
          (C : Set (Fin n ⊕ Fin n → ZMod 2)),
        x ≠ y ∧ symplecticDist x y = symplecticWeight w := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hne_dual : C ≠ PaperLib.Submodule.symplecticDual C := fun h ↦ hwC (h ▸ hwDual)
  have hk_lt : Module.finrank (ZMod 2) C < n := by
    have hk_le : Module.finrank (ZMod 2) C ≤ n := by
      simpa only [Fintype.card_fin] using hSO.finrank_le_card
    refine lt_of_le_of_ne hk_le fun heq ↦ hne_dual ?_
    exact PaperLib.Submodule.isSymplecticSelfDual_iff.mp
      (hSO.isSymplecticSelfDual_of_card_le_finrank
        (by simpa only [Fintype.card_fin] using heq.ge))
  have hdim_dual :
      Module.finrank (ZMod 2) C + 2 ≤
        Module.finrank (ZMod 2) (PaperLib.Submodule.symplecticDual C) := by
    have hcons := PaperLib.Submodule.finrank_add_finrank_symplecticDual C
    rw [Fintype.card_fin] at hcons
    omega
  have hcard_C : Fintype.card C = 2 ^ Module.finrank (ZMod 2) C := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod 2) (V := C),
      Nat.card_zmod 2]
  have hcard_dual : Fintype.card (PaperLib.Submodule.symplecticDual C) =
      2 ^ Module.finrank (ZMod 2) (PaperLib.Submodule.symplecticDual C) := by
    rw [← Nat.card_eq_fintype_card,
      Module.natCard_eq_pow_finrank (K := ZMod 2) (V := PaperLib.Submodule.symplecticDual C),
      Nat.card_zmod 2]
  have hfour_le : 4 * Fintype.card C ≤ Fintype.card (PaperLib.Submodule.symplecticDual C) := by
    rw [hcard_C, hcard_dual]
    have hpow : 2 ^ (Module.finrank (ZMod 2) C + 2) ≤
        2 ^ Module.finrank (ZMod 2) (PaperLib.Submodule.symplecticDual C) :=
      Nat.pow_le_pow_right (by omega) hdim_dual
    rwa [pow_add, mul_comm _ (2 ^ 2)] at hpow
  let bad : Finset (PaperLib.Submodule.symplecticDual C) :=
    Finset.univ.filter fun u : PaperLib.Submodule.symplecticDual C ↦ u.1 ∈ C ∨ w + u.1 ∈ C
  let f : PaperLib.Submodule.symplecticDual C → C ⊕ C := fun u ↦
    if h1 : u.1 ∈ C then .inl ⟨u.1, h1⟩
    else if h2 : w + u.1 ∈ C then .inr ⟨w + u.1, h2⟩
    else .inl 0
  have hbad_le : bad.card ≤ Fintype.card (C ⊕ C) := by
    refine Finset.card_le_card_of_injOn f (fun _ _ ↦ Finset.mem_univ _) ?_
    intro u₁ hu₁ u₂ hu₂ heq
    rw [Finset.mem_coe, Finset.mem_filter] at hu₁ hu₂
    dsimp only [f] at heq
    by_cases h11 : u₁.1 ∈ C
    · by_cases h21 : u₂.1 ∈ C
      · rw [dite_eq_left_of_eq_true (eq_true h11),
          dite_eq_left_of_eq_true (eq_true h21)] at heq
        exact Subtype.ext (Sum.inl.inj heq |> Subtype.mk.inj)
      · have h22 : w + u₂.1 ∈ C := hu₂.2.resolve_left h21
        rw [dite_eq_left_of_eq_true (eq_true h11), dite_eq_right_of_eq_false (eq_false h21),
          dite_eq_left_of_eq_true (eq_true h22)] at heq
        cases heq
    · have h12 : w + u₁.1 ∈ C := hu₁.2.resolve_left h11
      by_cases h21 : u₂.1 ∈ C
      · rw [dite_eq_right_of_eq_false (eq_false h11), dite_eq_left_of_eq_true (eq_true h12),
          dite_eq_left_of_eq_true (eq_true h21)] at heq
        cases heq
      · have h22 : w + u₂.1 ∈ C := hu₂.2.resolve_left h21
        rw [dite_eq_right_of_eq_false (eq_false h11), dite_eq_left_of_eq_true (eq_true h12),
          dite_eq_right_of_eq_false (eq_false h21),
          dite_eq_left_of_eq_true (eq_true h22)] at heq
        exact Subtype.ext (add_left_cancel (Sum.inr.inj heq |> Subtype.mk.inj))
  have hbad_lt :
      bad.card < (Finset.univ : Finset (PaperLib.Submodule.symplecticDual C)).card := by
    rw [Finset.card_univ]
    have hsum_card : Fintype.card (C ⊕ C) = 2 * Fintype.card C := by
      rw [Fintype.card_sum, two_mul]
    have hC_pos : 0 < Fintype.card C := Fintype.card_pos
    omega
  have hex : ∃ u : PaperLib.Submodule.symplecticDual C, u ∉ bad := by
    by_contra h
    push Not at h
    exact Nat.not_lt.mpr (Finset.card_le_card fun u _ ↦ h u) hbad_lt
  obtain ⟨u, hu⟩ := hex
  simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hu
  refine ⟨u.1, ⟨u.2, hu.1⟩, w + u.1,
    ⟨(PaperLib.Submodule.symplecticDual C).add_mem hwDual u.2, hu.2⟩, ?_, ?_⟩
  · intro heq
    exact hwC ((by simpa using congrArg (· - u.1) heq : (0 : _) = w) ▸ C.zero_mem)
  · rw [symplecticDist_eq_symplecticWeight_sub, show u.1 - (w + u.1) = -w by abel,
      symplecticWeight_neg]

/-- CRSS theorem formulated in terms of `Set.symplecticMinDist` on `C^{⊥_s} \ C`. -/
theorem exists_isBinaryQECC_of_le_symplecticMinDist {n d : ℕ}
    {C : Submodule (ZMod 2) (Fin n ⊕ Fin n → ZMod 2)}
    (hSO : PaperLib.Submodule.IsSymplecticSelfOrthogonal C)
    (hd : d ≤ PaperLib.Set.symplecticMinDist
      ((PaperLib.Submodule.symplecticDual C : Set (Fin n ⊕ Fin n → ZMod 2)) \
        (C : Set (Fin n ⊕ Fin n → ZMod 2)))) :
    ∃ Q : Submodule ℂ (QubitSpace n), IsBinaryQECC Q (n - Module.finrank (ZMod 2) C) d := by
  refine exists_isBinaryQECC_of_isSymplecticSelfOrthogonal hSO fun w hwDual hwC ↦ ?_
  obtain ⟨x, hx, y, hy, hxy, hdist⟩ :=
    exists_symplecticDist_eq_symplecticWeight_of_mem_sdiff hSO hwDual hwC
  exact hd.trans (hdist ▸ PaperLib.Set.symplecticMinDist_le hx hy hxy)

/-- CRSS theorem formulated in terms of the extended-natural minimum symplectic distance
`Set.enatSymplecticMinDist` on `C^{⊥_s} \ C` (including self-dual codes with `k = n`). -/
theorem exists_isBinaryQECC_of_le_enatSymplecticMinDist {n d : ℕ}
    {C : Submodule (ZMod 2) (Fin n ⊕ Fin n → ZMod 2)}
    (hSO : PaperLib.Submodule.IsSymplecticSelfOrthogonal C)
    (hd : (d : WithTop ℕ) ≤
      PaperLib.Set.enatSymplecticMinDist
        ((PaperLib.Submodule.symplecticDual C : Set (Fin n ⊕ Fin n → ZMod 2)) \
          (C : Set (Fin n ⊕ Fin n → ZMod 2)))) :
    ∃ Q : Submodule ℂ (QubitSpace n), IsBinaryQECC Q (n - Module.finrank (ZMod 2) C) d := by
  refine exists_isBinaryQECC_of_isSymplecticSelfOrthogonal hSO fun w hwDual hwC ↦ ?_
  obtain ⟨x, hx, y, hy, hxy, hdist⟩ :=
    exists_symplecticDist_eq_symplecticWeight_of_mem_sdiff hSO hwDual hwC
  have hle := hd.trans (PaperLib.Set.enatSymplecticMinDist_le hx hy hxy)
  rw [hdist] at hle
  exact Nat.cast_le.mp hle

/-- Pure CRSS theorem formulated in terms of `Set.symplecticMinDist` on `C^{⊥_s}`. -/
theorem exists_isPureBinaryQECC_of_le_symplecticMinDist {n d : ℕ}
    {C : Submodule (ZMod 2) (Fin n ⊕ Fin n → ZMod 2)}
    (hSO : PaperLib.Submodule.IsSymplecticSelfOrthogonal C)
    (hd : d ≤ PaperLib.Set.symplecticMinDist
      (PaperLib.Submodule.symplecticDual C : Set (Fin n ⊕ Fin n → ZMod 2))) :
    ∃ Q : Submodule ℂ (QubitSpace n),
      IsPureBinaryQECC Q (n - Module.finrank (ZMod 2) C) d := by
  refine exists_isPureBinaryQECC_of_isSymplecticSelfOrthogonal hSO fun w hw hw0 ↦ ?_
  exact hd.trans (PaperLib.Set.symplecticMinDist_le_symplecticWeight
    (PaperLib.Submodule.symplecticDual C).zero_mem hw hw0)

/-- Pure CRSS theorem formulated in terms of `Set.enatSymplecticMinDist` on `C^{⊥_s}`. -/
theorem exists_isPureBinaryQECC_of_le_enatSymplecticMinDist {n d : ℕ}
    {C : Submodule (ZMod 2) (Fin n ⊕ Fin n → ZMod 2)}
    (hSO : PaperLib.Submodule.IsSymplecticSelfOrthogonal C)
    (hd : (d : WithTop ℕ) ≤
      PaperLib.Set.enatSymplecticMinDist
        (PaperLib.Submodule.symplecticDual C : Set (Fin n ⊕ Fin n → ZMod 2))) :
    ∃ Q : Submodule ℂ (QubitSpace n),
      IsPureBinaryQECC Q (n - Module.finrank (ZMod 2) C) d := by
  refine exists_isPureBinaryQECC_of_isSymplecticSelfOrthogonal hSO fun w hw hw0 ↦ ?_
  have hmem : w ∈ (PaperLib.Submodule.symplecticDual C).toAddSubgroup := hw
  exact Nat.cast_le.mp
    ((PaperLib.Set.le_enatSymplecticMinDist_iff_symplecticWeight
      (E := (PaperLib.Submodule.symplecticDual C).toAddSubgroup)).mp hd w hmem hw0)

/-- `Fin (2 * n)` form of the CRSS stabilizer construction via `fin2MulLinearEquivSum`. -/
theorem exists_isBinaryQECC_of_isFinSymplecticSelfOrthogonal {n d : ℕ}
    {C : Submodule (ZMod 2) (Fin (2 * n) → ZMod 2)}
    (hSO : PaperLib.Submodule.IsFinSymplecticSelfOrthogonal C)
    (hd : ∀ w ∈ PaperLib.Submodule.finSymplecticDual C, w ∉ C →
      d ≤ symplecticWeight (fin2MulLinearEquivSum (ZMod 2) n w)) :
    ∃ Q : Submodule ℂ (QubitSpace n), IsBinaryQECC Q (n - Module.finrank (ZMod 2) C) d := by
  let e := fin2MulLinearEquivSum (ZMod 2) n
  have hSO' : PaperLib.Submodule.IsSymplecticSelfOrthogonal (C.map e.toLinearMap) :=
    PaperLib.Submodule.isFinSymplecticSelfOrthogonal_map_fin2MulLinearEquivSum_iff.mpr hSO
  rw [← e.finrank_map_eq C]
  refine exists_isBinaryQECC_of_isSymplecticSelfOrthogonal hSO' fun w' hwDual' hwC' ↦ ?_
  have hwDual : e.symm w' ∈ PaperLib.Submodule.finSymplecticDual C := by
    rw [← Submodule.mem_map_equiv, PaperLib.Submodule.map_finSymplecticDual_eq_symplecticDual]
    exact hwDual'
  have hwC : e.symm w' ∉ C := fun h ↦ hwC' (by rw [← e.apply_symm_apply w']; exact ⟨_, h, rfl⟩)
  have hres := hd (e.symm w') hwDual hwC
  dsimp only [e] at hres
  rwa [LinearEquiv.apply_symm_apply] at hres

/-- `Fin (2 * n)` form of the pure CRSS stabilizer theorem via `fin2MulLinearEquivSum`. -/
theorem exists_isPureBinaryQECC_of_isFinSymplecticSelfOrthogonal {n d : ℕ}
    {C : Submodule (ZMod 2) (Fin (2 * n) → ZMod 2)}
    (hSO : PaperLib.Submodule.IsFinSymplecticSelfOrthogonal C)
    (hd : ∀ w ∈ PaperLib.Submodule.finSymplecticDual C, w ≠ 0 →
      d ≤ symplecticWeight (fin2MulLinearEquivSum (ZMod 2) n w)) :
    ∃ Q : Submodule ℂ (QubitSpace n),
      IsPureBinaryQECC Q (n - Module.finrank (ZMod 2) C) d := by
  let e := fin2MulLinearEquivSum (ZMod 2) n
  have hSO' : PaperLib.Submodule.IsSymplecticSelfOrthogonal (C.map e.toLinearMap) :=
    PaperLib.Submodule.isFinSymplecticSelfOrthogonal_map_fin2MulLinearEquivSum_iff.mpr hSO
  rw [← e.finrank_map_eq C]
  refine exists_isPureBinaryQECC_of_isSymplecticSelfOrthogonal hSO' fun w' hwDual' hw0' ↦ ?_
  have hwDual : e.symm w' ∈ PaperLib.Submodule.finSymplecticDual C := by
    rw [← Submodule.mem_map_equiv, PaperLib.Submodule.map_finSymplecticDual_eq_symplecticDual]
    exact hwDual'
  have hw0 : e.symm w' ≠ 0 := fun h ↦ hw0' (by rw [← e.apply_symm_apply w', h, map_zero])
  have hres := hd (e.symm w') hwDual hw0
  dsimp only [e] at hres
  rwa [LinearEquiv.apply_symm_apply] at hres

end CRSS

/-! ### CRSS propagation rules and sharpness counterexamples -/

section Propagation

private lemma exists_submodule_finrank_eq {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {r : ℕ} (hr : r ≤ Module.finrank ℂ V) :
    ∃ W : Submodule ℂ V, Module.finrank ℂ W = r := by
  let b : Basis (Fin (Module.finrank ℂ V)) ℂ V := Module.finBasis ℂ V
  let f : Fin r → V := fun j ↦ b (Fin.castLE hr j)
  have hf : LinearIndependent ℂ f := b.linearIndependent.comp _ (Fin.castLE_injective hr)
  refine ⟨Submodule.span ℂ (Set.range f), ?_⟩
  rw [finrank_span_eq_card hf, Fintype.card_fin]

/-- **CRSS Propagation Rule (1)**: any `[[n, k, d]]_2` binary quantum code with `1 ≤ k` contains a
subcode of parameters `[[n, k - 1, d]]_2`. -/
theorem IsBinaryQECC.exists_sub_one {n k d : ℕ} {Q : Submodule ℂ (QubitSpace n)}
    (hQ : IsBinaryQECC Q k d) (hk : 1 ≤ k) :
    ∃ Q' : Submodule ℂ (QubitSpace n), IsBinaryQECC Q' (k - 1) d := by
  have hle : 2 ^ (k - 1) ≤ Module.finrank ℂ Q := by
    rw [hQ.1, ← Nat.sub_add_cancel hk, pow_succ]
    exact Nat.le_mul_of_pos_right _ (by omega)
  obtain ⟨W, hW⟩ := exists_submodule_finrank_eq hle
  refine ⟨W.map Q.subtype, by rw [Submodule.finrank_map_subtype_eq, hW], fun e hed ↦ ?_⟩
  obtain ⟨c, hc⟩ := hQ.2 e hed
  refine ⟨c, fun ψ hψ φ hφ ↦ ?_⟩
  obtain ⟨ψ₀, _, rfl⟩ := Submodule.mem_map.mp hψ
  obtain ⟨φ₀, _, rfl⟩ := Submodule.mem_map.mp hφ
  exact hc ψ₀.1 ψ₀.2 φ₀.1 φ₀.2

/-- **Pure CRSS Propagation Rule (1)**: any pure `[[n, k, d]]_2` binary quantum code with `1 ≤ k`
contains a pure subcode of parameters `[[n, k - 1, d]]_2`. -/
theorem IsPureBinaryQECC.exists_sub_one {n k d : ℕ} {Q : Submodule ℂ (QubitSpace n)}
    (hQ : IsPureBinaryQECC Q k d) (hk : 1 ≤ k) :
    ∃ Q' : Submodule ℂ (QubitSpace n), IsPureBinaryQECC Q' (k - 1) d := by
  have hle : 2 ^ (k - 1) ≤ Module.finrank ℂ Q := by
    rw [hQ.1, ← Nat.sub_add_cancel hk, pow_succ]
    exact Nat.le_mul_of_pos_right _ (by omega)
  obtain ⟨W, hW⟩ := exists_submodule_finrank_eq hle
  refine ⟨W.map Q.subtype, by rw [Submodule.finrank_map_subtype_eq, hW],
      fun e h0 hed ψ hψ φ hφ ↦ ?_⟩
  obtain ⟨ψ₀, _, rfl⟩ := Submodule.mem_map.mp hψ
  obtain ⟨φ₀, _, rfl⟩ := Submodule.mem_map.mp hφ
  exact hQ.2 e h0 hed ψ₀.1 ψ₀.2 φ₀.1 φ₀.2

private def halfProj (n : ℕ) (b : Bool) : QubitSpace (n + 1) →ₗ[ℂ] QubitSpace n where
  toFun ψ := WithLp.toLp 2 (fun y : Fin n → Bool ↦ ψ.ofLp (Fin.snoc y b))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
private lemma halfProj_apply {n : ℕ} (b : Bool) (ψ : QubitSpace (n + 1)) (y : Fin n → Bool) :
    (halfProj n b ψ).ofLp y = ψ.ofLp (Fin.snoc y b) := by rfl

private lemma inner_eq_add_halfProj {n : ℕ} (ψ φ : QubitSpace (n + 1)) :
    ⟪ψ, φ⟫_ℂ = ⟪halfProj n false ψ, halfProj n false φ⟫_ℂ +
      ⟪halfProj n true ψ, halfProj n true φ⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, halfProj_apply]
  have hsum : ∑ x : Fin (n + 1) → Bool, φ.ofLp x * starRingEnd ℂ (ψ.ofLp x) =
      ∑ p : Bool × (Fin n → Bool),
        φ.ofLp (Fin.snoc p.2 p.1) * starRingEnd ℂ (ψ.ofLp (Fin.snoc p.2 p.1)) :=
    (Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (n + 1) ↦ Bool)) _ _ fun _ ↦ rfl).symm
  rw [hsum, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]

private noncomputable def lengthenEmb (n : ℕ) : QubitSpace n →ₗᵢ[ℂ] QubitSpace (n + 1) where
  toFun ψ := WithLp.toLp 2 (fun x : Fin (n + 1) → Bool ↦
    if x (Fin.last n) = false then ψ.ofLp (fun i ↦ x i.castSucc) else 0)
  map_add' ψ φ := by
    ext x; dsimp only; split_ifs with hx <;> simp [hx]
  map_smul' c ψ := by
    ext x; dsimp only; split_ifs with hx <;> simp [hx]
  norm_map' ψ := by
    let f : QubitSpace (n + 1) := WithLp.toLp 2 (fun x : Fin (n + 1) → Bool ↦
      if x (Fin.last n) = false then ψ.ofLp (fun i ↦ x i.castSucc) else 0)
    have h0 : halfProj n false f = ψ := by
      ext y; simp [f, Fin.snoc_last, Fin.snoc_castSucc]
    have h1 : halfProj n true f = 0 := by ext y; simp [f, Fin.snoc_last]
    have hin : ⟪f, f⟫_ℂ = ⟪ψ, ψ⟫_ℂ := by
      rw [inner_eq_add_halfProj, h0, h1, inner_zero_right, add_zero]
    change ‖f‖ = ‖ψ‖
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), hin, ← norm_eq_sqrt_re_inner (𝕜 := ℂ)]

@[simp]
private lemma halfProj_false_lengthenEmb {n : ℕ} (ψ : QubitSpace n) :
    halfProj n false (lengthenEmb n ψ) = ψ := by
  ext y
  change (if Fin.snoc (α := fun _ ↦ Bool) y false (Fin.last n) = false then
    ψ.ofLp (fun i ↦ Fin.snoc (α := fun _ ↦ Bool) y false i.castSucc) else 0) = ψ.ofLp y
  simp [Fin.snoc_last, Fin.snoc_castSucc]

@[simp]
private lemma halfProj_true_lengthenEmb {n : ℕ} (ψ : QubitSpace n) :
    halfProj n true (lengthenEmb n ψ) = 0 := by
  ext y
  change (if Fin.snoc (α := fun _ ↦ Bool) y true (Fin.last n) = false then
    ψ.ofLp (fun i ↦ Fin.snoc (α := fun _ ↦ Bool) y true i.castSucc) else 0) = 0
  simp [Fin.snoc_last]

private def restrictError {n : ℕ} (e : Fin (n + 1) ⊕ Fin (n + 1) → ZMod 2) :
    Fin n ⊕ Fin n → ZMod 2 :=
  Sum.elim (fun i ↦ e (.inl i.castSucc)) (fun i ↦ e (.inr i.castSucc))

private lemma symplecticWeight_restrictError_le {n : ℕ}
    (e : Fin (n + 1) ⊕ Fin (n + 1) → ZMod 2) :
    symplecticWeight (restrictError e) ≤ symplecticWeight e := by
  rw [symplecticWeight_def, symplecticWeight_def]
  refine Finset.card_le_card_of_injOn Fin.castSucc (fun i hi ↦ ?_)
    (fun _ _ _ _ h ↦ Fin.castSucc_injective n h)
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact hi

private lemma bitFlip_castSucc_snoc {n : ℕ} (i : Fin n) (y : Fin n → Bool) (b : Bool) :
    bitFlip i.castSucc (Fin.snoc y b) = Fin.snoc (bitFlip i y) b := by
  ext k
  refine Fin.lastCases ?_ (fun j ↦ ?_) k
  · rw [bitFlip_ne _ (Fin.castSucc_ne_last i).symm, Fin.snoc_last, Fin.snoc_last]
  · rw [Fin.snoc_castSucc, bitFlip_eval, Fin.snoc_castSucc, bitFlip_eval]
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji, Fin.castSucc_injective n |>.ne hji]

private lemma bitFlip_last_snoc {n : ℕ} (y : Fin n → Bool) (b : Bool) :
    bitFlip (Fin.last n) (Fin.snoc y b) = Fin.snoc y (!b) := by
  ext k
  refine Fin.lastCases ?_ (fun j ↦ ?_) k
  · rw [bitFlip_same, Fin.snoc_last, Fin.snoc_last]
  · rw [bitFlip_ne _ (Fin.castSucc_ne_last j), Fin.snoc_castSucc, Fin.snoc_castSucc]

private lemma halfProj_sitePauliOp_castSucc {n : ℕ} (b : Bool) (i : Fin n) (p q : ZMod 2)
    (ψ : QubitSpace (n + 1)) :
    halfProj n b (sitePauliOp i.castSucc p q ψ) = sitePauliOp i p q (halfProj n b ψ) := by
  rcases zmod_two_eq_zero_or_one p with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one q with rfl | rfl <;> ext y
  · simp
  · simp [Fin.snoc_castSucc]
  · simp [bitFlip_castSucc_snoc]
  · simp [Fin.snoc_castSucc, bitFlip_castSucc_snoc]

private lemma halfProj_foldr_castSucc {n : ℕ} (b : Bool)
    (e : Fin (n + 1) ⊕ Fin (n + 1) → ZMod 2) (l : List (Fin n)) (ψ : QubitSpace (n + 1)) :
    halfProj n b (l.foldr (fun i acc ↦
        sitePauliOp i.castSucc (e (.inl i.castSucc)) (e (.inr i.castSucc)) ∘ₗ acc)
        LinearMap.id ψ) =
      l.foldr (fun i acc ↦
        sitePauliOp i (restrictError e (.inl i)) (restrictError e (.inr i)) ∘ₗ acc)
        LinearMap.id (halfProj n b ψ) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.foldr_cons, LinearMap.comp_apply, halfProj_sitePauliOp_castSucc, ih]
    rfl

private lemma halfProj_sitePauliOp_last {n : ℕ} (b : Bool) (p q : ZMod 2)
    (ψ : QubitSpace (n + 1)) :
    halfProj n b (sitePauliOp (Fin.last n) p q ψ) =
      if p = 0 then (if q = 0 then halfProj n b ψ else (bitSpin b : ℂ) • halfProj n b ψ)
      else (if q = 0 then halfProj n (!b) ψ
        else (-Complex.I * (bitSpin b : ℂ)) • halfProj n (!b) ψ) := by
  rcases zmod_two_eq_zero_or_one p with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one q with rfl | rfl <;> ext y
  · simp
  · simp [Fin.snoc_last]
  · simp [bitFlip_last_snoc]
  · simp [Fin.snoc_last, bitFlip_last_snoc]

private lemma halfProj_pauliStringOp {n : ℕ} (b : Bool)
    (e : Fin (n + 1) ⊕ Fin (n + 1) → ZMod 2) (ψ : QubitSpace (n + 1)) :
    halfProj n b (pauliStringOp e ψ) =
      let p := e (.inl (Fin.last n))
      let q := e (.inr (Fin.last n))
      if p = 0 then
        if q = 0 then pauliStringOp (restrictError e) (halfProj n b ψ)
        else (bitSpin b : ℂ) • pauliStringOp (restrictError e) (halfProj n b ψ)
      else
        if q = 0 then pauliStringOp (restrictError e) (halfProj n (!b) ψ)
        else (-Complex.I * (bitSpin b : ℂ)) •
          pauliStringOp (restrictError e) (halfProj n (!b) ψ) := by
  rw [pauliStringOp_succ_apply, halfProj_foldr_castSucc, ← pauliStringOp_def,
    halfProj_sitePauliOp_last]
  dsimp only
  split_ifs <;> simp only [map_smul]

/-- **CRSS Propagation Rule (2)** (ancilla `|0⟩` lengthening):
every `[[n, k, d]]_2` binary quantum code yields an `[[n + 1, k, d]]_2` code. -/
theorem IsBinaryQECC.exists_lengthen {n k d : ℕ} {Q : Submodule ℂ (QubitSpace n)}
    (hQ : IsBinaryQECC Q k d) :
    ∃ Q' : Submodule ℂ (QubitSpace (n + 1)), IsBinaryQECC Q' k d := by
  let Q' : Submodule ℂ (QubitSpace (n + 1)) := Q.map (lengthenEmb n).toLinearMap
  have hdim : Module.finrank ℂ Q' = 2 ^ k := by
    rw [show Q' = LinearMap.range ((lengthenEmb n).toLinearMap.comp Q.subtype) by
        ext x; simp [Q'],
      LinearMap.finrank_range_of_inj, hQ.1]
    intro x y hxy
    exact Subtype.ext ((lengthenEmb n).injective hxy)
  refine ⟨Q', hdim, fun e hed ↦ ?_⟩
  have he₀ : symplecticWeight (restrictError e) < d :=
    lt_of_le_of_lt (symplecticWeight_restrictError_le e) hed
  by_cases hp : e (.inl (Fin.last n)) = 0
  · obtain ⟨c, hc⟩ := hQ.2 (restrictError e) he₀
    refine ⟨c, fun ψ' hψ' φ' hφ' ↦ ?_⟩
    obtain ⟨ψ, hψ, rfl⟩ := Submodule.mem_map.mp hψ'
    obtain ⟨φ, hφ, rfl⟩ := Submodule.mem_map.mp hφ'
    change ⟪lengthenEmb n ψ, pauliStringOp e (lengthenEmb n φ)⟫_ℂ =
      c * ⟪lengthenEmb n ψ, lengthenEmb n φ⟫_ℂ
    rw [inner_eq_add_halfProj, halfProj_false_lengthenEmb, halfProj_true_lengthenEmb,
      inner_zero_left, add_zero, (lengthenEmb n).inner_map_map, halfProj_pauliStringOp]
    by_cases hq : e (.inr (Fin.last n)) = 0 <;> simp [hp, hq, hc ψ hψ φ hφ]
  · refine ⟨0, fun ψ' hψ' φ' hφ' ↦ ?_⟩
    obtain ⟨ψ, hψ, rfl⟩ := Submodule.mem_map.mp hψ'
    obtain ⟨φ, hφ, rfl⟩ := Submodule.mem_map.mp hφ'
    change ⟪lengthenEmb n ψ, pauliStringOp e (lengthenEmb n φ)⟫_ℂ =
      0 * ⟪lengthenEmb n ψ, lengthenEmb n φ⟫_ℂ
    rw [inner_eq_add_halfProj, halfProj_false_lengthenEmb, halfProj_true_lengthenEmb,
      inner_zero_left, add_zero, zero_mul, halfProj_pauliStringOp]
    by_cases hq : e (.inr (Fin.last n)) = 0 <;> simp [hp, hq]

private def extendError {m : ℕ} (e₀ : Fin m ⊕ Fin m → ZMod 2) (p q : ZMod 2) :
    Fin (m + 1) ⊕ Fin (m + 1) → ZMod 2 :=
  Sum.elim (Fin.snoc (fun i ↦ e₀ (.inl i)) p) (Fin.snoc (fun i ↦ e₀ (.inr i)) q)

@[simp]
private lemma extendError_last_inl {m : ℕ} (e₀ : Fin m ⊕ Fin m → ZMod 2) (p q : ZMod 2) :
    extendError e₀ p q (.inl (Fin.last m)) = p := by simp [extendError, Fin.snoc_last]

@[simp]
private lemma extendError_last_inr {m : ℕ} (e₀ : Fin m ⊕ Fin m → ZMod 2) (p q : ZMod 2) :
    extendError e₀ p q (.inr (Fin.last m)) = q := by simp [extendError, Fin.snoc_last]

@[simp]
private lemma restrictError_extendError {m : ℕ} (e₀ : Fin m ⊕ Fin m → ZMod 2) (p q : ZMod 2) :
    restrictError (extendError e₀ p q) = e₀ := by
  ext (i | i) <;> simp [restrictError, extendError, Fin.snoc_castSucc]

private lemma symplecticWeight_extendError {m : ℕ} (e₀ : Fin m ⊕ Fin m → ZMod 2) (p q : ZMod 2) :
    symplecticWeight (extendError e₀ p q) =
      symplecticWeight e₀ + (if p ≠ 0 ∨ q ≠ 0 then 1 else 0) := by
  rw [symplecticWeight_def, symplecticWeight_def]
  let S₀ := Finset.univ.filter fun i : Fin m ↦ e₀ (.inl i) ≠ 0 ∨ e₀ (.inr i) ≠ 0
  let S₁ := S₀.map ⟨Fin.castSucc, Fin.castSucc_injective m⟩
  let S₂ : Finset (Fin (m + 1)) := if p ≠ 0 ∨ q ≠ 0 then {Fin.last m} else ∅
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    rintro k hk₁ hk₂
    simp only [S₁, Finset.mem_map, Function.Embedding.coeFn_mk] at hk₁
    obtain ⟨i, _, rfl⟩ := hk₁
    by_cases hpq : p ≠ 0 ∨ q ≠ 0
    · simp only [S₂, hpq, ↓reduceIte, Finset.mem_singleton] at hk₂
      exact Fin.castSucc_ne_last i hk₂
    · simp [S₂, hpq] at hk₂
  have hunion : (Finset.univ.filter fun j : Fin (m + 1) ↦
      extendError e₀ p q (.inl j) ≠ 0 ∨ extendError e₀ p q (.inr j) ≠ 0) = S₁ ∪ S₂ := by
    ext k
    refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, extendError_last_inl,
        extendError_last_inr, Finset.mem_union, S₁, Finset.mem_map, Function.Embedding.coeFn_mk]
      refine ⟨fun h ↦ .inr (by simp [S₂, h]), ?_⟩
      rintro (⟨i, _, hi⟩ | h)
      · exact False.elim (Fin.castSucc_ne_last i hi)
      · by_cases hpq : p ≠ 0 ∨ q ≠ 0
        · exact hpq
        · simp [S₂, hpq] at h
    · have hsnoc : (extendError e₀ p q (.inl i.castSucc) ≠ 0 ∨
          extendError e₀ p q (.inr i.castSucc) ≠ 0) ↔
          (e₀ (.inl i) ≠ 0 ∨ e₀ (.inr i) ≠ 0) := by
        simp [extendError, Fin.snoc_castSucc]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsnoc, Finset.mem_union, S₁,
        Finset.mem_map, Function.Embedding.coeFn_mk, S₀]
      refine ⟨fun h ↦ .inl ⟨i, h, rfl⟩, ?_⟩
      rintro (⟨j, hj, hji⟩ | h)
      · exact (Fin.castSucc_injective m hji) ▸ hj
      · by_cases hpq : p ≠ 0 ∨ q ≠ 0
        · simp only [S₂, hpq, ↓reduceIte, Finset.mem_singleton] at h
          exact False.elim (Fin.castSucc_ne_last i h)
        · simp [S₂, hpq] at h
  rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map]
  by_cases hpq : p ≠ 0 ∨ q ≠ 0 <;> simp [S₀, S₂, hpq]

private lemma pure_puncture_succ {m k d : ℕ} {Q : Submodule ℂ (QubitSpace (m + 1))}
    (hQ : IsPureBinaryQECC Q k d) (hd : 2 ≤ d) :
    ∃ Q' : Submodule ℂ (QubitSpace m), IsPureBinaryQECC Q' (k + 1) (d - 1) := by
  let π₀ := halfProj m false
  let π₁ := halfProj m true
  let Q₀ : Submodule ℂ (QubitSpace m) := Q.map π₀
  let Q₁ : Submodule ℂ (QubitSpace m) := Q.map π₁
  have hcross : ∀ ψ ∈ Q, ∀ φ ∈ Q, ⟪π₀ ψ, π₁ φ⟫_ℂ = 0 ∧ ⟪π₁ ψ, π₀ φ⟫_ℂ = 0 := by
    intro ψ hψ φ hφ
    have hw10 : symplecticWeight (extendError (0 : Fin m ⊕ Fin m → ZMod 2) 1 0) = 1 := by
      simp [symplecticWeight_extendError]
    have hw11 : symplecticWeight (extendError (0 : Fin m ⊕ Fin m → ZMod 2) 1 1) = 1 := by
      simp [symplecticWeight_extendError]
    have ha := hQ.2 (extendError 0 1 0) (by omega) (by omega) ψ hψ φ hφ
    have hb := hQ.2 (extendError 0 1 1) (by omega) (by omega) ψ hψ φ hφ
    rw [inner_eq_add_halfProj] at ha hb
    simp only [halfProj_pauliStringOp, extendError_last_inl, extendError_last_inr,
      one_ne_zero, ↓reduceIte, Bool.not_false, Bool.not_true, restrictError_extendError,
      pauliStringOp_zero, LinearMap.id_apply, bitSpin_false, bitSpin_true, Complex.ofReal_one,
      Complex.ofReal_neg, mul_one, mul_neg, neg_neg, inner_smul_right] at ha hb
    have h2 : (2 : ℂ) * Complex.I * ⟪π₁ ψ, π₀ φ⟫_ℂ = 0 := by
      linear_combination Complex.I * ha + hb
    have hB : ⟪π₁ ψ, π₀ φ⟫_ℂ = 0 :=
      (mul_eq_zero.mp h2).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero)
    exact ⟨by linear_combination ha - hB, hB⟩
  have hdiag : ∀ ψ ∈ Q, ∀ φ ∈ Q, ⟪π₀ ψ, π₀ φ⟫_ℂ = ⟪π₁ ψ, π₁ φ⟫_ℂ := by
    intro ψ hψ φ hφ
    have hw01 : symplecticWeight (extendError (0 : Fin m ⊕ Fin m → ZMod 2) 0 1) = 1 := by
      simp [symplecticWeight_extendError]
    have h0 := hQ.2 (extendError 0 0 1) (by omega) (by omega) ψ hψ φ hφ
    rw [inner_eq_add_halfProj] at h0
    simp only [halfProj_pauliStringOp, extendError_last_inl, extendError_last_inr,
      one_ne_zero, ↓reduceIte, restrictError_extendError, pauliStringOp_zero,
      LinearMap.id_apply, bitSpin_false, bitSpin_true, Complex.ofReal_one, Complex.ofReal_neg,
      one_smul, neg_smul, inner_neg_right] at h0
    exact sub_eq_zero.mp h0
  have hinj₀ : LinearMap.ker (π₀.comp Q.subtype) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro ⟨ψ, hψ⟩ h0
    exact Subtype.ext <| inner_self_eq_zero.mp <| by
      rw [inner_eq_add_halfProj, ← hdiag ψ hψ ψ hψ, show π₀ ψ = 0 from h0, inner_zero_left,
        add_zero]
  have hinj₁ : LinearMap.ker (π₁.comp Q.subtype) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro ⟨ψ, hψ⟩ h0
    exact Subtype.ext <| inner_self_eq_zero.mp <| by
      rw [inner_eq_add_halfProj, hdiag ψ hψ ψ hψ, show π₁ ψ = 0 from h0, inner_zero_left,
        add_zero]
  have hdim₀ : Module.finrank ℂ Q₀ = 2 ^ k := by
    have hr : Q₀ = LinearMap.range (π₀.comp Q.subtype) := by ext x; simp [Q₀]
    rw [hr, LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp hinj₀), hQ.1]
  have hdim₁ : Module.finrank ℂ Q₁ = 2 ^ k := by
    have hr : Q₁ = LinearMap.range (π₁.comp Q.subtype) := by ext x; simp [Q₁]
    rw [hr, LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp hinj₁), hQ.1]
  have hdisj : Disjoint Q₀ Q₁ := by
    rw [Submodule.disjoint_def]
    rintro x hx₀ hx₁
    obtain ⟨ψ, hψ, rfl⟩ := Submodule.mem_map.mp hx₀
    obtain ⟨φ, hφ, hφeq⟩ := Submodule.mem_map.mp hx₁
    exact inner_self_eq_zero.mp (by rw [show ⟪π₀ ψ, π₀ ψ⟫_ℂ = ⟪π₀ ψ, π₁ φ⟫_ℂ from by rw [hφeq],
      (hcross ψ hψ φ hφ).1])
  refine ⟨Q₀ ⊔ Q₁, ?_, fun e₀ hw0 hed₀ ψ' hψ' φ' hφ' ↦ ?_⟩
  · have hsum := Submodule.finrank_sup_add_finrank_inf_eq Q₀ Q₁
    rw [hdisj.eq_bot, finrank_bot, add_zero, hdim₀, hdim₁] at hsum
    rw [hsum, pow_succ, mul_two]
  · have hlt_all : ∀ p q : ZMod 2,
        0 < symplecticWeight (extendError e₀ p q) ∧
          symplecticWeight (extendError e₀ p q) < d := fun p q ↦ by
      rw [symplecticWeight_extendError]; split_ifs <;> omega
    have hblock : ∀ ψ ∈ Q, ∀ φ ∈ Q,
        ⟪π₀ ψ, pauliStringOp e₀ (π₀ φ)⟫_ℂ = 0 ∧
        ⟪π₁ ψ, pauliStringOp e₀ (π₁ φ)⟫_ℂ = 0 ∧
        ⟪π₀ ψ, pauliStringOp e₀ (π₁ φ)⟫_ℂ = 0 ∧
        ⟪π₁ ψ, pauliStringOp e₀ (π₀ φ)⟫_ℂ = 0 := by
      intro ψ hψ φ hφ
      have he00 := hQ.2 (extendError e₀ 0 0) (hlt_all 0 0).1 (hlt_all 0 0).2 ψ hψ φ hφ
      have he01 := hQ.2 (extendError e₀ 0 1) (hlt_all 0 1).1 (hlt_all 0 1).2 ψ hψ φ hφ
      have he10 := hQ.2 (extendError e₀ 1 0) (hlt_all 1 0).1 (hlt_all 1 0).2 ψ hψ φ hφ
      have he11 := hQ.2 (extendError e₀ 1 1) (hlt_all 1 1).1 (hlt_all 1 1).2 ψ hψ φ hφ
      rw [inner_eq_add_halfProj] at he00 he01 he10 he11
      simp only [halfProj_pauliStringOp, extendError_last_inl, extendError_last_inr,
        one_ne_zero, ↓reduceIte, Bool.not_false, Bool.not_true, restrictError_extendError,
        bitSpin_false, bitSpin_true, Complex.ofReal_one, Complex.ofReal_neg, one_smul, neg_smul,
        mul_one, mul_neg, neg_neg, inner_neg_right, inner_smul_right] at he00 he01 he10 he11
      have h00 : ⟪π₀ ψ, pauliStringOp e₀ (π₀ φ)⟫_ℂ = 0 :=
        (mul_eq_zero.mp (by linear_combination he00 + he01 :
          (2 : ℂ) * ⟪π₀ ψ, pauliStringOp e₀ (π₀ φ)⟫_ℂ = 0)).resolve_left (by norm_num)
      have h10' : ⟪π₁ ψ, pauliStringOp e₀ (π₀ φ)⟫_ℂ = 0 :=
        (mul_eq_zero.mp (by linear_combination Complex.I * he10 + he11 :
          (2 : ℂ) * Complex.I * ⟪π₁ ψ, pauliStringOp e₀ (π₀ φ)⟫_ℂ = 0)).resolve_left
            (mul_ne_zero (by norm_num) Complex.I_ne_zero)
      exact ⟨h00, by linear_combination he00 - h00, by linear_combination he10 - h10', h10'⟩
    obtain ⟨u₀, hu₀, u₁, hu₁, rfl⟩ := Submodule.mem_sup.mp hψ'
    obtain ⟨v₀, hv₀, v₁, hv₁, rfl⟩ := Submodule.mem_sup.mp hφ'
    obtain ⟨ψ₀, hψ₀, rfl⟩ := Submodule.mem_map.mp hu₀
    obtain ⟨ψ₁, hψ₁, rfl⟩ := Submodule.mem_map.mp hu₁
    obtain ⟨φ₀, hφ₀, rfl⟩ := Submodule.mem_map.mp hv₀
    obtain ⟨φ₁, hφ₁, rfl⟩ := Submodule.mem_map.mp hv₁
    simp only [map_add, inner_add_left, inner_add_right,
      (hblock ψ₀ hψ₀ φ₀ hφ₀).1, (hblock ψ₀ hψ₀ φ₁ hφ₁).2.2.1,
      (hblock ψ₁ hψ₁ φ₀ hφ₀).2.2.2, (hblock ψ₁ hψ₁ φ₁ hφ₁).2.1, add_zero]

/-- **CRSS Propagation Rule (3)** (pure code puncturing, CRSS Theorem 6(c)):
any pure `[[n, k, d]]_2` binary quantum code with `2 ≤ n` and `2 ≤ d` yields a pure
`[[n - 1, k + 1, d - 1]]_2` binary quantum code. -/
theorem IsPureBinaryQECC.exists_puncture {n k d : ℕ} {Q : Submodule ℂ (QubitSpace n)}
    (hQ : IsPureBinaryQECC Q k d) (hn : 2 ≤ n) (hd : 2 ≤ d) :
    ∃ Q' : Submodule ℂ (QubitSpace (n - 1)), IsPureBinaryQECC Q' (k + 1) (d - 1) := by
  have hn1 : 1 ≤ n := Nat.one_le_of_lt hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn1
  exact pure_puncture_succ hQ hd

/-- Non-pure corollary of CRSS Propagation Rule (3): any pure `[[n, k, d]]_2` code with
`2 ≤ n` and `2 ≤ d` yields an `[[n - 1, k + 1, d - 1]]_2` binary quantum code. -/
theorem IsPureBinaryQECC.exists_puncture_isBinaryQECC {n k d : ℕ}
    {Q : Submodule ℂ (QubitSpace n)}
    (hQ : IsPureBinaryQECC Q k d) (hn : 2 ≤ n) (hd : 2 ≤ d) :
    ∃ Q' : Submodule ℂ (QubitSpace (n - 1)), IsBinaryQECC Q' (k + 1) (d - 1) :=
  let ⟨Q', hQ'⟩ := hQ.exists_puncture hn hd
  ⟨Q', hQ'.isBinaryQECC⟩

/-- **Sharpness Counterexample (`2 ≤ d` is necessary in Rule (3))**:
there exists a pure `[[2, 1, 1]]_2` binary quantum code, whereas no `[[1, 2, 0]]_2` code exists
because `2^2 = 4 > 2 = dim_ℂ QubitSpace 1`. -/
theorem exists_isPureBinaryQECC_two_one_one_and_not_puncture :
    (∃ Q : Submodule ℂ (QubitSpace 2), IsPureBinaryQECC Q 1 1) ∧
      ¬ ∃ Q' : Submodule ℂ (QubitSpace 1), IsBinaryQECC Q' 2 0 := by
  constructor
  · let x₀ : Fin 2 → Bool := fun _ ↦ false
    let x₁ : Fin 2 → Bool := fun _ ↦ true
    let v : Fin 2 → QubitSpace 2 := ![ket x₀, ket x₁]
    have hne : x₀ ≠ x₁ := fun h ↦ Bool.false_ne_true (congrFun h 0)
    have hli : LinearIndependent ℂ v := by
      refine Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_
      have h0 : (∑ j : Fin 2, g j • v j).ofLp x₀ = 0 := by rw [hg]; rfl
      have h1 : (∑ j : Fin 2, g j • v j).ofLp x₁ = 0 := by rw [hg]; rfl
      fin_cases i
      · simpa [v, Fin.sum_univ_two, hne, hne.symm] using h0
      · simpa [v, Fin.sum_univ_two, hne, hne.symm] using h1
    refine ⟨Submodule.span ℂ (Set.range v), ?_, fun _ _ hed ↦ False.elim (by omega)⟩
    rw [finrank_span_eq_card hli, Fintype.card_fin]; norm_num
  · rintro ⟨Q', hQ'⟩
    have := hQ'.le_length
    omega

private lemma pauliStringOp_z0_fin1 :
    pauliStringOp (Sum.elim (0 : Fin 1 → ZMod 2) (fun _ ↦ 1)) = pauliZOp (0 : Fin 1) := by
  rw [pauliStringOp_fin_one]
  simp

/-- **Sharpness Counterexample (purity is necessary in Rule (3))**:
there exists an (impure) `[[2, 0, 3]]_2` binary quantum code, whereas no `[[1, 1, 2]]_2` code
exists because `dim Q' = 2` forces `Q' = ⊤`, on which `Z_0` has weight `1 < 2` and opposite
eigenvalues `±1`. -/
theorem exists_impure_isBinaryQECC_two_zero_three_and_not_puncture :
    (∃ Q : Submodule ℂ (QubitSpace 2), IsBinaryQECC Q 0 3) ∧
      ¬ ∃ Q' : Submodule ℂ (QubitSpace 1), IsBinaryQECC Q' 1 2 := by
  constructor
  · let ket00 : QubitSpace 2 := ket (fun _ ↦ false)
    refine ⟨Submodule.span ℂ {ket00}, by rw [finrank_span_singleton (ket_ne_zero _), pow_zero],
      fun e _ ↦ ⟨⟪ket00, pauliStringOp e ket00⟫_ℂ, fun ψ hψ φ hφ ↦ ?_⟩⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hψ
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hφ
    simp only [map_smul, inner_smul_left, inner_smul_right, inner_ket_self, mul_one, ket00]
    ring
  · rintro ⟨Q', hQ'⟩
    have htop : Q' = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [hQ'.1, finrank_qubitSpace])
    let e : Fin 1 ⊕ Fin 1 → ZMod 2 := Sum.elim (0 : Fin 1 → ZMod 2) (fun _ ↦ 1)
    have hwt : symplecticWeight e = 1 := by
      rw [symplecticWeight_sumElim, Finset.filter_eq_self.mpr (fun _ _ ↦ .inr (by decide))]
      simp
    obtain ⟨c, hc⟩ := hQ'.2 e (by rw [hwt]; omega)
    have hfalse := hc (ket (fun _ ↦ false)) (htop ▸ Submodule.mem_top)
      (ket (fun _ ↦ false)) (htop ▸ Submodule.mem_top)
    have htrue := hc (ket (fun _ ↦ true)) (htop ▸ Submodule.mem_top)
      (ket (fun _ ↦ true)) (htop ▸ Submodule.mem_top)
    simp only [e, pauliStringOp_z0_fin1, pauliZOp_ket, bitSpin_false, bitSpin_true,
      Complex.ofReal_one, Complex.ofReal_neg, one_smul, neg_smul, inner_neg_right,
      inner_ket_self, mul_one] at hfalse htrue
    norm_num [← hfalse] at htrue

/-- Concrete separation witness: the `[[2, 0, 3]]_2` one-dimensional code `ℂ |00⟩` satisfies
`IsBinaryQECC` without being pure (`¬ IsPureBinaryQECC`), because `Z_0` has symplectic weight
`1 < 3` and expectation `+1 ≠ 0`. -/
theorem exists_isBinaryQECC_not_isPureBinaryQECC :
    ∃ Q : Submodule ℂ (QubitSpace 2), IsBinaryQECC Q 0 3 ∧ ¬ IsPureBinaryQECC Q 0 3 := by
  let ket00 : QubitSpace 2 := ket (fun _ ↦ false)
  let Q : Submodule ℂ (QubitSpace 2) := Submodule.span ℂ {ket00}
  refine ⟨Q, ⟨by rw [finrank_span_singleton (ket_ne_zero _), pow_zero], fun e _ ↦
    ⟨⟪ket00, pauliStringOp e ket00⟫_ℂ, fun ψ hψ φ hφ ↦ ?_⟩⟩, fun hpure ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hψ
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hφ
    simp only [map_smul, inner_smul_left, inner_smul_right, inner_ket_self, mul_one, ket00]
    ring
  · let e : Fin 2 ⊕ Fin 2 → ZMod 2 :=
      Sum.elim (0 : Fin 2 → ZMod 2) (fun i ↦ if i = 0 then 1 else 0)
    have hwt : symplecticWeight e = 1 := by
      rw [symplecticWeight_sumElim]
      have hset : (Finset.univ.filter fun i : Fin 2 ↦
          (0 : Fin 2 → ZMod 2) i ≠ 0 ∨ (if i = 0 then (1 : ZMod 2) else 0) ≠ 0) = {0} := by
        ext i; fin_cases i <;> simp
      rw [hset, Finset.card_singleton]
    have h00 := hpure.2 e (by rw [hwt]; omega) (by rw [hwt]; omega)
      ket00 (Submodule.subset_span (Set.mem_singleton _))
      ket00 (Submodule.subset_span (Set.mem_singleton _))
    have heop : pauliStringOp e = pauliZOp (0 : Fin 2) := by
      rw [pauliStringOp_fin_two]
      simp [e]
    rw [heop, pauliZOp_ket, bitSpin_false, Complex.ofReal_one, one_smul, inner_ket_self] at h00
    exact one_ne_zero h00

end Propagation

end QuantumInformation
