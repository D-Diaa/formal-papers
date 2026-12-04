module

public import PaperLib.InformationTheory.UnitaryDesign.QuditPauli
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Trace

/-!
# Entanglement-Assisted Qudit Stabilizer Codes and Quantum Singleton Predicates

This module develops Hilbert-space entanglement-assisted qudit stabilizer codes over finite
fields of prime characteristic `p`, Knill--Laflamme error detection and correction on Alice's
register, and the quantum Singleton bound and defect hierarchy.

## Main declarations

- `QuantumCoding.pauliWeight`: Pauli support weight `#{j : J | a j ≠ 0 ∨ b j ≠ 0}` and its API
  (`pauliWeight_zero`, `pauliWeight_eq_zero_iff`, `pauliWeight_neg`, `pauliWeight_add_le`,
  `hammingNorm_le_pauliWeight_left`, `hammingNorm_le_pauliWeight_right`).
- `QuantumCoding.EAStabilizerCode`, `QuantumCoding.EAStabilizerCode.codeSubspace`,
  `QuantumCoding.EAStabilizerCode.projector`: entanglement-assisted stabilizer subgroups of
  `Matrix.quditPauliGroup α β (Fin n ⊕ Fin c)` disjoint from the scalar center, their stabilized
  code subspaces in `EuclideanSpace ℂ ((Fin n ⊕ Fin c) → I → ZMod p)`, orthogonal projector
  properties (`projector_mul_projector`, `projector_isHermitian`,
  `range_toEuclideanLin_projector`), and exact trace/dimension laws (`trace_projector`,
  `natCard_stabilizer_mul_finrank_codeSubspace`).
- `QuantumCoding.DetectsAliceErrorsUpTo`, `QuantumCoding.CorrectsAliceErrorsUpTo`:
  Knill--Laflamme error-detection and error-correction conditions on Alice's `n`-qudit register,
  the detection-to-correction reduction (`DetectsAliceErrorsUpTo.correctsAliceErrorsUpTo`), and
  linear-combination Kraus closure (`CorrectsAliceErrorsUpTo.knillLaflamme_linearComb`).
- `QuantumCoding.quantumSingletonBound`, `QuantumCoding.quantumSingletonDefect`,
  `QuantumCoding.IsQuantumMDS`, `QuantumCoding.IsAlmostQuantumMDS`,
  `QuantumCoding.IsAlmostNearQuantumMDS`, `QuantumCoding.IsMaximalEntanglement`.
-/

public section

namespace QuantumCoding

open scoped InnerProductSpace Finset Matrix

/-! ### 1. Pauli weight and support -/

section PauliWeight

variable {J F : Type*} [Fintype J] [DecidableEq F]

/-- Pauli support weight `#{j : J | a j ≠ 0 ∨ b j ≠ 0}` of a pair of coordinate vectors
`a, b : J → F`. -/
def pauliWeight [Zero F] (a b : J → F) : ℕ :=
  #{j : J | a j ≠ 0 ∨ b j ≠ 0}

/-- Definitional expansion of `QuantumCoding.pauliWeight`. -/
theorem pauliWeight_def [Zero F] (a b : J → F) :
    pauliWeight a b = #{j : J | a j ≠ 0 ∨ b j ≠ 0} := by rfl

/-- The Pauli weight of the zero pair `(0, 0)` is `0`. -/
@[simp, grind =]
theorem pauliWeight_zero [Zero F] : pauliWeight (0 : J → F) 0 = 0 := by
  simp [pauliWeight_def]

/-- A Pauli vector pair `(a, b)` has weight `0` iff both `a = 0` and `b = 0`. -/
@[simp, grind =]
theorem pauliWeight_eq_zero_iff [Zero F] (a b : J → F) :
    pauliWeight a b = 0 ↔ a = 0 ∧ b = 0 := by
  rw [pauliWeight_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  refine ⟨fun h ↦ ⟨funext fun j ↦ ?_, funext fun j ↦ ?_⟩, fun ⟨h1, h2⟩ j _ ↦ by simp [h1, h2]⟩
  · have hj := h (Finset.mem_univ j); simp only [not_or, not_ne_iff] at hj; exact hj.1
  · have hj := h (Finset.mem_univ j); simp only [not_or, not_ne_iff] at hj; exact hj.2

/-- A Pauli vector pair `(a, b)` has positive weight iff at least one component is nonzero. -/
theorem pauliWeight_pos_iff [Zero F] (a b : J → F) :
    0 < pauliWeight a b ↔ a ≠ 0 ∨ b ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, pauliWeight_eq_zero_iff, not_and_or]

/-- Negation preserves `QuantumCoding.pauliWeight`. -/
@[simp, grind =]
theorem pauliWeight_neg [AddGroup F] (a b : J → F) :
    pauliWeight (-a) (-b) = pauliWeight a b := by
  simp [pauliWeight_def]

/-- Triangle inequality for `QuantumCoding.pauliWeight`. -/
theorem pauliWeight_add_le [AddMonoid F] (a₁ b₁ a₂ b₂ : J → F) :
    pauliWeight (a₁ + a₂) (b₁ + b₂) ≤ pauliWeight a₁ b₁ + pauliWeight a₂ b₂ := by
  classical
  rw [pauliWeight_def, pauliWeight_def, pauliWeight_def]
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply, Finset.mem_union] at hj ⊢
  rcases hj with ha | hb
  · by_cases h1 : a₁ j = 0
    · exact Or.inr (Or.inl fun h2 ↦ ha (by simp [h1, h2]))
    · exact Or.inl (Or.inl h1)
  · by_cases h1 : b₁ j = 0
    · exact Or.inr (Or.inr fun h2 ↦ hb (by simp [h1, h2]))
    · exact Or.inl (Or.inr h1)

/-- Subtraction triangle inequality for `QuantumCoding.pauliWeight`. -/
theorem pauliWeight_sub_le [AddGroup F] (a₁ b₁ a₂ b₂ : J → F) :
    pauliWeight (a₁ - a₂) (b₁ - b₂) ≤ pauliWeight a₁ b₁ + pauliWeight a₂ b₂ := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  simpa [pauliWeight_neg] using pauliWeight_add_le a₁ b₁ (-a₂) (-b₂)

/-- The Hamming weight of `a` never exceeds `pauliWeight a b`. -/
theorem hammingNorm_le_pauliWeight_left [Zero F] (a b : J → F) :
    hammingNorm a ≤ pauliWeight a b := by
  rw [hammingNorm, pauliWeight_def]
  exact Finset.card_le_card fun j hj ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact Or.inl hj

/-- The Hamming weight of `b` never exceeds `pauliWeight a b`. -/
theorem hammingNorm_le_pauliWeight_right [Zero F] (a b : J → F) :
    hammingNorm b ≤ pauliWeight a b := by
  rw [hammingNorm, pauliWeight_def]
  exact Finset.card_le_card fun j hj ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact Or.inr hj

/-- `pauliWeight a b` is at most the number of qudit sites `Fintype.card J`. -/
theorem pauliWeight_le_card [Zero F] (a b : J → F) :
    pauliWeight a b ≤ Fintype.card J := by
  rw [pauliWeight_def]; exact Finset.card_filter_le _ _

/-- `pauliWeight 0 b` coincides with the Hamming weight `hammingNorm b`. -/
theorem pauliWeight_zero_left [Zero F] (b : J → F) :
    pauliWeight (0 : J → F) b = hammingNorm b := by
  simp [pauliWeight_def, hammingNorm]

/-- `pauliWeight a 0` coincides with the Hamming weight `hammingNorm a`. -/
theorem pauliWeight_zero_right [Zero F] (a : J → F) :
    pauliWeight a (0 : J → F) = hammingNorm a := by
  simp [pauliWeight_def, hammingNorm]

end PauliWeight

/-! ### 2. Private Weyl--Heisenberg and Pauli-group helpers -/

section PrivatePauliHelpers

private lemma piKronecker_smul {ι R : Type*} [Fintype ι] [CommSemiring R] {α : ι → Type*}
    (c : ι → R) (M : ∀ i, Matrix (α i) (α i) R) :
    Matrix.piKronecker (fun i ↦ c i • M i) = (∏ i, c i) • Matrix.piKronecker M := by
  ext σ τ; simp [Matrix.piKronecker_apply, Finset.prod_mul_distrib]

private lemma singleQuditPauli_mul_phase {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F]
    [Algebra (ZMod p) F] [Fintype I] [DecidableEq I]
    (α β : Module.Basis I (ZMod p) F) (a b a' b' : F) :
    Matrix.singleQuditPauli α β a b * Matrix.singleQuditPauli α β a' b' =
      WeylHeisenberg.rootOfUnity (∑ i : I, α.repr a' i * β.repr b i) •
        Matrix.singleQuditPauli α β (a + a') (b + b') := by
  rw [Matrix.singleQuditPauli_def, Matrix.singleQuditPauli_def, Matrix.piKronecker_mul]
  simp_rw [Matrix.weylHeisenberg_mul]
  rw [piKronecker_smul, WeylHeisenberg.rootOfUnity_prod, Matrix.singleQuditPauli_def]
  congr 2; ext i; simp

private lemma singleQuditPauli_conjTranspose_phase {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F]
    [Algebra (ZMod p) F] [Fintype I]
    (α β : Module.Basis I (ZMod p) F) (a b : F) :
    (Matrix.singleQuditPauli α β a b)ᴴ =
      WeylHeisenberg.rootOfUnity (∑ i : I, α.repr a i * β.repr b i) •
        Matrix.singleQuditPauli α β (-a) (-b) := by
  rw [Matrix.singleQuditPauli_def, Matrix.piKronecker_conjTranspose]
  simp_rw [Matrix.weylHeisenberg_conjTranspose]
  rw [piKronecker_smul, WeylHeisenberg.rootOfUnity_prod, Matrix.singleQuditPauli_def]
  congr 2; ext i; simp

private lemma quditPauli_mul_phase {p : ℕ} [Fact p.Prime] {F I J : Type*} [Field F]
    [Algebra (ZMod p) F] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (α β : Module.Basis I (ZMod p) F) (a b a' b' : J → F) :
    Matrix.quditPauli α β a b * Matrix.quditPauli α β a' b' =
      WeylHeisenberg.rootOfUnity (∑ j : J, ∑ i : I, α.repr (a' j) i * β.repr (b j) i) •
        Matrix.quditPauli α β (a + a') (b + b') := by
  rw [Matrix.quditPauli_def, Matrix.quditPauli_def, Matrix.piKronecker_mul]
  simp_rw [singleQuditPauli_mul_phase]
  rw [piKronecker_smul, WeylHeisenberg.rootOfUnity_prod, Matrix.quditPauli_def]
  rfl

private lemma quditPauli_conjTranspose_phase {p : ℕ} [Fact p.Prime] {F I J : Type*} [Field F]
    [Algebra (ZMod p) F] [Fintype I] [Fintype J]
    (α β : Module.Basis I (ZMod p) F) (a b : J → F) :
    (Matrix.quditPauli α β a b)ᴴ =
      WeylHeisenberg.rootOfUnity (∑ j : J, ∑ i : I, α.repr (a j) i * β.repr (b j) i) •
        Matrix.quditPauli α β (-a) (-b) := by
  rw [Matrix.quditPauli_def, Matrix.piKronecker_conjTranspose]
  simp_rw [singleQuditPauli_conjTranspose_phase]
  rw [piKronecker_smul, WeylHeisenberg.rootOfUnity_prod, Matrix.quditPauli_def]
  rfl

private lemma quditPauli_conjTranspose_mul_exists_phase {p : ℕ} [Fact p.Prime] {F I J : Type*}
    [Field F] [Algebra (ZMod p) F] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (α β : Module.Basis I (ZMod p) F) (a₁ b₁ a₂ b₂ : J → F) :
    ∃ c : ℂ,
      (Matrix.quditPauli α β a₁ b₁)ᴴ * Matrix.quditPauli α β a₂ b₂ =
        c • Matrix.quditPauli α β (a₂ - a₁) (b₂ - b₁) := by
  classical
  refine ⟨WeylHeisenberg.rootOfUnity
      ((∑ j : J, ∑ i : I, α.repr (a₁ j) i * β.repr (b₁ j) i) +
       (∑ j : J, ∑ i : I, α.repr (a₂ j) i * β.repr ((-b₁) j) i)), ?_⟩
  rw [quditPauli_conjTranspose_phase, smul_mul_assoc, quditPauli_mul_phase, smul_smul,
    ← WeylHeisenberg.rootOfUnity_add]
  simp [sub_eq_add_neg, add_comm]

private lemma quditHalfPhase_pow_val {p : ℕ} [NeZero p] (r : ZMod (2 * p)) :
    Matrix.quditHalfPhase p ^ r.val = WeylHeisenberg.rootOfUnity r := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  rw [Matrix.quditHalfPhase_def, ← Complex.exp_nat_mul, WeylHeisenberg.rootOfUnity_def]
  congr 1; push_cast; field_simp [hp]

private def liftPhaseIndex {p : ℕ} (c : ZMod p) : ZMod (2 * p) :=
  ((2 * c.val : ℕ) : ZMod (2 * p))

private lemma quditHalfPhase_pow_liftPhaseIndex {p : ℕ} [NeZero p] (c : ZMod p) :
    Matrix.quditHalfPhase p ^ (liftPhaseIndex c).val = WeylHeisenberg.rootOfUnity c := by
  have hlt : 2 * c.val < 2 * p := Nat.mul_lt_mul_of_pos_left (ZMod.val_lt c) (by omega)
  rw [liftPhaseIndex, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, pow_mul, Matrix.quditHalfPhase_sq,
    WeylHeisenberg.rootOfUnity_pow, mul_one, ZMod.natCast_zmod_val]

private lemma mem_quditPauliGroup_exists {p : ℕ} [Fact p.Prime] {F I J : Type*} [Field F]
    [Finite F] [Algebra (ZMod p) F] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {α β : Module.Basis I (ZMod p) F} {U : Matrix.unitaryGroup (J → I → ZMod p) ℂ}
    (hU : U ∈ Matrix.quditPauliGroup α β J) :
    ∃ (r : ZMod (2 * p)) (a b : J → F),
      (U : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) =
        (Matrix.quditHalfPhase p ^ r.val) • Matrix.quditPauli α β a b := by
  have : NeZero (2 * p) := ⟨mul_ne_zero (by omega) (NeZero.ne p)⟩
  let H : Subgroup (Matrix.unitaryGroup (J → I → ZMod p) ℂ) :=
    { carrier := {V | ∃ (r : ZMod (2 * p)) (a b : J → F),
        (V : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) =
          (Matrix.quditHalfPhase p ^ r.val) • Matrix.quditPauli α β a b}
      one_mem' := ⟨0, 0, 0, by simp⟩
      mul_mem' := by
        rintro V₁ V₂ ⟨r₁, a₁, b₁, h₁⟩ ⟨r₂, a₂, b₂, h₂⟩
        let c : ZMod p := ∑ j : J, ∑ i : I, α.repr (a₂ j) i * β.repr (b₁ j) i
        refine ⟨r₁ + r₂ + liftPhaseIndex c, a₁ + a₂, b₁ + b₂, ?_⟩
        change (V₁ : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) *
          (V₂ : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) = _
        rw [h₁, h₂, smul_mul_smul_comm, quditPauli_mul_phase, smul_smul,
          ← quditHalfPhase_pow_liftPhaseIndex c]
        simp only [quditHalfPhase_pow_val]
        rw [← WeylHeisenberg.rootOfUnity_add, ← WeylHeisenberg.rootOfUnity_add]
      inv_mem' := by
        rintro V ⟨r, a, b, h⟩
        let c : ZMod p := ∑ j : J, ∑ i : I, α.repr (a j) i * β.repr (b j) i
        refine ⟨-r + liftPhaseIndex c, -a, -b, ?_⟩
        change (V : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ)ᴴ = _
        rw [h, Matrix.conjTranspose_smul, quditPauli_conjTranspose_phase, smul_smul,
          ← quditHalfPhase_pow_liftPhaseIndex c]
        simp only [quditHalfPhase_pow_val, WeylHeisenberg.rootOfUnity_star]
        rw [← WeylHeisenberg.rootOfUnity_add] }
  have hle : Matrix.quditPauliGroup α β J ≤ H := by
    rw [Matrix.quditPauliGroup_def, Subgroup.closure_le]
    rintro V (hV | hV)
    · obtain ⟨a, b, hab⟩ := (Matrix.mem_quditPauliSet_iff α β).mp hV
      exact ⟨0, a, b, by simpa using hab.symm⟩
    · rw [Set.mem_singleton_iff] at hV; subst hV
      have : Fact (1 < 2 * p) := ⟨by have := (Fact.out : p.Prime).two_le; omega⟩
      exact ⟨1, 0, 0, by simp [ZMod.val_one]⟩
  exact hle hU

private lemma finite_quditPauliGroup {p : ℕ} [Fact p.Prime] {F I J : Type*} [Field F] [Finite F]
    [Algebra (ZMod p) F] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (α β : Module.Basis I (ZMod p) F) :
    Finite (Matrix.quditPauliGroup α β J) := by
  let f : ZMod (2 * p) × (J → F) × (J → F) →
      Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ :=
    fun x ↦ (Matrix.quditHalfPhase p ^ x.1.val) • Matrix.quditPauli α β x.2.1 x.2.2
  have hrange : (Set.range f).Finite := Set.finite_range f
  let S := Set.range fun g : Matrix.quditPauliGroup α β J ↦
    (g.1 : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ)
  have hsub : S ⊆ Set.range f := by
    rintro _ ⟨g, rfl⟩
    obtain ⟨r, a, b, hg⟩ := mem_quditPauliGroup_exists g.2
    exact ⟨(r, a, b), hg.symm⟩
  have hfin : Finite S := (hrange.subset hsub).to_subtype
  exact Finite.of_injective (fun g : Matrix.quditPauliGroup α β J ↦
    (⟨(g.1 : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ), ⟨g, rfl⟩⟩ : S))
    fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : S ↦ z.1) h))

private lemma mem_center_of_scalar {p : ℕ} [Fact p.Prime] {F I J : Type*} [Field F] [Finite F]
    [Algebra (ZMod p) F] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {α β : Module.Basis I (ZMod p) F} {U : Matrix.quditPauliGroup α β J} {c : ℂ}
    (hU : (U.1 : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) = c • 1) :
    U ∈ Subgroup.center (Matrix.quditPauliGroup α β J) := by
  rw [Subgroup.mem_center_iff]
  intro V
  apply Subtype.ext; apply Subtype.ext
  change (V.1 : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) *
      (U.1 : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) =
    (U.1 : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) *
      (V.1 : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ)
  rw [hU, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]

end PrivatePauliHelpers

/-! ### 3. Entanglement-assisted stabilizer codes and projector dimension laws -/

section EAStabilizerCode

/-- An entanglement-assisted `[[n, k, d; c]]_F` stabilizer code defined by an abelian subgroup of
`Matrix.quditPauliGroup α β (Fin n ⊕ Fin c)` meeting the scalar center trivially. -/
@[ext]
structure EAStabilizerCode {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F] [Finite F]
    [Algebra (ZMod p) F] [Fintype I] [DecidableEq I]
    (α β : Module.Basis I (ZMod p) F) (n c : ℕ) where
  /-- Stabilizer subgroup inside the `(n + c)`-qudit Pauli group. -/
  stabilizer : Subgroup (Matrix.quditPauliGroup α β (Fin n ⊕ Fin c))
  /-- Stabilizer elements pairwise commute. -/
  commutative : ∀ g ∈ stabilizer, ∀ h ∈ stabilizer, g * h = h * g
  /-- The stabilizer meets the scalar Pauli center trivially. -/
  disjoint_center :
    stabilizer ⊓ Subgroup.center (Matrix.quditPauliGroup α β (Fin n ⊕ Fin c)) = ⊥

namespace EAStabilizerCode

variable {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F] [Finite F] [Algebra (ZMod p) F]
  [Fintype I] [DecidableEq I] {α β : Module.Basis I (ZMod p) F} {n c : ℕ}

/-- Finiteness of the stabilizer subgroup as a set. -/
theorem stabilizer_finite (S : EAStabilizerCode α β n c) :
    (S.stabilizer : Set (Matrix.quditPauliGroup α β (Fin n ⊕ Fin c))).Finite := by
  have : Finite (Matrix.quditPauliGroup α β (Fin n ⊕ Fin c)) := finite_quditPauliGroup α β
  exact Set.toFinite _

/-- Finiteness of the stabilizer subgroup `S.stabilizer`. -/
theorem finite_stabilizer (S : EAStabilizerCode α β n c) : Finite S.stabilizer :=
  S.stabilizer_finite.to_subtype

/-- The protected code subspace `{ψ | ∀ g ∈ S.stabilizer, g ψ = ψ}` in the `(n + c)`-qudit
Hilbert space. -/
def codeSubspace (S : EAStabilizerCode α β n c) :
    Submodule ℂ (EuclideanSpace ℂ ((Fin n ⊕ Fin c) → I → ZMod p)) where
  carrier := {ψ | ∀ g ∈ S.stabilizer, (g.1 : Matrix _ _ ℂ).toEuclideanLin ψ = ψ}
  zero_mem' g _ := by simp
  add_mem' hx hy g hg := by simp [map_add, hx g hg, hy g hg]
  smul_mem' r _ hx g hg := by simp [map_smul, hx g hg]

/-- Definitional expansion of `EAStabilizerCode.codeSubspace`. -/
theorem codeSubspace_def (S : EAStabilizerCode α β n c) :
    S.codeSubspace =
      { toAddSubmonoid :=
          { carrier := {ψ | ∀ g ∈ S.stabilizer, (g.1 : Matrix _ _ ℂ).toEuclideanLin ψ = ψ}
            zero_mem' := fun g _ ↦ by simp
            add_mem' := fun hx hy g hg ↦ by simp [map_add, hx g hg, hy g hg] }
        smul_mem' := fun r _ hx g hg ↦ by simp [map_smul, hx g hg] } := by rfl

/-- Membership in `S.codeSubspace` holds iff every stabilizer operator fixes `ψ`. -/
@[simp, grind =]
theorem mem_codeSubspace_iff (S : EAStabilizerCode α β n c)
    (ψ : EuclideanSpace ℂ ((Fin n ⊕ Fin c) → I → ZMod p)) :
    ψ ∈ S.codeSubspace ↔ ∀ g ∈ S.stabilizer, (g.1 : Matrix _ _ ℂ).toEuclideanLin ψ = ψ := by
  rfl

/-- The orthogonal projector matrix `(Nat.card S.stabilizer)⁻¹ • ∑ g ∈ S.stabilizer, g` onto
`S.codeSubspace`. -/
noncomputable def projector (S : EAStabilizerCode α β n c) :
    Matrix ((Fin n ⊕ Fin c) → I → ZMod p) ((Fin n ⊕ Fin c) → I → ZMod p) ℂ :=
  (Nat.card S.stabilizer : ℂ)⁻¹ •
    ∑ g ∈ S.stabilizer_finite.toFinset, (g.1 : Matrix _ _ ℂ)

/-- Definitional expansion of `EAStabilizerCode.projector`. -/
theorem projector_def (S : EAStabilizerCode α β n c) :
    S.projector =
      (Nat.card S.stabilizer : ℂ)⁻¹ •
        ∑ g ∈ S.stabilizer_finite.toFinset, (g.1 : Matrix _ _ ℂ) := by rfl

/-- Expression of `S.projector` as a `Fintype` sum over `S.stabilizer`. -/
theorem projector_eq_sum (S : EAStabilizerCode α β n c) [Fintype S.stabilizer] :
    S.projector =
      (Nat.card S.stabilizer : ℂ)⁻¹ • ∑ g : S.stabilizer, (g.1.1 : Matrix _ _ ℂ) := by
  rw [projector_def]
  congr 1
  rw [← Finset.sum_coe_sort S.stabilizer_finite.toFinset]
  refine Fintype.sum_equiv
    { toFun := fun g ↦ ⟨g.1, S.stabilizer_finite.mem_toFinset.mp g.2⟩
      invFun := fun g ↦ ⟨g.1, S.stabilizer_finite.mem_toFinset.mpr g.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl } _ _ fun _ ↦ rfl

/-- The stabilizer subgroup cardinality is nonzero in `ℂ`. -/
theorem natCard_stabilizer_ne_zero (S : EAStabilizerCode α β n c) :
    (Nat.card S.stabilizer : ℂ) ≠ 0 := by
  have : Finite S.stabilizer := S.finite_stabilizer
  exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'

private lemma toEuclideanLin_mul {m : Type*} [Fintype m] [DecidableEq m]
    (A B : Matrix m m ℂ) :
    (A * B).toEuclideanLin = A.toEuclideanLin ∘ₗ B.toEuclideanLin := by
  simp only [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact Matrix.toLin_mul _ (EuclideanSpace.basisFun m ℂ).toBasis _ A B

/-- Left multiplication by any stabilizer element fixes `S.projector`. -/
theorem mul_projector_eq_self (S : EAStabilizerCode α β n c) {g : Matrix.quditPauliGroup α β _}
    (hg : g ∈ S.stabilizer) :
    (g.1 : Matrix _ _ ℂ) * S.projector = S.projector := by
  have : Finite S.stabilizer := S.finite_stabilizer
  let _ := Fintype.ofFinite S.stabilizer
  rw [S.projector_eq_sum, Matrix.mul_smul, Finset.mul_sum]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft ⟨g, hg⟩) _ _ fun _ ↦ rfl

/-- Right multiplication by any stabilizer element fixes `S.projector`. -/
theorem projector_mul_eq_self (S : EAStabilizerCode α β n c) {g : Matrix.quditPauliGroup α β _}
    (hg : g ∈ S.stabilizer) :
    S.projector * (g.1 : Matrix _ _ ℂ) = S.projector := by
  have : Finite S.stabilizer := S.finite_stabilizer
  let _ := Fintype.ofFinite S.stabilizer
  rw [S.projector_eq_sum, Matrix.smul_mul, Finset.sum_mul]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulRight ⟨g, hg⟩) _ _ fun _ ↦ rfl

/-- `S.projector` is idempotent: `S.projector * S.projector = S.projector`. -/
theorem projector_mul_projector (S : EAStabilizerCode α β n c) :
    S.projector * S.projector = S.projector := by
  have : Finite S.stabilizer := S.finite_stabilizer
  let _ := Fintype.ofFinite S.stabilizer
  have hN : (Nat.card S.stabilizer : ℂ) ≠ 0 := S.natCard_stabilizer_ne_zero
  calc
    S.projector * S.projector
      = ((Nat.card S.stabilizer : ℂ)⁻¹ •
          ∑ g : S.stabilizer, (g.1.1 : Matrix _ _ ℂ)) * S.projector := by
          conv_lhs => lhs; rw [S.projector_eq_sum]
    _ = (Nat.card S.stabilizer : ℂ)⁻¹ •
          ∑ g : S.stabilizer, ((g.1.1 : Matrix _ _ ℂ) * S.projector) := by
          rw [Matrix.smul_mul, Finset.sum_mul]
    _ = (Nat.card S.stabilizer : ℂ)⁻¹ • ∑ _g : S.stabilizer, S.projector := by
          congr 1
          exact Finset.sum_congr rfl fun g _ ↦ S.mul_projector_eq_self g.2
    _ = ((Nat.card S.stabilizer : ℂ)⁻¹ * (Nat.card S.stabilizer : ℂ)) • S.projector := by
          rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
            ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    _ = S.projector := by rw [inv_mul_cancel₀ hN, one_smul]

/-- `S.projector` is Hermitian. -/
theorem projector_isHermitian (S : EAStabilizerCode α β n c) :
    S.projector.IsHermitian := by
  have : Finite S.stabilizer := S.finite_stabilizer
  let _ := Fintype.ofFinite S.stabilizer
  change S.projectorᴴ = S.projector
  rw [S.projector_eq_sum, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  have hstar : star (Nat.card S.stabilizer : ℂ)⁻¹ = (Nat.card S.stabilizer : ℂ)⁻¹ := by simp
  rw [hstar]
  congr 1
  exact Fintype.sum_equiv (Equiv.inv S.stabilizer) _ _ fun _ ↦ rfl

/-- `S.projector` maps every state vector into `S.codeSubspace`. -/
theorem projector_toEuclideanLin_mem (S : EAStabilizerCode α β n c)
    (ψ : EuclideanSpace ℂ ((Fin n ⊕ Fin c) → I → ZMod p)) :
    S.projector.toEuclideanLin ψ ∈ S.codeSubspace := by
  intro g hg
  rw [← LinearMap.comp_apply, ← toEuclideanLin_mul, S.mul_projector_eq_self hg]

/-- `S.projector` acts as the identity on `S.codeSubspace`. -/
theorem projector_toEuclideanLin_apply_of_mem (S : EAStabilizerCode α β n c)
    {ψ : EuclideanSpace ℂ ((Fin n ⊕ Fin c) → I → ZMod p)} (hψ : ψ ∈ S.codeSubspace) :
    S.projector.toEuclideanLin ψ = ψ := by
  have : Finite S.stabilizer := S.finite_stabilizer
  let _ := Fintype.ofFinite S.stabilizer
  rw [S.projector_eq_sum, map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply]
  have hsum : (∑ x : S.stabilizer, (x.1.1 : Matrix _ _ ℂ).toEuclideanLin ψ) =
      ∑ _x : S.stabilizer, ψ :=
    Finset.sum_congr rfl fun g _ ↦ hψ g.1 g.2
  rw [hsum, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ S.natCard_stabilizer_ne_zero, one_smul]

/-- The range of `S.projector.toEuclideanLin` equals `S.codeSubspace`. -/
theorem range_toEuclideanLin_projector (S : EAStabilizerCode α β n c) :
    LinearMap.range S.projector.toEuclideanLin = S.codeSubspace := by
  apply le_antisymm
  · rintro _ ⟨ψ, rfl⟩
    exact S.projector_toEuclideanLin_mem ψ
  · intro ψ hψ
    exact ⟨ψ, S.projector_toEuclideanLin_apply_of_mem hψ⟩

end EAStabilizerCode

end EAStabilizerCode

section FintypeTrace

open scoped InnerProductSpace Finset Matrix

namespace EAStabilizerCode

variable {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F]
  [Fintype I] [DecidableEq I] {α β : Module.Basis I (ZMod p) F} {n c : ℕ}

/-- Exact matrix trace of `S.projector`, computed from `Matrix.trace_quditPauli` and
`S.disjoint_center`. -/
theorem trace_projector (S : EAStabilizerCode α β n c) :
    S.projector.trace =
      ((Fintype.card F ^ (n + c) : ℕ) : ℂ) / (Nat.card S.stabilizer : ℂ) := by
  classical
  have : Finite S.stabilizer := S.finite_stabilizer
  let _ := Fintype.ofFinite S.stabilizer
  have hcard : Fintype.card ((Fin n ⊕ Fin c) → I → ZMod p) = Fintype.card F ^ (n + c) := by
    have hF : p ^ Fintype.card I = Fintype.card F := by
      rw [← ZMod.card p, ← Fintype.card_fun]
      exact Fintype.card_congr α.equivFun.symm.toEquiv
    rw [Fintype.card_fun, Fintype.card_fun, ZMod.card p, hF, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_fin]
  rw [S.projector_eq_sum, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
  have hsum : ∑ g : S.stabilizer,
      (g.1.1 : Matrix ((Fin n ⊕ Fin c) → I → ZMod p) ((Fin n ⊕ Fin c) → I → ZMod p) ℂ).trace =
      ((Fintype.card F ^ (n + c) : ℕ) : ℂ) := by
    rw [Finset.sum_eq_single (1 : S.stabilizer)]
    · have h1 : ((1 : S.stabilizer).1.1 : Matrix ((Fin n ⊕ Fin c) → I → ZMod p)
          ((Fin n ⊕ Fin c) → I → ZMod p) ℂ) = 1 := rfl
      rw [h1, Matrix.trace_one, hcard]
    · intro g _ hg
      obtain ⟨r, a, b, hmat⟩ := mem_quditPauliGroup_exists g.1.2
      have hnot : ¬ (a = 0 ∧ b = 0) := by
        rintro ⟨rfl, rfl⟩
        rw [Matrix.quditPauli_zero_zero] at hmat
        have hcent : g.1 ∈ Subgroup.center (Matrix.quditPauliGroup α β (Fin n ⊕ Fin c)) :=
          mem_center_of_scalar hmat
        have hbot : g.1 ∈ (⊥ : Subgroup (Matrix.quditPauliGroup α β (Fin n ⊕ Fin c))) := by
          rw [← S.disjoint_center]
          exact ⟨g.2, hcent⟩
        exact hg (Subtype.ext hbot)
      rw [hmat, Matrix.trace_smul, Matrix.trace_quditPauli,
        ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim), smul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hsum, div_eq_inv_mul]

/-- Fundamental stabilizer dimension formula:
`Nat.card S.stabilizer * Module.finrank ℂ S.codeSubspace = Fintype.card F ^ (n + c)`. -/
theorem natCard_stabilizer_mul_finrank_codeSubspace (S : EAStabilizerCode α β n c) :
    Nat.card S.stabilizer * Module.finrank ℂ S.codeSubspace = Fintype.card F ^ (n + c) := by
  let P := S.projector.toEuclideanLin
  have hidem : IsIdempotentElem P := by
    change P ∘ₗ P = P
    rw [← toEuclideanLin_mul, S.projector_mul_projector]
  have hproj : LinearMap.IsProj S.codeSubspace P := by
    rw [← S.range_toEuclideanLin_projector]
    exact (LinearMap.isProj_range_iff_isIdempotentElem P).mpr hidem
  have htr1 : LinearMap.trace ℂ _ P = (Module.finrank ℂ S.codeSubspace : ℂ) := hproj.trace
  have htr2 : LinearMap.trace ℂ _ P = S.projector.trace := by
    rw [show P = S.projector.toEuclideanLin by rfl, Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact Matrix.trace_toLin_eq _ _
  have hEq : (Module.finrank ℂ S.codeSubspace : ℂ) =
      ((Fintype.card F ^ (n + c) : ℕ) : ℂ) / (Nat.card S.stabilizer : ℂ) := by
    rw [← htr1, htr2, S.trace_projector]
  have hmul : (Nat.card S.stabilizer : ℂ) * (Module.finrank ℂ S.codeSubspace : ℂ) =
      ((Fintype.card F ^ (n + c) : ℕ) : ℂ) := by
    rw [hEq, mul_div_cancel₀ _ S.natCard_stabilizer_ne_zero]
  exact_mod_cast hmul

end EAStabilizerCode

end FintypeTrace

/-! ### 4. Knill--Laflamme error detection and correction on Alice's register -/

section KnillLaflamme

variable {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F] [DecidableEq F] [Algebra (ZMod p) F]
  [Fintype I] [DecidableEq I]

/-- Knill--Laflamme error-detection condition up to distance `d` on Alice's `n`-qudit register:
every Pauli error `E_{a, b} ⊗ I_c` with `pauliWeight a b < d` acts as a scalar multiple of the
inner product on `Q`. -/
def DetectsAliceErrorsUpTo (α β : Module.Basis I (ZMod p) F) {n c : ℕ}
    (Q : Submodule ℂ (EuclideanSpace ℂ ((Fin n ⊕ Fin c) → I → ZMod p))) (d : ℕ) : Prop :=
  ∀ a b : Fin n → F, pauliWeight a b < d →
    ∃ μ : ℂ, ∀ u ∈ Q, ∀ v ∈ Q,
      ⟪u, (Matrix.quditPauli α β (Sum.elim a 0) (Sum.elim b 0)).toEuclideanLin v⟫_ℂ =
        μ * ⟪u, v⟫_ℂ

/-- Definitional expansion of `QuantumCoding.DetectsAliceErrorsUpTo`. -/
theorem detectsAliceErrorsUpTo_def (α β : Module.Basis I (ZMod p) F) {n c : ℕ}
    (Q : Submodule ℂ (EuclideanSpace ℂ ((Fin n ⊕ Fin c) → I → ZMod p))) (d : ℕ) :
    DetectsAliceErrorsUpTo α β Q d =
      (∀ a b : Fin n → F, pauliWeight a b < d →
        ∃ μ : ℂ, ∀ u ∈ Q, ∀ v ∈ Q,
          ⟪u, (Matrix.quditPauli α β (Sum.elim a 0) (Sum.elim b 0)).toEuclideanLin v⟫_ℂ =
            μ * ⟪u, v⟫_ℂ) := by
  rfl

/-- Knill--Laflamme error-correction condition up to weight `t` on Alice's `n`-qudit register:
every product `E_{a₁, b₁}ᴴ * E_{a₂, b₂}` with `pauliWeight a₁ b₁ ≤ t` and
`pauliWeight a₂ b₂ ≤ t` acts as a scalar multiple of the inner product on `Q`. -/
def CorrectsAliceErrorsUpTo (α β : Module.Basis I (ZMod p) F) {n c : ℕ}
    (Q : Submodule ℂ (EuclideanSpace ℂ ((Fin n ⊕ Fin c) → I → ZMod p))) (t : ℕ) : Prop :=
  ∀ a₁ b₁ a₂ b₂ : Fin n → F, pauliWeight a₁ b₁ ≤ t → pauliWeight a₂ b₂ ≤ t →
    ∃ μ : ℂ, ∀ u ∈ Q, ∀ v ∈ Q,
      ⟪u, ((Matrix.quditPauli α β (Sum.elim a₁ (0 : Fin c → F)) (Sum.elim b₁ 0))ᴴ *
        Matrix.quditPauli α β (Sum.elim a₂ (0 : Fin c → F)) (Sum.elim b₂ 0)).toEuclideanLin v⟫_ℂ =
        μ * ⟪u, v⟫_ℂ

/-- Definitional expansion of `QuantumCoding.CorrectsAliceErrorsUpTo`. -/
theorem correctsAliceErrorsUpTo_def (α β : Module.Basis I (ZMod p) F) {n c : ℕ}
    (Q : Submodule ℂ (EuclideanSpace ℂ ((Fin n ⊕ Fin c) → I → ZMod p))) (t : ℕ) :
    CorrectsAliceErrorsUpTo α β Q t =
      (∀ a₁ b₁ a₂ b₂ : Fin n → F, pauliWeight a₁ b₁ ≤ t → pauliWeight a₂ b₂ ≤ t →
        ∃ μ : ℂ, ∀ u ∈ Q, ∀ v ∈ Q,
          ⟪u, ((Matrix.quditPauli α β (Sum.elim a₁ (0 : Fin c → F)) (Sum.elim b₁ 0))ᴴ *
            Matrix.quditPauli α β (Sum.elim a₂ (0 : Fin c → F))
              (Sum.elim b₂ 0)).toEuclideanLin v⟫_ℂ =
            μ * ⟪u, v⟫_ℂ) := by
  rfl

/-- Monotonicity of `DetectsAliceErrorsUpTo` under decreasing `d`. -/
theorem DetectsAliceErrorsUpTo.mono {α β : Module.Basis I (ZMod p) F} {n c : ℕ}
    {Q : Submodule ℂ (EuclideanSpace ℂ ((Fin n ⊕ Fin c) → I → ZMod p))} {d₁ d₂ : ℕ}
    (hd : d₁ ≤ d₂) (h : DetectsAliceErrorsUpTo α β Q d₂) :
    DetectsAliceErrorsUpTo α β Q d₁ :=
  fun a b hab ↦ h a b (lt_of_lt_of_le hab hd)

/-- Every subspace trivially detects errors up to distance `0`. -/
theorem detectsAliceErrorsUpTo_zero (α β : Module.Basis I (ZMod p) F) {n c : ℕ}
    (Q : Submodule ℂ (EuclideanSpace ℂ ((Fin n ⊕ Fin c) → I → ZMod p))) :
    DetectsAliceErrorsUpTo α β Q 0 :=
  fun _ _ h ↦ (Nat.not_lt_zero _ h).elim

/-- Any subspace detecting Alice errors up to distance `d` corrects Alice errors up to weight
`(d - 1) / 2`. -/
theorem DetectsAliceErrorsUpTo.correctsAliceErrorsUpTo
    {α β : Module.Basis I (ZMod p) F} {n c d : ℕ}
    {Q : Submodule ℂ (EuclideanSpace ℂ ((Fin n ⊕ Fin c) → I → ZMod p))}
    (h : DetectsAliceErrorsUpTo α β Q d) :
    CorrectsAliceErrorsUpTo α β Q ((d - 1) / 2) := by
  intro a₁ b₁ a₂ b₂ h₁ h₂
  obtain ⟨γ, hmul⟩ := quditPauli_conjTranspose_mul_exists_phase α β
    (Sum.elim a₁ (0 : Fin c → F)) (Sum.elim b₁ (0 : Fin c → F))
    (Sum.elim a₂ (0 : Fin c → F)) (Sum.elim b₂ (0 : Fin c → F))
  have hsub_a : Sum.elim a₂ (0 : Fin c → F) - Sum.elim a₁ 0 = Sum.elim (a₂ - a₁) 0 := by
    ext i; cases i <;> simp
  have hsub_b : Sum.elim b₂ (0 : Fin c → F) - Sum.elim b₁ 0 = Sum.elim (b₂ - b₁) 0 := by
    ext i; cases i <;> simp
  rw [hsub_a, hsub_b] at hmul
  by_cases hw0 : pauliWeight (a₂ - a₁) (b₂ - b₁) = 0
  · obtain ⟨ha, hb⟩ := (pauliWeight_eq_zero_iff _ _).mp hw0
    have ha' : a₂ = a₁ := sub_eq_zero.mp ha
    have hb' : b₂ = b₁ := sub_eq_zero.mp hb
    subst ha' hb'
    refine ⟨1, fun u _ v _ ↦ ?_⟩
    classical
    have hid : (Matrix.quditPauli α β (Sum.elim a₂ (0 : Fin c → F)) (Sum.elim b₂ 0))ᴴ *
        Matrix.quditPauli α β (Sum.elim a₂ (0 : Fin c → F)) (Sum.elim b₂ 0) = 1 := by
      convert Matrix.quditPauli_conjTranspose_mul_self α β
        (Sum.elim a₂ (0 : Fin c → F)) (Sum.elim b₂ 0)
    rw [hid, Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one, LinearMap.id_apply,
      one_mul]
  · have hwt : pauliWeight (a₂ - a₁) (b₂ - b₁) < d := by
      have hle := pauliWeight_sub_le a₂ b₂ a₁ b₁
      omega
    obtain ⟨μ, hμ⟩ := h (a₂ - a₁) (b₂ - b₁) hwt
    refine ⟨γ * μ, fun u hu v hv ↦ ?_⟩
    rw [hmul, map_smul, LinearMap.smul_apply, inner_smul_right, hμ u hu v hv, mul_assoc]

/-- Linear-combination extension of the Knill--Laflamme condition: any complex linear
combinations `E₁`, `E₂` of Alice Pauli errors of weight `≤ t` satisfy
`⟪u, (E₁ᴴ * E₂) v⟫ = μ * ⟪u, v⟫` on `Q`. -/
theorem CorrectsAliceErrorsUpTo.knillLaflamme_linearComb
    {α β : Module.Basis I (ZMod p) F} {n c t : ℕ}
    {Q : Submodule ℂ (EuclideanSpace ℂ ((Fin n ⊕ Fin c) → I → ZMod p))}
    (h : CorrectsAliceErrorsUpTo α β Q t)
    {ι₁ ι₂ : Type*} (s₁ : Finset ι₁) (s₂ : Finset ι₂)
    (c₁ : ι₁ → ℂ) (a₁ b₁ : ι₁ → Fin n → F) (ha₁ : ∀ i ∈ s₁, pauliWeight (a₁ i) (b₁ i) ≤ t)
    (c₂ : ι₂ → ℂ) (a₂ b₂ : ι₂ → Fin n → F) (ha₂ : ∀ j ∈ s₂, pauliWeight (a₂ j) (b₂ j) ≤ t) :
    let E₁ := ∑ i ∈ s₁, c₁ i •
      Matrix.quditPauli α β (Sum.elim (a₁ i) (0 : Fin c → F)) (Sum.elim (b₁ i) 0)
    let E₂ := ∑ j ∈ s₂, c₂ j •
      Matrix.quditPauli α β (Sum.elim (a₂ j) (0 : Fin c → F)) (Sum.elim (b₂ j) 0)
    ∃ μ : ℂ, ∀ u ∈ Q, ∀ v ∈ Q, ⟪u, (E₁ᴴ * E₂).toEuclideanLin v⟫_ℂ = μ * ⟪u, v⟫_ℂ := by
  classical
  dsimp only
  let μmat : ι₁ → ι₂ → ℂ := fun i j ↦
    if hmem : i ∈ s₁ ∧ j ∈ s₂ then
      (h (a₁ i) (b₁ i) (a₂ j) (b₂ j) (ha₁ i hmem.1) (ha₂ j hmem.2)).choose
    else 0
  have hμmat : ∀ i ∈ s₁, ∀ j ∈ s₂, ∀ u ∈ Q, ∀ v ∈ Q,
      ⟪u, ((Matrix.quditPauli α β (Sum.elim (a₁ i) (0 : Fin c → F)) (Sum.elim (b₁ i) 0))ᴴ *
        Matrix.quditPauli α β (Sum.elim (a₂ j) (0 : Fin c → F))
          (Sum.elim (b₂ j) 0)).toEuclideanLin v⟫_ℂ =
        μmat i j * ⟪u, v⟫_ℂ := by
    intro i hi j hj u hu v hv
    have hspec := (h (a₁ i) (b₁ i) (a₂ j) (b₂ j) (ha₁ i hi) (ha₂ j hj)).choose_spec
    have hμeq : μmat i j = (h (a₁ i) (b₁ i) (a₂ j) (b₂ j) (ha₁ i hi) (ha₂ j hj)).choose := by
      simp only [μmat]
      split_ifs with hmem
      · rfl
      · exact absurd ⟨hi, hj⟩ hmem
    rw [hμeq]
    exact hspec u hu v hv
  refine ⟨∑ i ∈ s₁, ∑ j ∈ s₂, (star (c₁ i) * c₂ j) * μmat i j, fun u hu v hv ↦ ?_⟩
  have hprod :
      (∑ i ∈ s₁, c₁ i •
        Matrix.quditPauli α β (Sum.elim (a₁ i) (0 : Fin c → F)) (Sum.elim (b₁ i) 0))ᴴ *
        (∑ j ∈ s₂, c₂ j •
          Matrix.quditPauli α β (Sum.elim (a₂ j) (0 : Fin c → F)) (Sum.elim (b₂ j) 0)) =
      ∑ i ∈ s₁, ∑ j ∈ s₂, (star (c₁ i) * c₂ j) •
        ((Matrix.quditPauli α β (Sum.elim (a₁ i) (0 : Fin c → F)) (Sum.elim (b₁ i) 0))ᴴ *
          Matrix.quditPauli α β (Sum.elim (a₂ j) (0 : Fin c → F)) (Sum.elim (b₂ j) 0)) := by
    rw [Matrix.conjTranspose_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.conjTranspose_smul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_mul_smul_comm]
  rw [hprod, map_sum, LinearMap.sum_apply, inner_sum]
  calc
    ∑ i ∈ s₁, ⟪u, (∑ j ∈ s₂, ((star (c₁ i) * c₂ j) •
        ((Matrix.quditPauli α β (Sum.elim (a₁ i) (0 : Fin c → F)) (Sum.elim (b₁ i) 0))ᴴ *
          Matrix.quditPauli α β (Sum.elim (a₂ j) (0 : Fin c → F))
            (Sum.elim (b₂ j) 0)))).toEuclideanLin v⟫_ℂ
      = ∑ i ∈ s₁, ∑ j ∈ s₂, (star (c₁ i) * c₂ j) *
          ⟪u, ((Matrix.quditPauli α β (Sum.elim (a₁ i) (0 : Fin c → F)) (Sum.elim (b₁ i) 0))ᴴ *
            Matrix.quditPauli α β (Sum.elim (a₂ j) (0 : Fin c → F))
              (Sum.elim (b₂ j) 0)).toEuclideanLin v⟫_ℂ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_sum, LinearMap.sum_apply, inner_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_smul, LinearMap.smul_apply, inner_smul_right]
    _ = ∑ i ∈ s₁, ∑ j ∈ s₂, ((star (c₁ i) * c₂ j) * μmat i j) * ⟪u, v⟫_ℂ := by
          refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
          rw [hμmat i hi j hj u hu v hv]; ring
    _ = (∑ i ∈ s₁, ∑ j ∈ s₂, (star (c₁ i) * c₂ j) * μmat i j) * ⟪u, v⟫_ℂ := by
          simp_rw [← Finset.sum_mul]

end KnillLaflamme

/-! ### 5. Quantum Singleton bound and defect predicates -/

section QuantumSingleton

/-- Quantum Singleton distance bound `⌊(n - k + c) / 2⌋ + 1` for an `[[n, k, d; c]]`
entanglement-assisted quantum code. -/
def quantumSingletonBound (n k c : ℕ) : ℕ := (n - k + c) / 2 + 1

/-- Definitional expansion of `QuantumCoding.quantumSingletonBound`. -/
theorem quantumSingletonBound_def (n k c : ℕ) :
    quantumSingletonBound n k c = (n - k + c) / 2 + 1 := by rfl

/-- Quantum Singleton defect `quantumSingletonBound n k c - d`. -/
def quantumSingletonDefect (n k d c : ℕ) : ℕ := quantumSingletonBound n k c - d

/-- Definitional expansion of `QuantumCoding.quantumSingletonDefect`. -/
theorem quantumSingletonDefect_def (n k d c : ℕ) :
    quantumSingletonDefect n k d c = quantumSingletonBound n k c - d := by rfl

/-- An `[[n, k, d; c]]` code is quantum MDS when it attains the quantum Singleton bound
`d = quantumSingletonBound n k c` (Singleton defect `0`). -/
def IsQuantumMDS (n k d c : ℕ) : Prop := d = quantumSingletonBound n k c

/-- Definitional expansion of `QuantumCoding.IsQuantumMDS`. -/
theorem isQuantumMDS_def (n k d c : ℕ) :
    IsQuantumMDS n k d c = (d = quantumSingletonBound n k c) := by rfl

/-- Characterization of `QuantumCoding.IsQuantumMDS`. -/
@[simp, grind =]
theorem isQuantumMDS_iff (n k d c : ℕ) :
    IsQuantumMDS n k d c ↔ d = quantumSingletonBound n k c := Iff.rfl

/-- An `[[n, k, d; c]]` code is almost quantum MDS when `d + 1 = quantumSingletonBound n k c`
(Singleton defect `1`). -/
def IsAlmostQuantumMDS (n k d c : ℕ) : Prop := d + 1 = quantumSingletonBound n k c

/-- Definitional expansion of `QuantumCoding.IsAlmostQuantumMDS`. -/
theorem isAlmostQuantumMDS_def (n k d c : ℕ) :
    IsAlmostQuantumMDS n k d c = (d + 1 = quantumSingletonBound n k c) := by rfl

/-- Characterization of `QuantumCoding.IsAlmostQuantumMDS`. -/
@[simp, grind =]
theorem isAlmostQuantumMDS_iff (n k d c : ℕ) :
    IsAlmostQuantumMDS n k d c ↔ d + 1 = quantumSingletonBound n k c := Iff.rfl

/-- An `[[n, k, d; c]]` code is almost near quantum MDS when `d + 2 = quantumSingletonBound n k c`
(Singleton defect `2`). -/
def IsAlmostNearQuantumMDS (n k d c : ℕ) : Prop := d + 2 = quantumSingletonBound n k c

/-- Definitional expansion of `QuantumCoding.IsAlmostNearQuantumMDS`. -/
theorem isAlmostNearQuantumMDS_def (n k d c : ℕ) :
    IsAlmostNearQuantumMDS n k d c = (d + 2 = quantumSingletonBound n k c) := by rfl

/-- Characterization of `QuantumCoding.IsAlmostNearQuantumMDS`. -/
@[simp, grind =]
theorem isAlmostNearQuantumMDS_iff (n k d c : ℕ) :
    IsAlmostNearQuantumMDS n k d c ↔ d + 2 = quantumSingletonBound n k c := Iff.rfl

/-- Maximal entanglement predicate `c = n - k` for an `[[n, k, d; c]]` code. -/
def IsMaximalEntanglement (n k c : ℕ) : Prop := c = n - k

/-- Definitional expansion of `QuantumCoding.IsMaximalEntanglement`. -/
theorem isMaximalEntanglement_def (n k c : ℕ) :
    IsMaximalEntanglement n k c = (c = n - k) := by rfl

/-- Characterization of `QuantumCoding.IsMaximalEntanglement`. -/
@[simp, grind =]
theorem isMaximalEntanglement_iff (n k c : ℕ) :
    IsMaximalEntanglement n k c ↔ c = n - k := Iff.rfl

/-- `IsQuantumMDS` is equivalent to `d ≤ quantumSingletonBound n k c` and vanishing defect. -/
theorem isQuantumMDS_iff_defect_eq_zero (n k d c : ℕ) :
    IsQuantumMDS n k d c ↔
      d ≤ quantumSingletonBound n k c ∧ quantumSingletonDefect n k d c = 0 := by
  rw [isQuantumMDS_iff, quantumSingletonDefect_def]; omega

/-- `IsAlmostQuantumMDS` is equivalent to `quantumSingletonDefect n k d c = 1`. -/
theorem isAlmostQuantumMDS_iff_defect_eq_one (n k d c : ℕ) :
    IsAlmostQuantumMDS n k d c ↔ quantumSingletonDefect n k d c = 1 := by
  rw [isAlmostQuantumMDS_iff, quantumSingletonDefect_def]; omega

/-- `IsAlmostNearQuantumMDS` is equivalent to `quantumSingletonDefect n k d c = 2`. -/
theorem isAlmostNearQuantumMDS_iff_defect_eq_two (n k d c : ℕ) :
    IsAlmostNearQuantumMDS n k d c ↔ quantumSingletonDefect n k d c = 2 := by
  rw [isAlmostNearQuantumMDS_iff, quantumSingletonDefect_def]; omega

/-- Under maximal entanglement `c = n - k`, the quantum Singleton bound reduces to the classical
Singleton bound `n - k + 1`. -/
theorem quantumSingletonBound_of_isMaximalEntanglement {n k c : ℕ}
    (hc : IsMaximalEntanglement n k c) :
    quantumSingletonBound n k c = n - k + 1 := by
  rw [quantumSingletonBound_def, (isMaximalEntanglement_iff n k c).mp hc]; omega

end QuantumSingleton

end QuantumCoding
