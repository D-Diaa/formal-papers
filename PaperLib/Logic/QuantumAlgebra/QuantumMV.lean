module

public import PaperLib.Logic.NonClassical.OrthomodularLattice
public import PaperLib.Logic.QuantumAlgebra.QuantumWajsberg

/-!
# Giuntini's Quantum-MV Algebras and Orthomodular Lattices

This module formalizes Giuntini's quantum-MV (QMV) algebras (`QuantumMVAlgebra`), proves their
definitional equivalence with Ciungu's quantum-Wajsberg algebras
(`QuantumMVAlgebra.equivQuantumWajsbergAlgebra`), and establishes the Dvurečenskij–Pulmannová
characterization connecting orthomodular lattices and quantum-MV algebras, together with Boolean,
Hilbert-subspace, and six-element benzene ortholattice witnesses.

It establishes:
- Giuntini's equational axiomatization of `QuantumMVAlgebra` in signature `(⊕, *, 0, 1)`, together
  with derived operations `qmvMul` ($x \odot y$), `qmvCap` ($x \sqcap_{\mathrm{QMV}} y$), and
  `qmvCup` ($x \sqcup_{\mathrm{QMV}} y$), and the derivation of $1 \oplus x = 1$ and
  $x \oplus 1 = 1$ directly from Giuntini's seven axioms.
- Exact bundled equivalence `QuantumMVAlgebra.equivQuantumWajsbergAlgebra` via
  $x \to y := x^* \oplus y$ and $x \oplus y := x^* \to y$, identifying `qmvMul` with `odot`,
  `qmvCap` with `cap`, `qmvCup` with `cup`, and `qmvCompl` with `bCompl`.
- The Dvurečenskij–Pulmannová characterization (`ComplOrthomodularLattice.toQuantumMVAlgebra`,
  `ComplOrthomodularLattice.ofQuantumMVAlgebra`,
  `Ortholattice.exists_quantumMVAlgebra_iff_orthomodular`): every orthomodular lattice determines a
  quantum-MV algebra with $\oplus = \sqcup$, $^* = {}^c$, $0 = \bot$, $1 = \top$ (under which
  `qmvCap x y = Ortholattice.sasakiProj y x`), and conversely any ortholattice determining a
  quantum-MV algebra via $(\sqcup, {}^c, \bot, \top)$ is orthomodular.
- Concrete instances on `Bool` and on `ClosedSubmodule 𝕜 E` for any Hilbert space `E` (including
  non-commutativity of `qmvCap` on `EuclideanSpace ℝ (Fin 2)`), plus sharpness on `BenzeneO6`.

## Main declarations

- `QuantumMVAlgebra`, `QuantumMVAlgebra.qmvMul`, `QuantumMVAlgebra.qmvCap`,
  `QuantumMVAlgebra.qmvCup`, `QuantumMVAlgebra.ext`: Giuntini's quantum-MV algebras and derived
  operations.
- `QuantumMVAlgebra.toQuantumWajsbergAlgebra`, `QuantumWajsbergAlgebra.toQuantumMVAlgebra`,
  `QuantumMVAlgebra.equivQuantumWajsbergAlgebra`: definitional equivalence between quantum-MV
  algebras and quantum-Wajsberg algebras.
- `ComplOrthomodularLattice.toQuantumMVAlgebra`,
  `ComplOrthomodularLattice.toQuantumMVAlgebra_qmvCap`,
  `ComplOrthomodularLattice.toQuantumMVAlgebra_qmvCap_comm_iff_distrib`,
  `ComplOrthomodularLattice.ofQuantumMVAlgebra`,
  `Ortholattice.exists_quantumMVAlgebra_iff_orthomodular`: the Dvurečenskij–Pulmannová theorem.
- `Bool.instQuantumMVAlgebra`, `ClosedSubmodule.instQuantumMVAlgebra`,
  `ClosedSubmodule.exists_qmvCap_ne_euclideanFin2`, `BenzeneO6.not_exists_quantumMVAlgebra`:
  concrete models and hypothesis-sharpness counterexamples.
-/

@[expose] public section

section QuantumMVDefs

/-- Giuntini's *quantum-MV algebra* (QMV algebra) $(X, \oplus, ^*, 0, 1)$ equipped with binary
addition `qmvAdd` ($\oplus$) and unary orthocomplementation `qmvCompl` ($^*$). -/
class QuantumMVAlgebra (X : Type*) extends Zero X, One X where
  /-- Binary truncated-disjunction operation $\oplus$ of the quantum-MV algebra. -/
  qmvAdd : X → X → X
  /-- Unary complementation operation $^*$ of the quantum-MV algebra. -/
  qmvCompl : X → X
  /-- Commutativity of $\oplus$: $x \oplus y = y \oplus x$. -/
  qmvAdd_comm (x y : X) : qmvAdd x y = qmvAdd y x
  /-- Associativity of $\oplus$: $(x \oplus y) \oplus z = x \oplus (y \oplus z)$. -/
  qmvAdd_assoc (x y z : X) : qmvAdd (qmvAdd x y) z = qmvAdd x (qmvAdd y z)
  /-- Excluded middle for $\oplus$: $x \oplus x^* = 1$. -/
  qmvAdd_qmvCompl_self (x : X) : qmvAdd x (qmvCompl x) = 1
  /-- Right neutral element $0$: $x \oplus 0 = x$. -/
  qmvAdd_zero (x : X) : qmvAdd x 0 = x
  /-- Involution law: $x^{**} = x$. -/
  qmvCompl_qmvCompl (x : X) : qmvCompl (qmvCompl x) = x
  /-- Complement of zero: $0^* = 1$. -/
  qmvCompl_zero : qmvCompl (0 : X) = 1
  /-- Giuntini's quantum-MV axiom:
  $x \oplus ((x^* \sqcap_{\mathrm{QMV}} y) \sqcap_{\mathrm{QMV}} (z \sqcap_{\mathrm{QMV}} x^*))
  = (x \oplus y) \sqcap_{\mathrm{QMV}} (x \oplus z)$, where
  $u \odot v := (u^* \oplus v^*)^*$ and $u \sqcap_{\mathrm{QMV}} v := (u \oplus v^*) \odot v$. -/
  qmvAdd_qmvCap (x y z : X) :
    let m (u v : X) : X := qmvCompl (qmvAdd (qmvCompl u) (qmvCompl v))
    let c (u v : X) : X := m (qmvAdd u (qmvCompl v)) v
    qmvAdd x (c (c (qmvCompl x) y) (c z (qmvCompl x))) = c (qmvAdd x y) (qmvAdd x z)

attribute [simp, grind =]
  QuantumMVAlgebra.qmvAdd_qmvCompl_self
  QuantumMVAlgebra.qmvAdd_zero
  QuantumMVAlgebra.qmvCompl_qmvCompl
  QuantumMVAlgebra.qmvCompl_zero

namespace QuantumMVAlgebra

/-- Extensionality for `QuantumMVAlgebra` instances on the same carrier `X`. -/
@[ext]
theorem ext {X : Type*} {A B : QuantumMVAlgebra X}
    (h0 : @Zero.zero X A.toZero = @Zero.zero X B.toZero)
    (h1 : @One.one X A.toOne = @One.one X B.toOne)
    (hadd : ∀ x y : X, @qmvAdd X A x y = @qmvAdd X B x y)
    (hcompl : ∀ x : X, @qmvCompl X A x = @qmvCompl X B x) : A = B := by
  rcases A with @⟨zA, oA, addA, complA, _, _, _, _, _, _, _⟩
  rcases B with @⟨zB, oB, addB, complB, _, _, _, _, _, _, _⟩
  dsimp only at h0 h1 hadd hcompl
  have hz : zA = zB := by cases zA; cases zB; exact congrArg Zero.mk h0
  have ho : oA = oB := by cases oA; cases oB; exact congrArg One.mk h1
  have hadd' : addA = addB := funext₂ hadd
  have hcompl' : complA = complB := funext hcompl
  subst hz ho hadd' hcompl'
  rfl

variable {X : Type*} [QuantumMVAlgebra X]

/-- Derived De Morgan conjunction $x \odot y := (x^* \oplus y^*)^*$ in a quantum-MV algebra. -/
def qmvMul (x y : X) : X :=
  qmvCompl (qmvAdd (qmvCompl x) (qmvCompl y))

/-- Definitional equality unfolding `QuantumMVAlgebra.qmvMul`. -/
lemma qmvMul_def (x y : X) :
    qmvMul x y = qmvCompl (qmvAdd (qmvCompl x) (qmvCompl y)) :=
  rfl

/-- Derived Sasaki-type meet $x \sqcap_{\mathrm{QMV}} y := (x \oplus y^*) \odot y$ in a
quantum-MV algebra. -/
def qmvCap (x y : X) : X :=
  qmvMul (qmvAdd x (qmvCompl y)) y

/-- Definitional equality unfolding `QuantumMVAlgebra.qmvCap`. -/
lemma qmvCap_def (x y : X) :
    qmvCap x y = qmvMul (qmvAdd x (qmvCompl y)) y :=
  rfl

/-- Derived join $x \sqcup_{\mathrm{QMV}} y := (x \odot y^*) \oplus y$ in a quantum-MV algebra. -/
def qmvCup (x y : X) : X :=
  qmvAdd (qmvMul x (qmvCompl y)) y

/-- Definitional equality unfolding `QuantumMVAlgebra.qmvCup`. -/
lemma qmvCup_def (x y : X) :
    qmvCup x y = qmvAdd (qmvMul x (qmvCompl y)) y :=
  rfl

/-- Giuntini's quantum-MV identity expressed directly in terms of `qmvCap`:
$x \oplus ((x^* \sqcap_{\mathrm{QMV}} y) \sqcap_{\mathrm{QMV}} (z \sqcap_{\mathrm{QMV}} x^*))
= (x \oplus y) \sqcap_{\mathrm{QMV}} (x \oplus z)$. -/
theorem qmvAdd_qmvCap_eq (x y z : X) :
    qmvAdd x (qmvCap (qmvCap (qmvCompl x) y) (qmvCap z (qmvCompl x))) =
      qmvCap (qmvAdd x y) (qmvAdd x z) :=
  qmvAdd_qmvCap x y z

/-- Left neutral law $0 \oplus x = x$ in a quantum-MV algebra. -/
@[simp, grind =]
lemma zero_qmvAdd (x : X) : qmvAdd 0 x = x := by
  rw [qmvAdd_comm, qmvAdd_zero]

/-- Symmetric excluded middle $x^* \oplus x = 1$ in a quantum-MV algebra. -/
@[simp, grind =]
lemma qmvCompl_qmvAdd_self (x : X) : qmvAdd (qmvCompl x) x = 1 := by
  rw [qmvAdd_comm, qmvAdd_qmvCompl_self]

/-- Complement of $1$: $1^* = 0$ in a quantum-MV algebra. -/
@[simp, grind =]
lemma qmvCompl_one : qmvCompl (1 : X) = 0 := by
  rw [← qmvCompl_zero, qmvCompl_qmvCompl]

/-- Complementation $^*$ is injective in a quantum-MV algebra. -/
lemma qmvCompl_injective : Function.Injective (qmvCompl (X := X)) :=
  Function.LeftInverse.injective qmvCompl_qmvCompl

@[simp]
lemma qmvCompl_inj {x y : X} : qmvCompl x = qmvCompl y ↔ x = y :=
  qmvCompl_injective.eq_iff

/-- Commutativity of $\odot$: $x \odot y = y \odot x$. -/
lemma qmvMul_comm (x y : X) : qmvMul x y = qmvMul y x := by
  rw [qmvMul_def, qmvAdd_comm, ← qmvMul_def]

/-- Associativity of $\odot$: $(x \odot y) \odot z = x \odot (y \odot z)$. -/
lemma qmvMul_assoc (x y z : X) : qmvMul (qmvMul x y) z = qmvMul x (qmvMul y z) := by
  simp only [qmvMul_def, qmvCompl_qmvCompl, qmvAdd_assoc]

/-- Right unit law $x \odot 1 = x$ in a quantum-MV algebra. -/
@[simp, grind =]
lemma qmvMul_one (x : X) : qmvMul x 1 = x := by
  rw [qmvMul_def, qmvCompl_one, qmvAdd_zero, qmvCompl_qmvCompl]

/-- Left unit law $1 \odot x = x$ in a quantum-MV algebra. -/
@[simp, grind =]
lemma one_qmvMul (x : X) : qmvMul 1 x = x := by
  rw [qmvMul_comm, qmvMul_one]

/-- Left complement annihilation $x^* \odot x = 0$ in a quantum-MV algebra. -/
@[simp, grind =]
lemma qmvCompl_qmvMul_self (x : X) : qmvMul (qmvCompl x) x = 0 := by
  rw [qmvMul_def, qmvCompl_qmvCompl, qmvAdd_qmvCompl_self, qmvCompl_one]

/-- Right complement annihilation $x \odot x^* = 0$ in a quantum-MV algebra. -/
@[simp, grind =]
lemma qmvMul_qmvCompl_self (x : X) : qmvMul x (qmvCompl x) = 0 := by
  rw [qmvMul_comm, qmvCompl_qmvMul_self]

/-- Right top law $x \sqcap_{\mathrm{QMV}} 1 = x$ in a quantum-MV algebra. -/
@[simp, grind =]
lemma qmvCap_one (x : X) : qmvCap x 1 = x := by
  rw [qmvCap_def, qmvCompl_one, qmvAdd_zero, qmvMul_one]

/-- Left zero absorption $0 \sqcap_{\mathrm{QMV}} x = 0$ in a quantum-MV algebra. -/
@[simp, grind =]
lemma zero_qmvCap (x : X) : qmvCap 0 x = 0 := by
  rw [qmvCap_def, zero_qmvAdd, qmvCompl_qmvMul_self]

/-- Idempotence $x \sqcap_{\mathrm{QMV}} x = x$ in a quantum-MV algebra. -/
@[simp, grind =]
lemma qmvCap_self (x : X) : qmvCap x x = x := by
  rw [qmvCap_def, qmvAdd_qmvCompl_self, one_qmvMul]

/-- Left absorption of $1$ under $\oplus$: $1 \oplus x = 1$ in every quantum-MV algebra. -/
@[simp, grind =]
theorem one_qmvAdd (x : X) : qmvAdd 1 x = 1 := by
  have h := qmvAdd_qmvCap_eq (1 : X) x 0
  rw [qmvCompl_one, zero_qmvCap, zero_qmvCap, qmvAdd_zero, qmvCap_one] at h
  exact h.symm

/-- Right absorption of $1$ under $\oplus$: $x \oplus 1 = 1$ in every quantum-MV algebra. -/
@[simp, grind =]
theorem qmvAdd_one (x : X) : qmvAdd x 1 = 1 := by
  rw [qmvAdd_comm, one_qmvAdd]

/-- Right zero absorption $x \odot 0 = 0$ in a quantum-MV algebra. -/
@[simp, grind =]
lemma qmvMul_zero (x : X) : qmvMul x 0 = 0 := by
  rw [qmvMul_def, qmvCompl_zero, qmvAdd_one, qmvCompl_one]

/-- Left zero absorption $0 \odot x = 0$ in a quantum-MV algebra. -/
@[simp, grind =]
lemma zero_qmvMul (x : X) : qmvMul 0 x = 0 := by
  rw [qmvMul_comm, qmvMul_zero]

/-- Right zero absorption $x \sqcap_{\mathrm{QMV}} 0 = 0$ in a quantum-MV algebra. -/
@[simp, grind =]
lemma qmvCap_zero (x : X) : qmvCap x 0 = 0 := by
  rw [qmvCap_def, qmvMul_zero]

/-- Left top law $1 \sqcap_{\mathrm{QMV}} x = x$ in a quantum-MV algebra. -/
@[simp, grind =]
lemma one_qmvCap (x : X) : qmvCap 1 x = x := by
  rw [qmvCap_def, one_qmvAdd, one_qmvMul]

/-- Left zero law $0 \sqcup_{\mathrm{QMV}} x = x$ in a quantum-MV algebra. -/
@[simp, grind =]
lemma zero_qmvCup (x : X) : qmvCup 0 x = x := by
  rw [qmvCup_def, zero_qmvMul, zero_qmvAdd]

/-- Right zero law $x \sqcup_{\mathrm{QMV}} 0 = x$ in a quantum-MV algebra. -/
@[simp, grind =]
lemma qmvCup_zero (x : X) : qmvCup x 0 = x := by
  rw [qmvCup_def, qmvCompl_zero, qmvMul_one, qmvAdd_zero]

/-- Left top absorption $1 \sqcup_{\mathrm{QMV}} x = 1$ in a quantum-MV algebra. -/
@[simp, grind =]
lemma one_qmvCup (x : X) : qmvCup 1 x = 1 := by
  rw [qmvCup_def, one_qmvMul, qmvCompl_qmvAdd_self]

/-- Right top absorption $x \sqcup_{\mathrm{QMV}} 1 = 1$ in a quantum-MV algebra. -/
@[simp, grind =]
lemma qmvCup_one (x : X) : qmvCup x 1 = 1 := by
  rw [qmvCup_def, qmvAdd_one]

/-- Idempotence $x \sqcup_{\mathrm{QMV}} x = x$ in a quantum-MV algebra. -/
@[simp, grind =]
lemma qmvCup_self (x : X) : qmvCup x x = x := by
  rw [qmvCup_def, qmvMul_qmvCompl_self, zero_qmvAdd]

/-- De Morgan law $(x \odot y)^* = x^* \oplus y^*$ in a quantum-MV algebra. -/
lemma qmvCompl_qmvMul (x y : X) : qmvCompl (qmvMul x y) = qmvAdd (qmvCompl x) (qmvCompl y) := by
  rw [qmvMul_def, qmvCompl_qmvCompl]

/-- De Morgan law $(x \oplus y)^* = x^* \odot y^*$ in a quantum-MV algebra. -/
lemma qmvCompl_qmvAdd (x y : X) : qmvCompl (qmvAdd x y) = qmvMul (qmvCompl x) (qmvCompl y) := by
  rw [qmvMul_def, qmvCompl_qmvCompl, qmvCompl_qmvCompl]

/-- De Morgan duality $(x \sqcap_{\mathrm{QMV}} y)^* = x^* \sqcup_{\mathrm{QMV}} y^*$ in a
quantum-MV algebra. -/
lemma qmvCompl_qmvCap (x y : X) :
    qmvCompl (qmvCap x y) = qmvCup (qmvCompl x) (qmvCompl y) := by
  rw [qmvCap_def, qmvCup_def, qmvCompl_qmvMul, qmvCompl_qmvAdd, qmvCompl_qmvCompl]

/-- De Morgan duality $(x \sqcup_{\mathrm{QMV}} y)^* = x^* \sqcap_{\mathrm{QMV}} y^*$ in a
quantum-MV algebra. -/
lemma qmvCompl_qmvCup (x y : X) :
    qmvCompl (qmvCup x y) = qmvCap (qmvCompl x) (qmvCompl y) := by
  rw [qmvCup_def, qmvCap_def, qmvCompl_qmvAdd, qmvCompl_qmvMul, qmvCompl_qmvCompl]

/-- Every quantum-MV algebra carries an underlying involutive right-m-BE algebra structure. -/
@[instance_reducible]
def toInvolutiveRightMBEAlgebra {X : Type*} (A : QuantumMVAlgebra X) :
    InvolutiveRightMBEAlgebra X where
  toZero := A.toZero
  toOne := A.toOne
  rOplus := @qmvAdd X A
  rCompl := @qmvCompl X A
  zero_rOplus := @zero_qmvAdd X A
  rOplus_comm := A.qmvAdd_comm
  rOplus_assoc := A.qmvAdd_assoc
  rOplus_one := @qmvAdd_one X A
  rOplus_rCompl_self := A.qmvAdd_qmvCompl_self
  one_eq_rCompl_zero := A.qmvCompl_zero.symm
  rCompl_rCompl := A.qmvCompl_qmvCompl

end QuantumMVAlgebra

end QuantumMVDefs

section EquivalenceWithQuantumWajsberg

open BEAlgebra BoundedBEAlgebra InvolutiveBEAlgebra QuantumMVAlgebra

namespace QuantumMVAlgebra

/-- Associates to a quantum-MV algebra $(X, \oplus, ^*, 0, 1)$ the quantum-Wajsberg algebra on `X`
with implication $x \to y := x^* \oplus y$ and order $x \le y \iff x^* \oplus y = 1$. -/
@[instance_reducible]
def toQuantumWajsbergAlgebra {X : Type*} (A : QuantumMVAlgebra X) :
    QuantumWajsbergAlgebra X :=
  let : QuantumMVAlgebra X := A
  let bnd : BoundedBEAlgebra X :=
    { toOne := A.toOne
      toZero := A.toZero
      le x y := qmvAdd (qmvCompl x) y = 1
      imp x y := qmvAdd (qmvCompl x) y
      imp_self := qmvCompl_qmvAdd_self
      imp_one x := qmvAdd_one (qmvCompl x)
      one_imp x := by rw [qmvCompl_one, zero_qmvAdd]
      imp_left_comm x y z := by
        rw [← qmvAdd_assoc, qmvAdd_comm (qmvCompl x) (qmvCompl y), qmvAdd_assoc]
      le_iff_imp_eq_one _ _ := Iff.rfl
      zero_le x := by rw [qmvCompl_zero, one_qmvAdd] }
  let base : InvolutiveBEAlgebra X :=
    { toBoundedBEAlgebra := bnd
      bCompl_bCompl x := by
        rw [@bCompl_def X bnd, @bCompl_def X bnd]
        change qmvAdd (qmvCompl (qmvAdd (qmvCompl x) 0)) 0 = x
        rw [qmvAdd_zero, qmvAdd_zero, qmvCompl_qmvCompl] }
  { toInvolutiveBEAlgebra := base
    imp_cap_cap x y z := by
      have hb : ∀ u : X, @bCompl X bnd u = qmvCompl u := fun u ↦ by
        rw [@bCompl_def X bnd]
        exact qmvAdd_zero (qmvCompl u)
      have hcap : ∀ u v : X, @cap X base u v = qmvCap u v := fun u v ↦ by
        rw [@cap_def X base, hb, hb, hb]
        change qmvCompl (qmvAdd (qmvCompl (qmvAdd (qmvCompl (qmvCompl u)) (qmvCompl v)))
          (qmvCompl v)) = qmvCap u v
        rw [qmvCompl_qmvCompl, ← qmvMul_def, ← qmvCap_def]
      change qmvAdd (qmvCompl x) (@cap X base (@cap X base x y) (@cap X base z x)) =
        @cap X base (qmvAdd (qmvCompl x) y) (qmvAdd (qmvCompl x) z)
      rw [hcap, hcap, hcap, hcap]
      simpa only [qmvCompl_qmvCompl] using qmvAdd_qmvCap_eq (qmvCompl x) y z }

@[simp]
lemma toQuantumWajsbergAlgebra_one {X : Type*} (A : QuantumMVAlgebra X) :
    @One.one X A.toQuantumWajsbergAlgebra.toOne = @One.one X A.toOne :=
  rfl

@[simp]
lemma toQuantumWajsbergAlgebra_zero {X : Type*} (A : QuantumMVAlgebra X) :
    @Zero.zero X A.toQuantumWajsbergAlgebra.toZero = @Zero.zero X A.toZero :=
  rfl

@[simp]
lemma toQuantumWajsbergAlgebra_imp {X : Type*} (A : QuantumMVAlgebra X) (x y : X) :
    @imp X A.toQuantumWajsbergAlgebra.toBEAlgebra x y =
      @qmvAdd X A (@qmvCompl X A x) y :=
  rfl

@[simp]
lemma toQuantumWajsbergAlgebra_bCompl {X : Type*} (A : QuantumMVAlgebra X) (x : X) :
    @bCompl X A.toQuantumWajsbergAlgebra.toBoundedBEAlgebra x = @qmvCompl X A x := by
  let : QuantumMVAlgebra X := A
  rw [@bCompl_def X A.toQuantumWajsbergAlgebra.toBoundedBEAlgebra,
    toQuantumWajsbergAlgebra_imp, qmvAdd_zero]

@[simp]
lemma toQuantumWajsbergAlgebra_oplus {X : Type*} (A : QuantumMVAlgebra X) (x y : X) :
    @oplus X A.toQuantumWajsbergAlgebra.toInvolutiveBEAlgebra x y = @qmvAdd X A x y := by
  let : QuantumMVAlgebra X := A
  rw [@oplus_def X A.toQuantumWajsbergAlgebra.toInvolutiveBEAlgebra,
    toQuantumWajsbergAlgebra_bCompl, toQuantumWajsbergAlgebra_imp, qmvCompl_qmvCompl]

@[simp]
lemma toQuantumWajsbergAlgebra_odot {X : Type*} (A : QuantumMVAlgebra X) (x y : X) :
    @odot X A.toQuantumWajsbergAlgebra.toInvolutiveBEAlgebra x y = @qmvMul X A x y := by
  let : QuantumMVAlgebra X := A
  rw [@odot_def X A.toQuantumWajsbergAlgebra.toInvolutiveBEAlgebra,
    toQuantumWajsbergAlgebra_bCompl, toQuantumWajsbergAlgebra_bCompl,
    toQuantumWajsbergAlgebra_imp, ← qmvMul_def]

@[simp]
lemma toQuantumWajsbergAlgebra_cup {X : Type*} (A : QuantumMVAlgebra X) (x y : X) :
    @cup X A.toQuantumWajsbergAlgebra.toBEAlgebra x y = @qmvCup X A x y := by
  let : QuantumMVAlgebra X := A
  rw [@cup_def X A.toQuantumWajsbergAlgebra.toBEAlgebra,
    toQuantumWajsbergAlgebra_imp, toQuantumWajsbergAlgebra_imp,
    qmvCup_def, qmvMul_def, qmvCompl_qmvCompl]

@[simp]
lemma toQuantumWajsbergAlgebra_cap {X : Type*} (A : QuantumMVAlgebra X) (x y : X) :
    @cap X A.toQuantumWajsbergAlgebra.toInvolutiveBEAlgebra x y = @qmvCap X A x y := by
  let : QuantumMVAlgebra X := A
  rw [@cap_eq_bCompl_cup_bCompl X A.toQuantumWajsbergAlgebra.toInvolutiveBEAlgebra,
    toQuantumWajsbergAlgebra_bCompl, toQuantumWajsbergAlgebra_bCompl,
    toQuantumWajsbergAlgebra_bCompl, toQuantumWajsbergAlgebra_cup,
    ← qmvCompl_qmvCap, qmvCompl_qmvCompl]

end QuantumMVAlgebra

namespace QuantumWajsbergAlgebra

/-- Associates to a quantum-Wajsberg algebra $(X, \to, 0, 1)$ the quantum-MV algebra on `X` with
addition $x \oplus y := x^* \to y$ and complementation $x^* := x \to 0$. -/
@[instance_reducible]
def toQuantumMVAlgebra {X : Type*} (A : QuantumWajsbergAlgebra X) :
    QuantumMVAlgebra X :=
  let : QuantumWajsbergAlgebra X := A
  { toZero := A.toZero
    toOne := A.toOne
    qmvAdd := oplus
    qmvCompl := bCompl
    qmvAdd_comm := oplus_comm
    qmvAdd_assoc := oplus_assoc
    qmvAdd_qmvCompl_self := oplus_bCompl_self
    qmvAdd_zero := oplus_zero
    qmvCompl_qmvCompl := bCompl_bCompl
    qmvCompl_zero := bCompl_zero
    qmvAdd_qmvCap x y z := by
      have hm : ∀ u v : X, bCompl (oplus (bCompl u) (bCompl v)) = odot u v := fun u v ↦ by
        rw [oplus_eq_bCompl_odot, bCompl_bCompl, bCompl_bCompl, bCompl_bCompl]
      have hc : ∀ u v : X,
          bCompl (oplus (bCompl (oplus u (bCompl v))) (bCompl v)) = cap u v := fun u v ↦ by
        rw [hm, oplus_def, bCompl_imp_bCompl, odot_def, ← cap_eq_bCompl_imp_imp]
      dsimp only
      rw [hc (bCompl x) y, hc z (bCompl x), hc, hc (oplus x y) (oplus x z),
        oplus_def, oplus_def, oplus_def]
      exact imp_cap_cap (bCompl x) y z }

@[simp]
lemma toQuantumMVAlgebra_zero {X : Type*} (A : QuantumWajsbergAlgebra X) :
    @Zero.zero X A.toQuantumMVAlgebra.toZero = @Zero.zero X A.toZero :=
  rfl

@[simp]
lemma toQuantumMVAlgebra_one {X : Type*} (A : QuantumWajsbergAlgebra X) :
    @One.one X A.toQuantumMVAlgebra.toOne = @One.one X A.toOne :=
  rfl

@[simp]
lemma toQuantumMVAlgebra_qmvAdd {X : Type*} (A : QuantumWajsbergAlgebra X) (x y : X) :
    @qmvAdd X A.toQuantumMVAlgebra x y = @oplus X A.toInvolutiveBEAlgebra x y :=
  rfl

@[simp]
lemma toQuantumMVAlgebra_qmvCompl {X : Type*} (A : QuantumWajsbergAlgebra X) (x : X) :
    @qmvCompl X A.toQuantumMVAlgebra x = @bCompl X A.toBoundedBEAlgebra x :=
  rfl

@[simp]
lemma toQuantumMVAlgebra_qmvMul {X : Type*} (A : QuantumWajsbergAlgebra X) (x y : X) :
    @qmvMul X A.toQuantumMVAlgebra x y = @odot X A.toInvolutiveBEAlgebra x y := by
  let : QuantumWajsbergAlgebra X := A
  rw [@qmvMul_def X A.toQuantumMVAlgebra, toQuantumMVAlgebra_qmvCompl,
    toQuantumMVAlgebra_qmvAdd, toQuantumMVAlgebra_qmvCompl, toQuantumMVAlgebra_qmvCompl,
    oplus_eq_bCompl_odot, bCompl_bCompl, bCompl_bCompl, bCompl_bCompl]

@[simp]
lemma toQuantumMVAlgebra_qmvCap {X : Type*} (A : QuantumWajsbergAlgebra X) (x y : X) :
    @qmvCap X A.toQuantumMVAlgebra x y = @cap X A.toInvolutiveBEAlgebra x y := by
  let : QuantumWajsbergAlgebra X := A
  rw [@qmvCap_def X A.toQuantumMVAlgebra, toQuantumMVAlgebra_qmvMul,
    toQuantumMVAlgebra_qmvAdd, toQuantumMVAlgebra_qmvCompl,
    oplus_def, bCompl_imp_bCompl, odot_def, ← cap_eq_bCompl_imp_imp]

@[simp]
lemma toQuantumMVAlgebra_qmvCup {X : Type*} (A : QuantumWajsbergAlgebra X) (x y : X) :
    @qmvCup X A.toQuantumMVAlgebra x y = @cup X A.toBEAlgebra x y := by
  let : QuantumWajsbergAlgebra X := A
  rw [@qmvCup_def X A.toQuantumMVAlgebra, toQuantumMVAlgebra_qmvAdd,
    toQuantumMVAlgebra_qmvMul, toQuantumMVAlgebra_qmvCompl,
    oplus_def, odot_def, bCompl_bCompl, bCompl_bCompl, ← cup_def]

/-- Round-trip identity recovering a `QuantumWajsbergAlgebra` from its associated
`QuantumMVAlgebra`. -/
lemma toQuantumMVAlgebra_toQuantumWajsbergAlgebra {X : Type*}
    (A : QuantumWajsbergAlgebra X) :
    A.toQuantumMVAlgebra.toQuantumWajsbergAlgebra = A := by
  let : QuantumWajsbergAlgebra X := A
  refine QuantumWajsbergAlgebra.ext rfl rfl fun x y ↦ ?_
  rw [QuantumMVAlgebra.toQuantumWajsbergAlgebra_imp, toQuantumMVAlgebra_qmvAdd,
    toQuantumMVAlgebra_qmvCompl, oplus_def, bCompl_bCompl]

end QuantumWajsbergAlgebra

namespace QuantumMVAlgebra

/-- Round-trip identity recovering a `QuantumMVAlgebra` from its associated
`QuantumWajsbergAlgebra`. -/
lemma toQuantumWajsbergAlgebra_toQuantumMVAlgebra {X : Type*}
    (A : QuantumMVAlgebra X) :
    A.toQuantumWajsbergAlgebra.toQuantumMVAlgebra = A := by
  refine QuantumMVAlgebra.ext rfl rfl (fun x y ↦ ?_) (fun x ↦ ?_)
  · rw [QuantumWajsbergAlgebra.toQuantumMVAlgebra_qmvAdd, toQuantumWajsbergAlgebra_oplus]
  · rw [QuantumWajsbergAlgebra.toQuantumMVAlgebra_qmvCompl, toQuantumWajsbergAlgebra_bCompl]

/-- Canonical definitional equivalence between Giuntini's quantum-MV algebras and Ciungu's
quantum-Wajsberg algebras on the same carrier `X`. -/
def equivQuantumWajsbergAlgebra (X : Type*) :
    QuantumMVAlgebra X ≃ QuantumWajsbergAlgebra X where
  toFun := toQuantumWajsbergAlgebra
  invFun := QuantumWajsbergAlgebra.toQuantumMVAlgebra
  left_inv := toQuantumWajsbergAlgebra_toQuantumMVAlgebra
  right_inv := QuantumWajsbergAlgebra.toQuantumMVAlgebra_toQuantumWajsbergAlgebra

@[simp]
lemma equivQuantumWajsbergAlgebra_apply {X : Type*} (A : QuantumMVAlgebra X) :
    equivQuantumWajsbergAlgebra X A = A.toQuantumWajsbergAlgebra :=
  rfl

@[simp]
lemma equivQuantumWajsbergAlgebra_symm_apply {X : Type*} (A : QuantumWajsbergAlgebra X) :
    (equivQuantumWajsbergAlgebra X).symm A = A.toQuantumMVAlgebra :=
  rfl

end QuantumMVAlgebra

end EquivalenceWithQuantumWajsberg

section OrthomodularCharacterization

open QuantumMVAlgebra Ortholattice

namespace ComplOrthomodularLattice

/-- Dvurečenskij–Pulmannová: every orthomodular lattice `L` determines a quantum-MV algebra with
`qmvAdd := (· ⊔ ·)`, `qmvCompl := Compl.compl`, `0 := ⊥`, and `1 := ⊤`. -/
@[instance_reducible]
def toQuantumMVAlgebra {L : Type*} [ComplOrthomodularLattice L] : QuantumMVAlgebra L where
  zero := ⊥
  one := ⊤
  qmvAdd := (· ⊔ ·)
  qmvCompl := Compl.compl
  qmvAdd_comm := sup_comm
  qmvAdd_assoc := sup_assoc
  qmvAdd_qmvCompl_self := Ortholattice.sup_compl_eq_top
  qmvAdd_zero := sup_bot_eq
  qmvCompl_qmvCompl := Ortholattice.compl_compl
  qmvCompl_zero := Ortholattice.compl_bot
  qmvAdd_qmvCap x y z := by
    have hm : ∀ u v : L, (uᶜ ⊔ vᶜ)ᶜ = u ⊓ v := fun u v ↦ by
      rw [Ortholattice.compl_sup, Ortholattice.compl_compl, Ortholattice.compl_compl]
    have hc : ∀ u v : L, ((u ⊔ vᶜ)ᶜ ⊔ vᶜ)ᶜ = sasakiProj v u := fun u v ↦ by
      rw [hm, sasakiProj_def, inf_comm, sup_comm]
    dsimp only
    rw [hc xᶜ y, hc z xᶜ, hc, hc (x ⊔ y) (x ⊔ z)]
    let p : L := sasakiProj y xᶜ
    let w : L := sasakiProj xᶜ z
    have hwx : w ≤ xᶜ := sasakiProj_le xᶜ z
    have hxw : x ≤ wᶜ := by
      simpa only [Ortholattice.compl_compl] using Ortholattice.compl_anti hwx
    have hcomm1 : Commutes x w := by
      simpa only [Ortholattice.compl_compl] using (Commutes.of_le hxw).compl_right
    have hcomm2 : Commutes x (wᶜ ⊔ p) := Commutes.of_le (hxw.trans le_sup_left)
    have hsup_w : x ⊔ w = x ⊔ z := by
      have hom := ComplOrthomodularLattice.orthomodular (le_sup_left : x ≤ x ⊔ z)
      simpa only [w, sasakiProj_def, Ortholattice.compl_compl, inf_comm] using hom.symm
    have hyp : (x ⊓ y) ⊔ p = y := by
      have hom := ComplOrthomodularLattice.orthomodular (inf_le_right : x ⊓ y ≤ y)
      have hp_eq : p = y ⊓ (x ⊓ y)ᶜ := by
        change sasakiProj y xᶜ = y ⊓ (x ⊓ y)ᶜ
        rw [sasakiProj_def, ← Ortholattice.compl_inf y x, inf_comm y x]
      rw [hp_eq]
      exact hom.symm
    have hsup_p : x ⊔ p = x ⊔ y := by
      calc
        x ⊔ p = (x ⊔ (x ⊓ y)) ⊔ p := by rw [sup_inf_self]
        _ = x ⊔ ((x ⊓ y) ⊔ p) := sup_assoc x (x ⊓ y) p
        _ = x ⊔ y := by rw [hyp]
    have hwc : wᶜ = x ⊔ (x ⊔ z)ᶜ := by
      simp only [w, sasakiProj_def, Ortholattice.compl_inf, Ortholattice.compl_compl]
    have hsup2 : x ⊔ (wᶜ ⊔ p) = (x ⊔ z)ᶜ ⊔ (x ⊔ y) := by
      calc
        x ⊔ (wᶜ ⊔ p) = wᶜ ⊔ (x ⊔ p) := by rw [← sup_assoc, sup_comm x wᶜ, sup_assoc]
        _ = (x ⊔ (x ⊔ z)ᶜ) ⊔ (x ⊔ y) := by rw [hwc, hsup_p]
        _ = (x ⊔ z)ᶜ ⊔ ((x ⊔ x) ⊔ y) := by ac_rfl
        _ = (x ⊔ z)ᶜ ⊔ (x ⊔ y) := by rw [sup_idem]
    change x ⊔ sasakiProj w p = sasakiProj (x ⊔ z) (x ⊔ y)
    rw [sasakiProj_def w p, sup_inf_eq_of_commutes hcomm1 hcomm2, hsup_w, hsup2,
      ← sasakiProj_def]

@[simp]
lemma toQuantumMVAlgebra_zero {L : Type*} [ComplOrthomodularLattice L] :
    @Zero.zero L toQuantumMVAlgebra.toZero = (⊥ : L) :=
  rfl

@[simp]
lemma toQuantumMVAlgebra_one {L : Type*} [ComplOrthomodularLattice L] :
    @One.one L toQuantumMVAlgebra.toOne = (⊤ : L) :=
  rfl

@[simp]
lemma toQuantumMVAlgebra_qmvAdd {L : Type*} [ComplOrthomodularLattice L] (x y : L) :
    @qmvAdd L toQuantumMVAlgebra x y = x ⊔ y :=
  rfl

@[simp]
lemma toQuantumMVAlgebra_qmvCompl {L : Type*} [ComplOrthomodularLattice L] (x : L) :
    @qmvCompl L toQuantumMVAlgebra x = xᶜ :=
  rfl

@[simp]
lemma toQuantumMVAlgebra_qmvMul {L : Type*} [ComplOrthomodularLattice L] (x y : L) :
    @qmvMul L toQuantumMVAlgebra x y = x ⊓ y := by
  rw [@qmvMul_def L toQuantumMVAlgebra]
  change (xᶜ ⊔ yᶜ)ᶜ = x ⊓ y
  rw [Ortholattice.compl_sup, Ortholattice.compl_compl, Ortholattice.compl_compl]

/-- In the quantum-MV algebra induced by an orthomodular lattice, `qmvCap x y` coincides with the
Sasaki projection `Ortholattice.sasakiProj y x`. -/
@[simp]
theorem toQuantumMVAlgebra_qmvCap {L : Type*} [ComplOrthomodularLattice L] (x y : L) :
    @qmvCap L toQuantumMVAlgebra x y = sasakiProj y x := by
  rw [@qmvCap_def L toQuantumMVAlgebra, toQuantumMVAlgebra_qmvMul,
    toQuantumMVAlgebra_qmvAdd, toQuantumMVAlgebra_qmvCompl, sasakiProj_def, inf_comm, sup_comm]

@[simp]
lemma toQuantumMVAlgebra_qmvCup {L : Type*} [ComplOrthomodularLattice L] (x y : L) :
    @qmvCup L toQuantumMVAlgebra x y = (x ⊓ yᶜ) ⊔ y := by
  rw [@qmvCup_def L toQuantumMVAlgebra, toQuantumMVAlgebra_qmvAdd,
    toQuantumMVAlgebra_qmvMul, toQuantumMVAlgebra_qmvCompl]

/-- In the quantum-MV algebra of an orthomodular lattice `L`, the Sasaki-type meet `qmvCap` is
commutative if and only if `L` satisfies `x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z)`. -/
theorem toQuantumMVAlgebra_qmvCap_comm_iff_distrib {L : Type*} [ComplOrthomodularLattice L] :
    (∀ x y : L, @qmvCap L toQuantumMVAlgebra x y = @qmvCap L toQuantumMVAlgebra y x) ↔
      ∀ x y z : L, x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z) := by
  simp only [toQuantumMVAlgebra_qmvCap]
  constructor
  · intro hcomm x y z
    have hall : ∀ u v : L, Commutes u v := fun u v ↦ by
      rw [commutes_iff_sasakiProj_eq_inf]
      refine le_antisymm (le_inf (sasakiProj_le u v) ?_) (inf_le_sasakiProj u v)
      rw [← hcomm u v]
      exact sasakiProj_le v u
    exact inf_sup_eq_of_commutes (hall x y) (hall x z)
  · intro hdist x y
    rw [sasakiProj_def, sasakiProj_def, hdist, hdist, Ortholattice.inf_compl_eq_bot,
      Ortholattice.inf_compl_eq_bot, bot_sup_eq, bot_sup_eq, inf_comm]

/-- Converse of Dvurečenskij–Pulmannová: if an ortholattice `L` carries a `QuantumMVAlgebra`
structure with `qmvAdd = (· ⊔ ·)` and `qmvCompl = Compl.compl`, then `L` is an orthomodular
lattice. -/
@[instance_reducible]
def ofQuantumMVAlgebra {L : Type*} [Ortholattice L] (Q : QuantumMVAlgebra L)
    (hAdd : @qmvAdd L Q = (· ⊔ ·))
    (hCompl : @qmvCompl L Q = Compl.compl) : ComplOrthomodularLattice L where
  orthomodular {x y} hxy := by
    have hdual : ∀ ⦃u v : L⦄, u ≤ v → u = v ⊓ (u ⊔ vᶜ) := fun u v huv ↦ by
      have hm : ∀ a b : L, @qmvMul L Q a b = a ⊓ b := fun a b ↦ by
        rw [@qmvMul_def L Q, hAdd, hCompl]
        dsimp only
        rw [Ortholattice.compl_sup, Ortholattice.compl_compl, Ortholattice.compl_compl]
      have hc : ∀ a b : L, @qmvCap L Q a b = (a ⊔ bᶜ) ⊓ b := fun a b ↦ by
        rw [@qmvCap_def L Q, hm, hAdd, hCompl]
      have hqmv := @qmvAdd_qmvCap_eq L Q u ⊥ v
      rw [hc, hc, hc, hc, hAdd, hCompl] at hqmv
      dsimp only at hqmv
      rw [inf_bot_eq, bot_sup_eq, Ortholattice.compl_inf_eq_bot, sup_bot_eq,
        sup_eq_right.mpr huv, inf_comm] at hqmv
      exact hqmv
    exact (Ortholattice.orthomodular_iff_dual.mpr hdual) hxy

end ComplOrthomodularLattice

/-- Dvurečenskij–Pulmannová characterization: an ortholattice `L` determines a `QuantumMVAlgebra`
with `qmvAdd = (· ⊔ ·)`, `qmvCompl = Compl.compl`, `0 = ⊥`, and `1 = ⊤` if and only if `L`
satisfies Husimi's orthomodular law. -/
theorem Ortholattice.exists_quantumMVAlgebra_iff_orthomodular {L : Type*} [Ortholattice L] :
    (∃ Q : QuantumMVAlgebra L,
      @qmvAdd L Q = (· ⊔ ·) ∧
      @qmvCompl L Q = Compl.compl ∧
      @Zero.zero L Q.toZero = ⊥ ∧
      @One.one L Q.toOne = ⊤) ↔
    ∀ ⦃x y : L⦄, x ≤ y → y = x ⊔ (y ⊓ xᶜ) := by
  constructor
  · rintro ⟨Q, hAdd, hCompl, -, -⟩ x y hxy
    let M : ComplOrthomodularLattice L := ComplOrthomodularLattice.ofQuantumMVAlgebra Q hAdd hCompl
    exact @ComplOrthomodularLattice.orthomodular L M x y hxy
  · intro hom
    let M : ComplOrthomodularLattice L := { orthomodular := fun {x y} hxy ↦ hom hxy }
    exact ⟨@ComplOrthomodularLattice.toQuantumMVAlgebra L M, rfl, rfl, rfl, rfl⟩

end OrthomodularCharacterization

section ConcreteModels

/-- Canonical two-element Boolean quantum-MV algebra structure on `Bool`. -/
instance Bool.instQuantumMVAlgebra : QuantumMVAlgebra Bool :=
  ComplOrthomodularLattice.toQuantumMVAlgebra

namespace ClosedSubmodule

/-- The orthomodular lattice `ClosedSubmodule 𝕜 E` of closed linear subspaces of a Hilbert space
`E` forms a quantum-MV algebra with `qmvAdd = (· ⊔ ·)`, `qmvCompl = (·ᗮ)`, `0 = ⊥`, and `1 = ⊤`. -/
instance instQuantumMVAlgebra {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] : QuantumMVAlgebra (ClosedSubmodule 𝕜 E) :=
  ComplOrthomodularLattice.toQuantumMVAlgebra

/-- On the real Hilbert plane `EuclideanSpace ℝ (Fin 2)`, the quantum-MV operation `qmvCap` on
closed subspaces is non-commutative, witnessing a genuine non-Boolean (and non-MV) quantum-MV
algebra. -/
theorem exists_qmvCap_ne_euclideanFin2 :
    ∃ X Y : ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2)),
      QuantumMVAlgebra.qmvCap X Y ≠ QuantumMVAlgebra.qmvCap Y X := by
  by_contra! hcomm
  obtain ⟨X, Y, Z, hne⟩ := not_distrib_closedSubmodule_euclideanFin2
  exact hne ((ComplOrthomodularLattice.toQuantumMVAlgebra_qmvCap_comm_iff_distrib.mp hcomm) X Y Z)

end ClosedSubmodule

/-- Sharpness counterexample: the six-element benzene ortholattice `BenzeneO6` does not determine a
quantum-MV algebra under `(⊔, ᶜ, ⊥, ⊤)`. -/
theorem BenzeneO6.not_exists_quantumMVAlgebra :
    ¬ ∃ Q : QuantumMVAlgebra BenzeneO6,
      @QuantumMVAlgebra.qmvAdd BenzeneO6 Q = (· ⊔ ·) ∧
      @QuantumMVAlgebra.qmvCompl BenzeneO6 Q = Compl.compl ∧
      @Zero.zero BenzeneO6 Q.toZero = ⊥ ∧
      @One.one BenzeneO6 Q.toOne = ⊤ := by
  rw [Ortholattice.exists_quantumMVAlgebra_iff_orthomodular]
  exact Ortholattice.not_orthomodular_benzeneO6

end ConcreteModels

end
