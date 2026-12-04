module

public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import TauCeti.RingTheory.Frobenius

import Mathlib.NumberTheory.Zsqrtd.QuadraticReciprocity
import Mathlib.RingTheory.Ideal.Int

/-!
# Arithmetic Frobenius Elements, Inertia Cosets, and Tower Compatibility

This module develops the ring-theoretic API of arithmetic Frobenius endomorphisms
`AlgHom.IsArithFrobAt` and monoid/group Frobenius elements `IsArithFrobAt` at an ideal
$Q \subseteq S$ of a commutative $R$-algebra $S$, extending `Mathlib.RingTheory.Frobenius`,
`TauCeti.RingTheory.Frobenius`, and `TauCeti.RingTheory.Frobenius.PowerResidue`.

## Main declarations

- `Ideal.arithFrobSet`, `AlgHom.isArithFrobAt_top`, `isArithFrobAt_top`, `Ideal.arithFrobSet_top`:
  the arithmetic Frobenius locus $\mathrm{Frob}_R(M, Q) \subseteq M$ and its unit-ideal boundary.
- `AlgHom.IsArithFrobAt.mk_pow_apply`, `AlgHom.IsArithFrobAt.pow_sub_pow_mem`,
  `AlgHom.isArithFrobAt_id_iff`, `isArithFrobAt_one_iff`, `AlgHom.tfae_isArithFrobAt_id`,
  `AlgHom.isArithFrobAt_id_iff_card_eq`, `AlgHom.isArithFrobAt_id_iff_bijective_quotientMap`,
  `isArithFrobAt_one_iff_card_eq`, `isArithFrobAt_one_iff_bijective_quotientMap`: iterate
  congruences $\varphi^n(x) \equiv x^{q^n} \pmod{Q}$ and identity Frobenius characterizations.
- `IsArithFrobAt.mul_of_mem_inertia_left`, `IsArithFrobAt.iff_mul_inv_mem_inertia`,
  `IsArithFrobAt.inertiaLeftCosetEquiv`, `IsArithFrobAt.iff_inv_mul_mem_inertia_of_mem_stabilizer`,
  `IsArithFrobAt.inertiaRightCosetEquivOfMemStabilizer`,
  `IsArithFrobAt.iff_inv_mul_mem_inertia`, `IsArithFrobAt.inertiaRightCosetEquiv`,
  `IsArithFrobAt.pow_mem_inertia_iff`, `isArithFrobAt_conj_iff`, `Ideal.arithFrobSetConjEquiv`:
  left/right inertia coset torsor bijections, iterate inertia criterion, and conjugation
  equivariance.
- `AlgHom.IsArithFrobAt.of_card_eq_pow`, `AlgHom.IsArithFrobAt.of_restrictScalars_eq_pow`,
  `IsArithFrobAt.of_card_eq_pow`, `IsArithFrobAt.pow_of_card_eq_pow`,
  `AlgHom.IsArithFrobAt.iff_eq_of_isUnramifiedAt`, `IsArithFrobAt.iff_eq_of_isUnramifiedAt`,
  `AlgHom.IsArithFrobAt.of_intertwine_under`, `IsArithFrobAt.quotientGroup_mk_fixedPoints_under`,
  `AlgHom.isArithFrobAt_inf_iff`, `isArithFrobAt_inf_iff`: tower base-extension power laws,
  unramified uniqueness, invariant subalgebra descent, and ideal intersections.
- `GaussianInt.starAlgHom`, `GaussianInt.starAlgEquiv`, `GaussianInt.idealThree`,
  `GaussianInt.instIsPrimeIdealThree`, `GaussianInt.isArithFrobAt_starAlgHom_idealThree`,
  `GaussianInt.not_isArithFrobAt_id_idealThree`, `GaussianInt.idealTwoAddI`,
  `GaussianInt.instIsPrimeIdealTwoAddI`, `GaussianInt.isArithFrobAt_id_idealTwoAddI`,
  `GaussianInt.not_isArithFrobAt_starAlgHom_idealTwoAddI`: Gaussian integer witnesses at inert and
  split primes.
-/

@[expose] public section

open scoped Pointwise nonZeroDivisors

/-! ### Arithmetic Frobenius Locus and Unit-Ideal Boundary -/

namespace Ideal

section ArithFrobSet

variable (R : Type*) [CommRing R] {S : Type*} [CommRing S] [Algebra R S]
variable (M : Type*) [Monoid M] [MulSemiringAction M S] [SMulCommClass M R S]

/-- The set $\mathrm{Frob}_R(M, Q)$ of elements in an acting monoid $M$ that act as arithmetic
Frobenius endomorphisms on $S$ at an ideal $Q \subseteq S$ over $R$. -/
def arithFrobSet (Q : Ideal S) : Set M :=
  {σ : M | IsArithFrobAt R σ Q}

/-- Explicit set-comprehension formula for `Ideal.arithFrobSet`. -/
theorem arithFrobSet_def (Q : Ideal S) :
    Q.arithFrobSet R M = {σ : M | IsArithFrobAt R σ Q} :=
  rfl

/-- Membership criterion for `Ideal.arithFrobSet`: `σ ∈ Q.arithFrobSet R M` iff
`IsArithFrobAt R σ Q`. -/
@[simp, grind =]
theorem mem_arithFrobSet_iff {Q : Ideal S} {σ : M} :
    σ ∈ Q.arithFrobSet R M ↔ IsArithFrobAt R σ Q :=
  Iff.rfl

end ArithFrobSet

end Ideal

section BoundaryAndIdentity

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- Every $R$-algebra endomorphism of $S$ is an arithmetic Frobenius at the unit ideal $\top$. -/
@[simp]
theorem AlgHom.isArithFrobAt_top (φ : S →ₐ[R] S) : φ.IsArithFrobAt ⊤ :=
  fun _ ↦ Submodule.mem_top

/-- Every element of a monoid acting by $R$-algebra endomorphisms on $S$ is an arithmetic
Frobenius at the unit ideal $\top$. -/
theorem isArithFrobAt_top {M : Type*} [Monoid M] [MulSemiringAction M S] [SMulCommClass M R S]
    (σ : M) : IsArithFrobAt R σ (⊤ : Ideal S) :=
  AlgHom.isArithFrobAt_top _

variable (R) in
/-- At the unit ideal $\top \subseteq S$, the arithmetic Frobenius locus in $M$ is `Set.univ`. -/
@[simp]
theorem Ideal.arithFrobSet_top (M : Type*) [Monoid M] [MulSemiringAction M S]
    [SMulCommClass M R S] :
    (⊤ : Ideal S).arithFrobSet R M = Set.univ :=
  Set.eq_univ_of_forall isArithFrobAt_top

namespace AlgHom.IsArithFrobAt

/-- Iterating an arithmetic Frobenius $R$-algebra endomorphism $\varphi : S \to S$ at $Q$ raises
residue classes in $S / Q$ to the $q^n$-th power, where $q = \#(R / (Q \cap R))$. -/
theorem mk_pow_apply {φ : S →ₐ[R] S} {Q : Ideal S} (H : φ.IsArithFrobAt Q) (n : ℕ) (x : S) :
    Ideal.Quotient.mk Q ((φ ^ n) x) =
      (Ideal.Quotient.mk Q x) ^ (Nat.card (R ⧸ Q.under R) ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', AlgHom.mul_apply, pow_succ, pow_mul, ← ih]
    exact H.mk_apply _

/-- If $\varphi : S \to S$ is an arithmetic Frobenius at $Q$ over $R$, then for every
$n \in \mathbb{N}$ and $x \in S$, $\varphi^n(x) - x^{q^n} \in Q$ where
$q = \#(R / (Q \cap R))$. -/
theorem pow_sub_pow_mem {φ : S →ₐ[R] S} {Q : Ideal S} (H : φ.IsArithFrobAt Q) (n : ℕ) (x : S) :
    (φ ^ n) x - x ^ (Nat.card (R ⧸ Q.under R) ^ n) ∈ Q := by
  rw [← Ideal.Quotient.eq, map_pow]
  exact H.mk_pow_apply n x

end AlgHom.IsArithFrobAt

/-- The identity $R$-algebra endomorphism $\mathrm{id}_S$ is an arithmetic Frobenius at $Q$ if and
only if $x - x^{\#(R / (Q \cap R))} \in Q$ for all $x \in S$. -/
theorem AlgHom.isArithFrobAt_id_iff {Q : Ideal S} :
    (AlgHom.id R S).IsArithFrobAt Q ↔ ∀ x : S, x - x ^ Nat.card (R ⧸ Q.under R) ∈ Q :=
  Iff.rfl

/-- The identity element $1 \in M$ of an acting monoid is an arithmetic Frobenius at $Q$ over $R$
if and only if $x - x^{\#(R / (Q \cap R))} \in Q$ for all $x \in S$. -/
theorem isArithFrobAt_one_iff {M : Type*} [Monoid M] [MulSemiringAction M S]
    [SMulCommClass M R S] {Q : Ideal S} :
    IsArithFrobAt R (1 : M) Q ↔ ∀ x : S, x - x ^ Nat.card (R ⧸ Q.under R) ∈ Q := by
  simp [IsArithFrobAt, AlgHom.IsArithFrobAt]

/-- For a prime ideal $Q \subseteq S$ with finite quotient $S / Q$, the following are equivalent:
(1) $\mathrm{id}_S$ is an arithmetic Frobenius at $Q$ over $R$;
(2) $\#(S / Q) = \#(R / (Q \cap R))$;
(3) the canonical residue homomorphism $R / (Q \cap R) \to S / Q$ is bijective. -/
theorem AlgHom.tfae_isArithFrobAt_id {Q : Ideal S} [Q.IsPrime] [_root_.Finite (S ⧸ Q)] :
    [ (AlgHom.id R S).IsArithFrobAt Q,
      Nat.card (S ⧸ Q) = Nat.card (R ⧸ Q.under R),
      Function.Bijective (Ideal.quotientMap Q (algebraMap R S) le_rfl) ].TFAE := by
  open Polynomial in
  have hQmax : Q.IsMaximal :=
    Ideal.Quotient.maximal_of_isField Q (Finite.isField_of_domain (S ⧸ Q))
  let _ : Field (S ⧸ Q) := Ideal.Quotient.field Q
  have hinj : Function.Injective (Ideal.quotientMap Q (algebraMap R S) le_rfl) :=
    Ideal.quotientMap_injective
  have _ : _root_.Finite (R ⧸ Q.under R) := .of_injective _ hinj
  tfae_have 1 → 2 := by
    intro hid
    have hle : Nat.card (S ⧸ Q) ≤ Nat.card (R ⧸ Q.under R) := by
      classical
      let _ : Fintype (S ⧸ Q) := Fintype.ofFinite (S ⧸ Q)
      set q := Nat.card (R ⧸ Q.under R)
      have hq1 : 1 < q := by
        let _ : Fintype (R ⧸ Q.under R) := Fintype.ofFinite (R ⧸ Q.under R)
        let _ : Nontrivial (R ⧸ Q.under R) :=
          Ideal.Quotient.nontrivial_iff.mpr (Ideal.IsPrime.ne_top inferInstance)
        simpa [q, Nat.card_eq_fintype_card] using Fintype.one_lt_card
      have hpne : (X ^ q - X : (S ⧸ Q)[X]) ≠ 0 := X_pow_sub_X_ne_zero hq1
      have hsub : (Finset.univ : Finset (S ⧸ Q)).val ≤ (X ^ q - X : (S ⧸ Q)[X]).roots := by
        rw [Multiset.le_iff_subset Finset.univ.nodup]
        intro y _
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
        rw [mem_roots hpne, IsRoot.def, eval_sub, eval_pow, eval_X, sub_eq_zero]
        exact (hid.mk_apply x).symm
      calc Nat.card (S ⧸ Q) = Fintype.card (S ⧸ Q) := Nat.card_eq_fintype_card
        _ = (Finset.univ : Finset (S ⧸ Q)).val.card := rfl
        _ ≤ (X ^ q - X : (S ⧸ Q)[X]).roots.card := Multiset.card_le_card hsub
        _ ≤ (X ^ q - X : (S ⧸ Q)[X]).natDegree := card_roots' _
        _ = q := by
          rw [natDegree_sub_eq_left_of_natDegree_lt]
          · exact natDegree_X_pow q
          · rw [natDegree_X, natDegree_X_pow]
            exact hq1
    exact le_antisymm hle (Nat.card_le_card_of_injective _ hinj)
  tfae_have 2 → 3 := fun hcard ↦
    (Nat.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard.symm⟩
  tfae_have 3 → 1 := by
    intro hbij
    have hcard : Nat.card (R ⧸ Q.under R) = Nat.card (S ⧸ Q) := Nat.card_eq_of_bijective _ hbij
    classical
    let _ : Fintype (S ⧸ Q) := Fintype.ofFinite (S ⧸ Q)
    intro x
    rw [AlgHom.id_apply, hcard, Nat.card_eq_fintype_card, ← Ideal.Quotient.eq, map_pow,
      FiniteField.pow_card]
  tfae_finish

/-- At a prime ideal $Q \subseteq S$ with finite quotient $S / Q$, $\mathrm{id}_S$ is an arithmetic
Frobenius over $R$ if and only if $\#(S / Q) = \#(R / (Q \cap R))$. -/
theorem AlgHom.isArithFrobAt_id_iff_card_eq {Q : Ideal S} [Q.IsPrime] [_root_.Finite (S ⧸ Q)] :
    (AlgHom.id R S).IsArithFrobAt Q ↔ Nat.card (S ⧸ Q) = Nat.card (R ⧸ Q.under R) :=
  (AlgHom.tfae_isArithFrobAt_id (R := R) (Q := Q)).out 1 2

/-- At a prime ideal $Q \subseteq S$ with finite quotient $S / Q$, $\mathrm{id}_S$ is an arithmetic
Frobenius over $R$ if and only if the canonical map $R / (Q \cap R) \to S / Q$ is bijective. -/
theorem AlgHom.isArithFrobAt_id_iff_bijective_quotientMap {Q : Ideal S} [Q.IsPrime]
    [_root_.Finite (S ⧸ Q)] :
    (AlgHom.id R S).IsArithFrobAt Q ↔
      Function.Bijective (Ideal.quotientMap Q (algebraMap R S) le_rfl) :=
  (AlgHom.tfae_isArithFrobAt_id (R := R) (Q := Q)).out 1 3

/-- At a prime ideal $Q \subseteq S$ with finite quotient $S / Q$, $1 \in M$ is an arithmetic
Frobenius over $R$ if and only if $\#(S / Q) = \#(R / (Q \cap R))$. -/
theorem isArithFrobAt_one_iff_card_eq {M : Type*} [Monoid M] [MulSemiringAction M S]
    [SMulCommClass M R S] {Q : Ideal S} [Q.IsPrime] [_root_.Finite (S ⧸ Q)] :
    IsArithFrobAt R (1 : M) Q ↔ Nat.card (S ⧸ Q) = Nat.card (R ⧸ Q.under R) := by
  rw [isArithFrobAt_one_iff, ← AlgHom.isArithFrobAt_id_iff, AlgHom.isArithFrobAt_id_iff_card_eq]

/-- At a prime ideal $Q \subseteq S$ with finite quotient $S / Q$, $1 \in M$ is an arithmetic
Frobenius over $R$ if and only if the canonical map $R / (Q \cap R) \to S / Q$ is bijective. -/
theorem isArithFrobAt_one_iff_bijective_quotientMap {M : Type*} [Monoid M] [MulSemiringAction M S]
    [SMulCommClass M R S] {Q : Ideal S} [Q.IsPrime] [_root_.Finite (S ⧸ Q)] :
    IsArithFrobAt R (1 : M) Q ↔
      Function.Bijective (Ideal.quotientMap Q (algebraMap R S) le_rfl) := by
  rw [isArithFrobAt_one_iff, ← AlgHom.isArithFrobAt_id_iff,
    AlgHom.isArithFrobAt_id_iff_bijective_quotientMap]

end BoundaryAndIdentity

/-! ### Inertia Coset Torsor and Conjugation -/

namespace IsArithFrobAt

section GroupAction

variable {R S G : Type*} [CommRing R] [CommRing S] [Algebra R S]
variable [Group G] [MulSemiringAction G S] [SMulCommClass G R S]

/-- Left-multiplying an arithmetic Frobenius element $\sigma \in G$ at $Q$ by an element
$\eta \in I_Q(G)$ of the inertia subgroup yields an arithmetic Frobenius at $Q$. -/
theorem mul_of_mem_inertia_left {Q : Ideal S} {σ η : G} (hσ : IsArithFrobAt R σ Q)
    (hη : η ∈ Q.inertia G) : IsArithFrobAt R (η * σ) Q := by
  intro x
  have h1 : η • (σ • x) - σ • x ∈ Q := Ideal.mem_inertia.mp hη (σ • x)
  simpa [mul_smul] using Q.add_mem h1 (hσ x)

/-- Unconditional left-coset characterization of the arithmetic Frobenius locus: given a reference
Frobenius $\sigma$ at $Q$, an element $\tau \in G$ is an arithmetic Frobenius at $Q$ if and only if
$\tau \sigma^{-1} \in I_Q(G)$. -/
theorem iff_mul_inv_mem_inertia {Q : Ideal S} {σ τ : G} (hσ : IsArithFrobAt R σ Q) :
    IsArithFrobAt R τ Q ↔ τ * σ⁻¹ ∈ Q.inertia G :=
  ⟨fun hτ ↦ hτ.mul_inv_mem_inertia hσ, fun h ↦ by
    simpa [inv_mul_cancel_right] using hσ.mul_of_mem_inertia_left h⟩

/-- Explicit left-coset bijection $I_Q(G) \simeq \mathrm{Frob}_R(G, Q)$, $\eta \mapsto \eta \sigma$,
associated with a reference arithmetic Frobenius $\sigma$ at an arbitrary ideal $Q \subseteq S$. -/
def inertiaLeftCosetEquiv {Q : Ideal S} {σ : G} (hσ : IsArithFrobAt R σ Q) :
    Q.inertia G ≃ Q.arithFrobSet R G where
  toFun η := ⟨(η : G) * σ, hσ.mul_of_mem_inertia_left η.2⟩
  invFun τ := ⟨(τ : G) * σ⁻¹, (hσ.iff_mul_inv_mem_inertia).mp τ.2⟩
  left_inv η := Subtype.ext (mul_inv_cancel_right (η : G) σ)
  right_inv τ := Subtype.ext (inv_mul_cancel_right (τ : G) σ)

/-- Evaluation formula for `IsArithFrobAt.inertiaLeftCosetEquiv`. -/
@[simp]
theorem inertiaLeftCosetEquiv_apply {Q : Ideal S} {σ : G} (hσ : IsArithFrobAt R σ Q)
    (η : Q.inertia G) :
    hσ.inertiaLeftCosetEquiv η = ⟨(η : G) * σ, hσ.mul_of_mem_inertia_left η.2⟩ :=
  rfl

/-- Inverse evaluation formula for `IsArithFrobAt.inertiaLeftCosetEquiv`. -/
@[simp]
theorem inertiaLeftCosetEquiv_symm_apply {Q : Ideal S} {σ : G} (hσ : IsArithFrobAt R σ Q)
    (τ : Q.arithFrobSet R G) :
    hσ.inertiaLeftCosetEquiv.symm τ =
      ⟨(τ : G) * σ⁻¹, (hσ.iff_mul_inv_mem_inertia).mp τ.2⟩ :=
  rfl

/-- Right-coset characterization of the arithmetic Frobenius locus when $\sigma$ stabilizes $Q$:
$\tau \in G$ is an arithmetic Frobenius at $Q$ if and only if $\sigma^{-1} \tau \in I_Q(G)$. -/
theorem iff_inv_mul_mem_inertia_of_mem_stabilizer {Q : Ideal S} {σ τ : G}
    (hσ : IsArithFrobAt R σ Q) (hstab : σ ∈ MulAction.stabilizer G Q) :
    IsArithFrobAt R τ Q ↔ σ⁻¹ * τ ∈ Q.inertia G := by
  refine ⟨fun hτ ↦ Ideal.mem_inertia.mpr fun x ↦ ?_, fun h ↦ ?_⟩
  · have hdiff : τ • x - σ • x ∈ Q := by simpa using sub_mem (hτ x) (hσ x)
    have hsmul : σ⁻¹ • (τ • x - σ • x) ∈ σ⁻¹ • Q := Ideal.smul_mem_pointwise_smul _ _ _ hdiff
    have hQ : σ⁻¹ • Q = Q :=
      MulAction.mem_stabilizer_iff.mp ((MulAction.stabilizer G Q).inv_mem hstab)
    rw [hQ, smul_sub, inv_smul_smul, ← mul_smul] at hsmul
    exact hsmul
  · simpa [mul_inv_cancel_left] using hσ.mul_of_mem_inertia h

/-- Right-coset characterization of the arithmetic Frobenius locus at a prime ideal $Q \subseteq S$:
given $\sigma \in \mathrm{Frob}_R(G, Q)$, $\tau \in \mathrm{Frob}_R(G, Q)$ if and only if
$\sigma^{-1} \tau \in I_Q(G)$. -/
theorem iff_inv_mul_mem_inertia {Q : Ideal S} [Q.IsPrime] {σ τ : G} (hσ : IsArithFrobAt R σ Q) :
    IsArithFrobAt R τ Q ↔ σ⁻¹ * τ ∈ Q.inertia G :=
  hσ.iff_inv_mul_mem_inertia_of_mem_stabilizer hσ.mem_stabilizer

/-- Explicit right-coset bijection $I_Q(G) \simeq \mathrm{Frob}_R(G, Q)$,
$\eta \mapsto \sigma \eta$, associated with a reference arithmetic Frobenius $\sigma$ stabilizing an
ideal $Q \subseteq S$ ($\sigma \in D_Q(G)$). -/
def inertiaRightCosetEquivOfMemStabilizer {Q : Ideal S} {σ : G} (hσ : IsArithFrobAt R σ Q)
    (hstab : σ ∈ MulAction.stabilizer G Q) :
    Q.inertia G ≃ Q.arithFrobSet R G where
  toFun η := ⟨σ * (η : G), hσ.mul_of_mem_inertia η.2⟩
  invFun τ := ⟨σ⁻¹ * (τ : G), (hσ.iff_inv_mul_mem_inertia_of_mem_stabilizer hstab).mp τ.2⟩
  left_inv η := Subtype.ext (inv_mul_cancel_left σ (η : G))
  right_inv τ := Subtype.ext (mul_inv_cancel_left σ (τ : G))

/-- Evaluation formula for `IsArithFrobAt.inertiaRightCosetEquivOfMemStabilizer`. -/
@[simp]
theorem inertiaRightCosetEquivOfMemStabilizer_apply {Q : Ideal S} {σ : G}
    (hσ : IsArithFrobAt R σ Q) (hstab : σ ∈ MulAction.stabilizer G Q) (η : Q.inertia G) :
    hσ.inertiaRightCosetEquivOfMemStabilizer hstab η = ⟨σ * (η : G), hσ.mul_of_mem_inertia η.2⟩ :=
  rfl

/-- Inverse evaluation formula for `IsArithFrobAt.inertiaRightCosetEquivOfMemStabilizer`. -/
@[simp]
theorem inertiaRightCosetEquivOfMemStabilizer_symm_apply {Q : Ideal S} {σ : G}
    (hσ : IsArithFrobAt R σ Q) (hstab : σ ∈ MulAction.stabilizer G Q) (τ : Q.arithFrobSet R G) :
    (hσ.inertiaRightCosetEquivOfMemStabilizer hstab).symm τ =
      ⟨σ⁻¹ * (τ : G), (hσ.iff_inv_mul_mem_inertia_of_mem_stabilizer hstab).mp τ.2⟩ :=
  rfl

/-- Explicit right-coset bijection $I_Q(G) \simeq \mathrm{Frob}_R(G, Q)$,
$\eta \mapsto \sigma \eta$, associated with a reference arithmetic Frobenius $\sigma$ at a prime
ideal $Q \subseteq S$. -/
def inertiaRightCosetEquiv {Q : Ideal S} [Q.IsPrime] {σ : G} (hσ : IsArithFrobAt R σ Q) :
    Q.inertia G ≃ Q.arithFrobSet R G :=
  hσ.inertiaRightCosetEquivOfMemStabilizer hσ.mem_stabilizer

/-- Evaluation formula for `IsArithFrobAt.inertiaRightCosetEquiv`. -/
@[simp]
theorem inertiaRightCosetEquiv_apply {Q : Ideal S} [Q.IsPrime] {σ : G}
    (hσ : IsArithFrobAt R σ Q) (η : Q.inertia G) :
    hσ.inertiaRightCosetEquiv η = ⟨σ * (η : G), hσ.mul_of_mem_inertia η.2⟩ :=
  rfl

/-- Inverse evaluation formula for `IsArithFrobAt.inertiaRightCosetEquiv`. -/
@[simp]
theorem inertiaRightCosetEquiv_symm_apply {Q : Ideal S} [Q.IsPrime] {σ : G}
    (hσ : IsArithFrobAt R σ Q) (τ : Q.arithFrobSet R G) :
    hσ.inertiaRightCosetEquiv.symm τ =
      ⟨σ⁻¹ * (τ : G), (hσ.iff_inv_mul_mem_inertia).mp τ.2⟩ :=
  rfl

/-- For an arithmetic Frobenius $\sigma \in G$ at $Q$ and $k \in \mathbb{N}$, the iterate $\sigma^k$
lies in the inertia subgroup $I_Q(G)$ if and only if $y^{q^k} = y$ for every residue class
$y \in S / Q$, where $q = \#(R / (Q \cap R))$. -/
theorem pow_mem_inertia_iff {Q : Ideal S} {σ : G} (hσ : IsArithFrobAt R σ Q) (k : ℕ) :
    σ ^ k ∈ Q.inertia G ↔ ∀ y : S ⧸ Q, y ^ (Nat.card (R ⧸ Q.under R) ^ k) = y := by
  rw [Ideal.mem_inertia]
  refine ⟨fun hk y ↦ ?_, fun hy x ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← hσ.mk_pow_smul k x, Ideal.Quotient.eq]
    exact hk x
  · rw [← Ideal.Quotient.eq, hσ.mk_pow_smul k x]
    exact hy (Ideal.Quotient.mk Q x)

end GroupAction

end IsArithFrobAt

section Conjugation

variable {R S G : Type*} [CommRing R] [CommRing S] [Algebra R S]
variable [Group G] [MulSemiringAction G S] [SMulCommClass G R S]

/-- Two-way equivariance of arithmetic Frobenius elements under conjugation: $c \sigma c^{-1}$ is an
arithmetic Frobenius at $c \cdot Q$ over $R$ if and only if $\sigma$ is an arithmetic Frobenius at
$Q$ over $R$. -/
@[simp]
theorem isArithFrobAt_conj_iff (c σ : G) (Q : Ideal S) :
    IsArithFrobAt R (c * σ * c⁻¹) (c • Q) ↔ IsArithFrobAt R σ Q := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.conj c⟩
  simpa [mul_assoc] using h.conj c⁻¹

variable (R G) in
/-- Conjugation by $c \in G$ maps the arithmetic Frobenius locus at $Q$ bijectively onto the
arithmetic Frobenius locus at $c \cdot Q$. -/
def Ideal.arithFrobSetConjEquiv (c : G) (Q : Ideal S) :
    Q.arithFrobSet R G ≃ (c • Q).arithFrobSet R G where
  toFun σ := ⟨c * (σ : G) * c⁻¹, (σ.2).conj c⟩
  invFun τ := ⟨c⁻¹ * (τ : G) * c, by
    have h := (τ.2).conj c⁻¹
    rwa [inv_inv, inv_smul_smul] at h⟩
  left_inv σ := Subtype.ext (by group)
  right_inv τ := Subtype.ext (by group)

/-- Evaluation formula for `Ideal.arithFrobSetConjEquiv`. -/
@[simp]
theorem Ideal.arithFrobSetConjEquiv_apply (c : G) (Q : Ideal S) (σ : Q.arithFrobSet R G) :
    Ideal.arithFrobSetConjEquiv R G c Q σ = ⟨c * (σ : G) * c⁻¹, (σ.2).conj c⟩ :=
  rfl

/-- Inverse evaluation formula for `Ideal.arithFrobSetConjEquiv`. -/
@[simp]
theorem Ideal.arithFrobSetConjEquiv_symm_apply (c : G) (Q : Ideal S)
    (τ : (c • Q).arithFrobSet R G) :
    (Ideal.arithFrobSetConjEquiv R G c Q).symm τ =
      ⟨c⁻¹ * (τ : G) * c, by
        have h := (τ.2).conj c⁻¹
        rwa [inv_inv, inv_smul_smul] at h⟩ :=
  rfl

/-- Conjugation of the arithmetic Frobenius locus by $1 \in G$ agrees with the canonical set
transport along `(one_smul G Q).symm`. -/
@[simp]
theorem Ideal.arithFrobSetConjEquiv_one (Q : Ideal S) :
    Ideal.arithFrobSetConjEquiv R G (1 : G) Q =
      Set.equivOfEq (congrArg (fun I : Ideal S ↦ I.arithFrobSet R G) (one_smul G Q).symm) := by
  ext σ
  simp

/-- Conjugation of the arithmetic Frobenius locus by a product $c_1 c_2 \in G$ factors as successive
conjugations by $c_2$ and $c_1$. -/
theorem Ideal.arithFrobSetConjEquiv_mul (c₁ c₂ : G) (Q : Ideal S) :
    Ideal.arithFrobSetConjEquiv R G (c₁ * c₂) Q =
      ((Ideal.arithFrobSetConjEquiv R G c₂ Q).trans
        (Ideal.arithFrobSetConjEquiv R G c₁ (c₂ • Q))).trans
        (Set.equivOfEq
          (congrArg (fun I : Ideal S ↦ I.arithFrobSet R G) (mul_smul c₁ c₂ Q).symm)) := by
  ext σ
  simp [mul_assoc]

end Conjugation

/-! ### Tower Power Laws, Invariant Subalgebra Descent, and Ideal Intersection -/

section TowerAndIntersection

/-- Base-extension power law along a commutative ring tower $R \to A \to S$: if
$\#(A / (Q \cap A)) = \#(R / (Q \cap R))^d$, $\varphi : S \to S$ is an arithmetic Frobenius at $Q$
over $R$, and $\psi : S \to S$ is an $A$-algebra endomorphism congruent modulo $Q$ to $\varphi^d$,
then $\psi$ is an arithmetic Frobenius at $Q$ over $A$. -/
theorem AlgHom.IsArithFrobAt.of_card_eq_pow {R A S : Type*} [CommRing R] [CommRing A] [CommRing S]
    [Algebra A S] [Algebra R S] {Q : Ideal S} {d : ℕ}
    (hcard : Nat.card (A ⧸ Q.under A) = Nat.card (R ⧸ Q.under R) ^ d)
    {φ : S →ₐ[R] S} (hφ : φ.IsArithFrobAt Q)
    {ψ : S →ₐ[A] S} (hψ : ∀ x : S, ψ x - (φ ^ d) x ∈ Q) :
    ψ.IsArithFrobAt Q := by
  intro x
  rw [hcard]
  have h1 := hψ x
  have h2 := hφ.pow_sub_pow_mem d x
  simpa using Q.add_mem h1 h2

/-- Specialization of `AlgHom.IsArithFrobAt.of_card_eq_pow` when $\psi$ restricts directly to
$\varphi^d$ over $R$. -/
theorem AlgHom.IsArithFrobAt.of_restrictScalars_eq_pow {R A S : Type*} [CommRing R] [CommRing A]
    [CommRing S] [Algebra R A] [Algebra A S] [Algebra R S] [IsScalarTower R A S]
    {Q : Ideal S} {d : ℕ}
    (hcard : Nat.card (A ⧸ Q.under A) = Nat.card (R ⧸ Q.under R) ^ d)
    {φ : S →ₐ[R] S} (hφ : φ.IsArithFrobAt Q)
    {ψ : S →ₐ[A] S} (hψ : ψ.restrictScalars R = φ ^ d) :
    ψ.IsArithFrobAt Q :=
  hφ.of_card_eq_pow hcard fun x ↦ by
    have hx : ψ x = (φ ^ d) x := by simpa using DFunLike.congr_fun hψ x
    simp [hx]

/-- Monoid-action form of the base-extension power law along $R \to A \to S$: if
$\#(A / (Q \cap A)) = \#(R / (Q \cap R))^d$, $\sigma \in M$ acts as an arithmetic Frobenius at $Q$
over $R$, and $\tau \in N$ acts congruently to $\sigma^d$ modulo $Q$, then $\tau$ is an arithmetic
Frobenius at $Q$ over $A$. -/
theorem IsArithFrobAt.of_card_eq_pow {R A S M N : Type*} [CommRing R] [CommRing A] [CommRing S]
    [Algebra A S] [Algebra R S]
    [Monoid M] [MulSemiringAction M S] [SMulCommClass M R S]
    [Monoid N] [MulSemiringAction N S] [SMulCommClass N A S]
    {Q : Ideal S} {d : ℕ}
    (hcard : Nat.card (A ⧸ Q.under A) = Nat.card (R ⧸ Q.under R) ^ d)
    {σ : M} (hσ : IsArithFrobAt R σ Q)
    {τ : N} (hτ : ∀ x : S, τ • x - (σ ^ d) • x ∈ Q) :
    IsArithFrobAt A τ Q := by
  refine AlgHom.IsArithFrobAt.of_card_eq_pow hcard hσ fun x ↦ ?_
  have hpow : ∀ k : ℕ, ((MulSemiringAction.toAlgHom R S σ) ^ k) x = (σ ^ k) • x := by
    intro k
    induction k generalizing x with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', AlgHom.mul_apply, ih, MulSemiringAction.toAlgHom_apply, ← mul_smul,
        ← pow_succ']
  rw [hpow d]
  exact hτ x

/-- Specialization of `IsArithFrobAt.of_card_eq_pow`: if an acting monoid $M$ commutes with both
$R$ and $A$ and $\#(A / (Q \cap A)) = \#(R / (Q \cap R))^d$, then $\sigma^d$ is an arithmetic
Frobenius at $Q$ over $A$ whenever $\sigma$ is an arithmetic Frobenius at $Q$ over $R$. -/
theorem IsArithFrobAt.pow_of_card_eq_pow {R A S M : Type*} [CommRing R] [CommRing A] [CommRing S]
    [Algebra A S] [Algebra R S]
    [Monoid M] [MulSemiringAction M S] [SMulCommClass M R S] [SMulCommClass M A S]
    {Q : Ideal S} {d : ℕ}
    (hcard : Nat.card (A ⧸ Q.under A) = Nat.card (R ⧸ Q.under R) ^ d)
    {σ : M} (hσ : IsArithFrobAt R σ Q) :
    IsArithFrobAt A (σ ^ d) Q :=
  hσ.of_card_eq_pow hcard fun _ ↦ by simp

/-- Uniqueness characterization of arithmetic Frobenius endomorphisms over $A$ at an unramified
prime $Q \subseteq S$ of a Noetherian ring $S$ containing all zero divisors: given a reference
Frobenius $\psi_0 : S \toₐ[A] S$ at $Q$, an $A$-algebra endomorphism $\psi$ is an arithmetic
Frobenius at $Q$ if and only if $\psi = \psi_0$. -/
theorem AlgHom.IsArithFrobAt.iff_eq_of_isUnramifiedAt {A S : Type*} [CommRing A] [CommRing S]
    [Algebra A S] {Q : Ideal S} [Q.IsPrime] (hQ : Q.primeCompl ≤ S⁰)
    [Algebra.IsUnramifiedAt A Q] [IsNoetherianRing S]
    {ψ ψ₀ : S →ₐ[A] S} (hψ₀ : ψ₀.IsArithFrobAt Q) :
    ψ.IsArithFrobAt Q ↔ ψ = ψ₀ :=
  ⟨fun hψ ↦ hψ.eq_of_isUnramifiedAt hψ₀ hQ, fun h ↦ h ▸ hψ₀⟩

/-- Faithful-action uniqueness characterization of arithmetic Frobenius elements over $A$ at an
unramified prime $Q \subseteq S$ of a Noetherian ring $S$ containing all zero divisors: given a
reference Frobenius $\tau_0 \in N$ at $Q$, $\tau \in N$ is an arithmetic Frobenius at $Q$ if and
only if $\tau = \tau_0$. -/
theorem IsArithFrobAt.iff_eq_of_isUnramifiedAt {A S N : Type*} [CommRing A] [CommRing S]
    [Algebra A S] [Monoid N] [MulSemiringAction N S] [SMulCommClass N A S] [FaithfulSMul N S]
    {Q : Ideal S} [Q.IsPrime] (hQ : Q.primeCompl ≤ S⁰)
    [Algebra.IsUnramifiedAt A Q] [IsNoetherianRing S]
    {τ τ₀ : N} (hτ₀ : IsArithFrobAt A τ₀ Q) :
    IsArithFrobAt A τ Q ↔ τ = τ₀ :=
  ⟨fun hτ ↦ IsArithFrobAt.eq_of_isUnramifiedAt hQ hτ hτ₀, fun h ↦ h ▸ hτ₀⟩

/-- Restriction of an arithmetic Frobenius along an intertwined intermediate algebra
$R \to T \to S$: if $\varphi : S \to S$ is an arithmetic Frobenius at $Q$ over $R$ and
$\varphi_T : T \to T$ satisfies $\iota_{T, S}(\varphi_T(t)) = \varphi(\iota_{T, S}(t))$ for all
$t \in T$, then $\varphi_T$ is an arithmetic Frobenius at $Q \cap T$ over $R$. -/
theorem AlgHom.IsArithFrobAt.of_intertwine_under {R T S : Type*} [CommRing R] [CommRing T]
    [CommRing S] [Algebra R T] [Algebra T S] [Algebra R S] [IsScalarTower R T S]
    {Q : Ideal S} {φ : S →ₐ[R] S} (hφ : φ.IsArithFrobAt Q)
    {φ_T : T →ₐ[R] T} (hinter : ∀ t : T, algebraMap T S (φ_T t) = φ (algebraMap T S t)) :
    φ_T.IsArithFrobAt (Q.under T) := by
  intro t
  rw [Ideal.mem_under, map_sub, hinter t, map_pow, Ideal.under_under]
  exact hφ (algebraMap T S t)

/-- Descent of an arithmetic Frobenius group element to the fixed-point subalgebra of a normal
subgroup $H \trianglelefteq G$: if $\sigma \in G$ is an arithmetic Frobenius at $Q \subseteq S$ over
$R$, then the coset $\overline{\sigma} \in G / H$ is an arithmetic Frobenius at
$Q \cap S^H$ over $R$. -/
theorem IsArithFrobAt.quotientGroup_mk_fixedPoints_under {R S G : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Group G] [MulSemiringAction G S] [SMulCommClass G R S]
    (H : Subgroup G) [H.Normal] {Q : Ideal S} {σ : G}
    (hσ : IsArithFrobAt R σ Q) :
    IsArithFrobAt R (QuotientGroup.mk σ : G ⧸ H) (Q.under (FixedPoints.subalgebra R S H)) :=
  AlgHom.IsArithFrobAt.of_intertwine_under hσ fun _ ↦ rfl

/-- An $R$-algebra endomorphism $\varphi : S \to S$ is an arithmetic Frobenius at $Q_1 \cap Q_2$
over $R$ if and only if it is an arithmetic Frobenius at both $Q_1$ and $Q_2$, provided $Q_1$ and
$Q_2$ have the same contraction to $R$. -/
theorem AlgHom.isArithFrobAt_inf_iff {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {Q₁ Q₂ : Ideal S} (hunder : Q₁.under R = Q₂.under R) (φ : S →ₐ[R] S) :
    φ.IsArithFrobAt (Q₁ ⊓ Q₂) ↔ φ.IsArithFrobAt Q₁ ∧ φ.IsArithFrobAt Q₂ := by
  have hinf : (Q₁ ⊓ Q₂).under R = Q₁.under R := by
    change (Q₁ ⊓ Q₂).comap (algebraMap R S) = Q₁.under R
    rw [Ideal.comap_inf]
    change Q₁.under R ⊓ Q₂.under R = Q₁.under R
    rw [hunder, inf_idem]
  refine ⟨fun h ↦ ⟨fun x ↦ ?_, fun x ↦ ?_⟩, fun ⟨h₁, h₂⟩ x ↦ ?_⟩
  · have hx := (h x).1
    rwa [hinf] at hx
  · have hx := (h x).2
    rwa [hinf, hunder] at hx
  · refine ⟨?_, ?_⟩
    · rw [hinf]
      exact h₁ x
    · rw [hinf, hunder]
      exact h₂ x

/-- Monoid-action form of `AlgHom.isArithFrobAt_inf_iff`: if $Q_1 \cap R = Q_2 \cap R$, then
$\sigma \in M$ is an arithmetic Frobenius at $Q_1 \cap Q_2$ over $R$ if and only if $\sigma$ is an
arithmetic Frobenius at both $Q_1$ and $Q_2$. -/
theorem isArithFrobAt_inf_iff {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Monoid M] [MulSemiringAction M S] [SMulCommClass M R S]
    {Q₁ Q₂ : Ideal S} (hunder : Q₁.under R = Q₂.under R) (σ : M) :
    IsArithFrobAt R σ (Q₁ ⊓ Q₂) ↔ IsArithFrobAt R σ Q₁ ∧ IsArithFrobAt R σ Q₂ :=
  AlgHom.isArithFrobAt_inf_iff hunder _

end TowerAndIntersection

/-! ### Gaussian Integer Conjugation vs. Identity at Inert and Split Primes -/

namespace GaussianInt

private lemma int_dvd_sub_pow_prime {p : ℕ} [Fact p.Prime] (m : ℤ) :
    (p : ℤ) ∣ m - m ^ p := by
  have hmod : ((m - m ^ p : ℤ) : ZMod p) = 0 := by
    push_cast
    rw [ZMod.pow_card, sub_self]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hmod

/-- Complex conjugation $\tau(u + v i) = u - v i$ on the Gaussian integers $\mathbb{Z}[i]$,
bundled as a $\mathbb{Z}$-algebra endomorphism. -/
def starAlgHom : GaussianInt →ₐ[ℤ] GaussianInt :=
  (starRingEnd GaussianInt).toIntAlgHom

/-- Definitional formula for `GaussianInt.starAlgHom`. -/
theorem starAlgHom_def :
    starAlgHom = (starRingEnd GaussianInt).toIntAlgHom :=
  rfl

/-- Evaluation formula for `GaussianInt.starAlgHom`. -/
@[simp, grind =]
theorem starAlgHom_apply (z : GaussianInt) :
    starAlgHom z = star z :=
  rfl

/-- Complex conjugation $\tau(u + v i) = u - v i$ on $\mathbb{Z}[i]$, bundled as an involutive
$\mathbb{Z}$-algebra automorphism. -/
def starAlgEquiv : GaussianInt ≃ₐ[ℤ] GaussianInt :=
  AlgEquiv.ofAlgHom starAlgHom starAlgHom
    (AlgHom.ext fun z ↦ star_star z) (AlgHom.ext fun z ↦ star_star z)

/-- Definitional formula for `GaussianInt.starAlgEquiv`. -/
theorem starAlgEquiv_def :
    starAlgEquiv = AlgEquiv.ofAlgHom starAlgHom starAlgHom
      (AlgHom.ext fun z ↦ star_star z) (AlgHom.ext fun z ↦ star_star z) :=
  rfl

/-- Evaluation formula for `GaussianInt.starAlgEquiv`. -/
@[simp, grind =]
theorem starAlgEquiv_apply (z : GaussianInt) :
    starAlgEquiv z = star z :=
  rfl

/-- Inverse evaluation formula for `GaussianInt.starAlgEquiv`. -/
@[simp, grind =]
theorem starAlgEquiv_symm_apply (z : GaussianInt) :
    starAlgEquiv.symm z = star z :=
  rfl

/-- The inert prime ideal $Q_3 = (3)\mathbb{Z}[i]$ in $\mathbb{Z}[i]$ above $3 \in \mathbb{Z}$. -/
def idealThree : Ideal GaussianInt :=
  Ideal.span {(3 : GaussianInt)}

/-- Definitional formula for `GaussianInt.idealThree`. -/
theorem idealThree_def :
    idealThree = Ideal.span {(3 : GaussianInt)} :=
  rfl

/-- Membership criterion for `GaussianInt.idealThree`: `z ∈ idealThree` iff `3 ∣ z`. -/
@[simp, grind =]
theorem mem_idealThree_iff {z : GaussianInt} :
    z ∈ idealThree ↔ (3 : GaussianInt) ∣ z :=
  Ideal.mem_span_singleton

/-- The principal ideal $Q_3 = (3)\mathbb{Z}[i]$ is prime in $\mathbb{Z}[i]$. -/
scoped instance instIsPrimeIdealThree : idealThree.IsPrime := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hp : Prime (3 : GaussianInt) :=
    prime_of_nat_prime_of_mod_four_eq_three 3 (by decide)
  rw [idealThree_def, Ideal.span_singleton_prime hp.ne_zero]
  exact hp

/-- The contraction $Q_3 \cap \mathbb{Z}$ of $(3)\mathbb{Z}[i]$ to $\mathbb{Z}$ is
$(3)\mathbb{Z}$. -/
theorem under_int_idealThree :
    idealThree.under ℤ = Ideal.span {((3 : ℕ) : ℤ)} := by
  ext n
  rw [Ideal.mem_under, mem_idealThree_iff, Ideal.mem_span_singleton, eq_intCast]
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨w.re, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨k, by rw [hk]; push_cast; rfl⟩⟩
  have hre := congrArg Zsqrtd.re hw
  simpa using hre

/-- Complex conjugation on $\mathbb{Z}[i]$ is an arithmetic Frobenius at $Q_3 = (3)\mathbb{Z}[i]$
over $\mathbb{Z}$. -/
theorem isArithFrobAt_starAlgHom_idealThree :
    starAlgHom.IsArithFrobAt idealThree := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hcard : Nat.card (ℤ ⧸ idealThree.under ℤ) = 3 := by
    rw [under_int_idealThree, Int.card_ideal_quot]
  intro z
  rw [hcard, starAlgHom_apply, mem_idealThree_iff]
  rcases z with ⟨u, v⟩
  have hu : 3 ∣ u - u ^ 3 := int_dvd_sub_pow_prime (p := 3) u
  have hv : 3 ∣ v ^ 3 - v := by simpa [neg_sub] using (int_dvd_sub_pow_prime (p := 3) v).neg_right
  obtain ⟨a, ha⟩ := hu
  obtain ⟨b, hb⟩ := hv
  refine ⟨⟨a + u * v ^ 2, b - u ^ 2 * v⟩, ?_⟩
  ext
  · simp only [pow_succ, pow_zero, one_mul, Zsqrtd.star_mk, Zsqrtd.re_sub, Zsqrtd.re_mul,
      Zsqrtd.im_mul, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat]
    linear_combination ha
  · simp only [pow_succ, pow_zero, one_mul, Zsqrtd.star_mk, Zsqrtd.im_sub, Zsqrtd.re_mul,
      Zsqrtd.im_mul, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat]
    linear_combination hb

/-- Automorphism-action form of `GaussianInt.isArithFrobAt_starAlgHom_idealThree`:
`starAlgEquiv` is an arithmetic Frobenius element of $\mathrm{Aut}_{\mathbb{Z}}(\mathbb{Z}[i])$ at
$Q_3 = (3)\mathbb{Z}[i]$ over $\mathbb{Z}$. -/
theorem isArithFrobAt_starAlgEquiv_idealThree :
    IsArithFrobAt ℤ starAlgEquiv idealThree :=
  isArithFrobAt_starAlgHom_idealThree

/-- The identity $\mathbb{Z}$-algebra endomorphism on $\mathbb{Z}[i]$ is not an arithmetic
Frobenius at the inert prime ideal $Q_3 = (3)\mathbb{Z}[i]$. -/
theorem not_isArithFrobAt_id_idealThree :
    ¬ (AlgHom.id ℤ GaussianInt).IsArithFrobAt idealThree := by
  intro hid
  have hcard : Nat.card (ℤ ⧸ idealThree.under ℤ) = 3 := by
    rw [under_int_idealThree, Int.card_ideal_quot]
  have hi := hid ⟨0, 1⟩
  rw [AlgHom.id_apply, hcard, mem_idealThree_iff] at hi
  obtain ⟨w, hw⟩ := hi
  have him := congrArg Zsqrtd.im hw
  simp only [pow_succ, pow_zero, one_mul, Zsqrtd.im_sub, Zsqrtd.re_mul, Zsqrtd.im_mul,
    Zsqrtd.re_ofNat, Zsqrtd.im_ofNat] at him
  omega

/-- The split prime ideal $Q_5 = (2 + i)\mathbb{Z}[i]$ in $\mathbb{Z}[i]$ above
$5 \in \mathbb{Z}$. -/
def idealTwoAddI : Ideal GaussianInt :=
  Ideal.span {(⟨2, 1⟩ : GaussianInt)}

/-- Definitional formula for `GaussianInt.idealTwoAddI`. -/
theorem idealTwoAddI_def :
    idealTwoAddI = Ideal.span {(⟨2, 1⟩ : GaussianInt)} :=
  rfl

/-- Membership criterion for `GaussianInt.idealTwoAddI`: `z ∈ idealTwoAddI` iff `2 + i ∣ z`. -/
@[simp, grind =]
theorem mem_idealTwoAddI_iff {z : GaussianInt} :
    z ∈ idealTwoAddI ↔ (⟨2, 1⟩ : GaussianInt) ∣ z :=
  Ideal.mem_span_singleton

/-- The principal ideal $Q_5 = (2 + i)\mathbb{Z}[i]$ is prime in $\mathbb{Z}[i]$. -/
scoped instance instIsPrimeIdealTwoAddI : idealTwoAddI.IsPrime := by
  have hne : (⟨2, 1⟩ : GaussianInt) ≠ 0 := by decide
  have hirr : Irreducible (⟨2, 1⟩ : GaussianInt) := by
    refine ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
    · have h1 := (Zsqrtd.norm_eq_one_iff' (d := -1) (by omega) ⟨2, 1⟩).mpr hu
      revert h1
      decide
    · have hnorm : a.norm * b.norm = 5 := by
        calc a.norm * b.norm = (a * b).norm := (Zsqrtd.norm_mul a b).symm
          _ = (⟨2, 1⟩ : GaussianInt).norm := by rw [← hab]
          _ = 5 := rfl
      have ha0 : 0 ≤ a.norm := norm_nonneg a
      have hb0 : 0 ≤ b.norm := norm_nonneg b
      have hb1_ge : 1 ≤ b.norm := by
        by_contra hb_le
        have hb_z : b.norm = 0 := by omega
        rw [hb_z, mul_zero] at hnorm
        omega
      have ha5 : a.norm ≤ 5 := by
        have hle : a.norm * 1 ≤ a.norm * b.norm := mul_le_mul_of_nonneg_left hb1_ge ha0
        omega
      have hcases : a.norm = 1 ∨ b.norm = 1 := by
        interval_cases ha : a.norm <;> omega
      rcases hcases with ha1 | hb1
      · exact Or.inl ((Zsqrtd.norm_eq_one_iff' (d := -1) (by omega) a).mp ha1)
      · exact Or.inr ((Zsqrtd.norm_eq_one_iff' (d := -1) (by omega) b).mp hb1)
  have hp : Prime (⟨2, 1⟩ : GaussianInt) := irreducible_iff_prime.mp hirr
  rw [idealTwoAddI_def, Ideal.span_singleton_prime hne]
  exact hp

/-- The contraction $Q_5 \cap \mathbb{Z}$ of $(2 + i)\mathbb{Z}[i]$ to $\mathbb{Z}$ is
$(5)\mathbb{Z}$. -/
theorem under_int_idealTwoAddI :
    idealTwoAddI.under ℤ = Ideal.span {((5 : ℕ) : ℤ)} := by
  ext n
  rw [Ideal.mem_under, mem_idealTwoAddI_iff, Ideal.mem_span_singleton, eq_intCast]
  refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · have hnorm := congrArg Zsqrtd.norm hw
    rw [Zsqrtd.norm_intCast, Zsqrtd.norm_mul] at hnorm
    have h21 : (⟨2, 1⟩ : GaussianInt).norm = 5 := rfl
    rw [h21] at hnorm
    have hdvd : (5 : ℤ) ∣ n * n := ⟨w.norm, hnorm⟩
    have hp5 : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    exact hp5.dvd_or_dvd hdvd |>.elim id id
  · refine ⟨⟨2 * k, -k⟩, ?_⟩
    ext
    · simp only [Zsqrtd.re_intCast, Zsqrtd.re_mul]
      omega
    · simp only [Zsqrtd.im_intCast, Zsqrtd.im_mul]
      omega

/-- At the split prime ideal $Q_5 = (2 + i)\mathbb{Z}[i]$ above $5$, the identity
$\mathbb{Z}$-algebra endomorphism on $\mathbb{Z}[i]$ is an arithmetic Frobenius over
$\mathbb{Z}$. -/
theorem isArithFrobAt_id_idealTwoAddI :
    (AlgHom.id ℤ GaussianInt).IsArithFrobAt idealTwoAddI := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hcard : Nat.card (ℤ ⧸ idealTwoAddI.under ℤ) = 5 := by
    rw [under_int_idealTwoAddI, Int.card_ideal_quot]
  intro z
  rw [AlgHom.id_apply, hcard]
  rcases z with ⟨u, v⟩
  have hz : (⟨u, v⟩ : GaussianInt) - ((u - 2 * v : ℤ) : GaussianInt) ∈ idealTwoAddI := by
    rw [mem_idealTwoAddI_iff]
    refine ⟨⟨v, 0⟩, ?_⟩
    ext <;> simp
  have hqmk : Ideal.Quotient.mk idealTwoAddI ⟨u, v⟩ =
      Ideal.Quotient.mk idealTwoAddI ((u - 2 * v : ℤ) : GaussianInt) :=
    Ideal.Quotient.eq.mpr hz
  rw [← Ideal.Quotient.eq, map_pow, hqmk, ← map_pow]
  rw [Ideal.Quotient.eq]
  have hm : 5 ∣ (u - 2 * v) - (u - 2 * v) ^ 5 := int_dvd_sub_pow_prime (p := 5) (u - 2 * v)
  have hmemZ : (u - 2 * v) - (u - 2 * v) ^ 5 ∈ idealTwoAddI.under ℤ := by
    rw [under_int_idealTwoAddI, Ideal.mem_span_singleton]
    exact hm
  simpa [Ideal.mem_under] using hmemZ

/-- Complex conjugation on $\mathbb{Z}[i]$ is not an arithmetic Frobenius at the split prime ideal
$Q_5 = (2 + i)\mathbb{Z}[i]$ over $\mathbb{Z}$. -/
theorem not_isArithFrobAt_starAlgHom_idealTwoAddI :
    ¬ starAlgHom.IsArithFrobAt idealTwoAddI := by
  intro hstar
  have hcard : Nat.card (ℤ ⧸ idealTwoAddI.under ℤ) = 5 := by
    rw [under_int_idealTwoAddI, Int.card_ideal_quot]
  have hi := hstar ⟨0, 1⟩
  rw [starAlgHom_apply, hcard, mem_idealTwoAddI_iff] at hi
  obtain ⟨w, hw⟩ := hi
  have hnorm := congrArg Zsqrtd.norm hw
  have h4 : (star (⟨0, 1⟩ : GaussianInt) - (⟨0, 1⟩ : GaussianInt) ^ 5).norm = 4 := by decide
  have hw5 : ((⟨2, 1⟩ : GaussianInt) * w).norm = 5 * w.norm := by
    rw [Zsqrtd.norm_mul]
    rfl
  rw [h4, hw5] at hnorm
  omega

/-- Automorphism-action form of `GaussianInt.not_isArithFrobAt_starAlgHom_idealTwoAddI`:
`starAlgEquiv` is not an arithmetic Frobenius element at $Q_5 = (2 + i)\mathbb{Z}[i]$ over
$\mathbb{Z}$. -/
theorem not_isArithFrobAt_starAlgEquiv_idealTwoAddI :
    ¬ IsArithFrobAt ℤ starAlgEquiv idealTwoAddI :=
  not_isArithFrobAt_starAlgHom_idealTwoAddI

end GaussianInt
