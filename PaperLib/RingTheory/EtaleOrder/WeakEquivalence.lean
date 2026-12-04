module

public import TauCeti.RingTheory.IntegralOrder.LeftOrder

import PaperLib.RingTheory.EtaleOrder.Basic

/-!
# Weak Equivalence, Invertibility, and Local Unit-Multiplier Equivalence

For $S$-submodules $I, J \subseteq A$ over commutative semirings $S$ and $A$ with $A$ an
$S$-algebra, this module develops Dade–Taussky–Zassenhaus and Marseglia weak equivalence,
invertibility over the ambient base and over the intrinsic multiplicator order, unit-multiplier
equivalence, and local coincidence over a local multiplicator order:

1. **Weak equivalence, invertibility, and unit-multiplier equivalence**: the residual quotient
   predicates `Submodule.IsWeaklyEquivalent` ($1_A \in (I / J)(J / I)$),
   `Submodule.IsInvertibleInMultiplicator` ($1_A \in I \cdot ((I / I) / I)$),
   `Submodule.IsInvertibleFractionalIdeal` ($1_A \in I \cdot (1 / I)$), and global homothety
   `Submodule.IsUnitMulEquivalent` ($I = (S \cdot u) \cdot J$ for $u \in A^\times$).
2. **Algebraic properties and the weak equivalence class monoid**: equality of self-quotients
   $I / I = J / J$, left multiplicator orders `I.leftOrder = J.leftOrder`, additive multiplier
   rings over commutative rings, exact evaluation $(I / J) \cdot J = I$, congruence under submodule
   multiplication, the quotient commutative monoid `Submodule.WeakEquivClass`, characterizations of
   invertible elements and units in `Submodule.WeakEquivClass`, and nontrivial separation witnesses.
3. **Unit-multiplier equivalence, multiplicator unit criterion, and local coincidence**: canonical
   $S$-linear homothety equivalences `Submodule.mulUnitLinearEquiv` and
   `Submodule.mulUnitLinearEquivOfEq`, the multiplicator unit criterion in `I.leftOrder`
   (`Submodule.isUnitMulEquivalent_iff_exists_mul_isUnit_leftOrder`), and equivalence of weak
   equivalence with unit-multiplier equivalence whenever `I.leftOrder` is a local semiring
   (`Submodule.isWeaklyEquivalent_iff_isUnitMulEquivalent_of_isLocalRing`).

## Main declarations

- `Submodule.IsWeaklyEquivalent`, `Submodule.IsInvertibleInMultiplicator`,
  `Submodule.IsInvertibleFractionalIdeal`, `Submodule.IsUnitMulEquivalent`: weak equivalence,
  multiplicator-order invertibility, fractional-ideal invertibility, and unit-multiplier
  equivalence of $S$-submodules.
- `Submodule.IsWeaklyEquivalent.leftOrder_eq`, `Submodule.IsWeaklyEquivalent.multiplierRing_eq`,
  `Submodule.IsWeaklyEquivalent.div_mul_eq`: invariance of left orders and multiplier rings and
  exact quotient evaluation under weak equivalence.
- `Submodule.WeakEquivClass`, `Submodule.instCommMonoidWeakEquivClass`,
  `Submodule.isUnit_weakEquivClass_mk_iff`: the commutative monoid $\mathcal{W}(S, A)$ of weak
  equivalence classes and characterization of its unit group.
- `Submodule.mulUnitLinearEquiv`, `Submodule.mulUnitLinearEquivOfEq`,
  `Submodule.isUnitMulEquivalent_iff_exists_mul_isUnit_leftOrder`: $S$-linear homothety
  isomorphisms and the multiplicator unit criterion in `I.leftOrder`.
- `Submodule.isWeaklyEquivalent_iff_isUnitMulEquivalent_of_isLocalRing`,
  `Submodule.IsWeaklyEquivalent.nonempty_linearEquiv_of_isLocalRing`: local coincidence of weak
  equivalence and unit-multiplier equivalence when `I.leftOrder` is local.

## Source correspondence

- `sec:weak_equivalence_and_local_isomorphism`: module overview of weak equivalence, invertibility,
  the weak equivalence class monoid, unit-multiplier equivalence, and local coincidence.
- `def:weak_equivalence_and_invertibility`: `Submodule.IsWeaklyEquivalent`,
  `Submodule.isWeaklyEquivalent_def`, `Submodule.isWeaklyEquivalent_iff`,
  `Submodule.IsInvertibleInMultiplicator`, `Submodule.isInvertibleInMultiplicator_def`,
  `Submodule.isInvertibleInMultiplicator_iff`, `Submodule.IsInvertibleFractionalIdeal`,
  `Submodule.isInvertibleFractionalIdeal_def`, `Submodule.isInvertibleFractionalIdeal_iff`,
  `Submodule.IsUnitMulEquivalent`, `Submodule.isUnitMulEquivalent_def`,
  `Submodule.isUnitMulEquivalent_iff`.
- `rem:weak_equivalence_local_meaning`: contextual remark distinguishing fractional-ideal
  invertibility, multiplicator-order invertibility, weak equivalence, and global homothety
  (`Submodule.IsWeaklyEquivalent`, `Submodule.IsInvertibleInMultiplicator`,
  `Submodule.IsInvertibleFractionalIdeal`, `Submodule.IsUnitMulEquivalent`).
- `thm:weak_equivalence_properties_and_monoid`: `Submodule.isWeaklyEquivalent_iff_div_mul_eq`,
  `Submodule.IsWeaklyEquivalent.div_self_eq`, `Submodule.IsWeaklyEquivalent.leftOrder_eq`,
  `Submodule.IsWeaklyEquivalent.multiplierRing_eq`, `Submodule.IsWeaklyEquivalent.div_mul_eq`,
  `Submodule.IsWeaklyEquivalent.refl`, `Submodule.IsWeaklyEquivalent.symm`,
  `Submodule.IsWeaklyEquivalent.trans`, `Submodule.IsWeaklyEquivalent.mul`,
  `Submodule.weakEquivSetoid`, `Submodule.weakEquivSetoid_r`, `Submodule.WeakEquivClass`,
  `Submodule.WeakEquivClass_def`, `Submodule.WeakEquivClass.mk`, `Submodule.WeakEquivClass.mk_def`,
  `Submodule.WeakEquivClass.mk_eq_mk_iff`, `Submodule.instCommMonoidWeakEquivClass`,
  `Submodule.WeakEquivClass.mk_one`, `Submodule.WeakEquivClass.mk_mul`,
  `Submodule.isInvertibleInMultiplicator_iff_isWeaklyEquivalent_div_self`,
  `Submodule.isInvertibleInMultiplicator_iff_mul_div_eq`,
  `Submodule.isInvertibleInMultiplicator_one`,
  `Submodule.isInvertibleFractionalIdeal_iff_isWeaklyEquivalent_one`,
  `Submodule.isInvertibleFractionalIdeal_iff_mul_one_div_eq_one`,
  `Submodule.isInvertibleFractionalIdeal_one`, `Submodule.weakEquivClass_mk_eq_one_iff`,
  `Submodule.isUnit_weakEquivClass_mk_iff`,
  `Submodule.isWeaklyEquivalent_span_singleton_two_rat_one`,
  `Submodule.not_isWeaklyEquivalent_one_bot`, `Submodule.not_isInvertibleInMultiplicator_bot`,
  `Submodule.not_isInvertibleFractionalIdeal_bot`.
- `thm:unit_mul_equivalence_and_local_weak_equiv`:
  `Submodule.span_singleton_unit_inv_mul_span_singleton_unit_mul`,
  `Submodule.IsUnitMulEquivalent.refl`, `Submodule.IsUnitMulEquivalent.symm`,
  `Submodule.IsUnitMulEquivalent.trans`, `Submodule.unit_mem_div_span_singleton_mul`,
  `Submodule.unit_mem_div_of_eq_span_singleton_mul`,
  `Submodule.unit_inv_mem_div_span_singleton_mul`,
  `Submodule.unit_inv_mem_div_of_eq_span_singleton_mul`,
  `Submodule.IsUnitMulEquivalent.isWeaklyEquivalent`, `Submodule.mulUnitLinearEquiv`,
  `Submodule.mulUnitLinearEquiv_def`, `Submodule.coe_mulUnitLinearEquiv_apply`,
  `Submodule.coe_mulUnitLinearEquiv_symm_apply`, `Submodule.mulUnitLinearEquivOfEq`,
  `Submodule.mulUnitLinearEquivOfEq_def`, `Submodule.coe_mulUnitLinearEquivOfEq_apply`,
  `Submodule.coe_mulUnitLinearEquivOfEq_symm_apply`,
  `Submodule.IsUnitMulEquivalent.nonempty_linearEquiv`,
  `Submodule.isUnitMulEquivalent_span_singleton_two_rat_one`,
  `Submodule.not_isUnitMulEquivalent_one_bot`, `Submodule.mem_leftOrder_of_mem_div_mul_mem_div`,
  `Submodule.isUnit_of_mul_isUnit_leftOrder`,
  `Submodule.eq_span_singleton_mul_of_mul_isUnit_leftOrder`,
  `Submodule.isUnitMulEquivalent_of_mul_isUnit_leftOrder`,
  `Submodule.isUnitMulEquivalent_iff_exists_mul_isUnit_leftOrder`,
  `Submodule.isWeaklyEquivalent_iff_isUnitMulEquivalent_of_isLocalRing`,
  `Submodule.IsWeaklyEquivalent.nonempty_linearEquiv_of_isLocalRing`.
-/

@[expose] public section

namespace Submodule

section DefinitionsAndWeakEquivalence

variable {S A : Type*} [CommSemiring S] [CommSemiring A] [Algebra S A]

/-- Two $S$-submodules $I, J \subseteq A$ of a commutative $S$-algebra $A$ are weakly equivalent,
written $I \sim_{\mathrm{w}} J$, if $1_A \in (I / J) \cdot (J / I)$. -/
def IsWeaklyEquivalent (I J : Submodule S A) : Prop :=
  (1 : A) ∈ (I / J) * (J / I)

/-- Definitional equality for `Submodule.IsWeaklyEquivalent`. -/
lemma isWeaklyEquivalent_def (I J : Submodule S A) :
    IsWeaklyEquivalent I J = ((1 : A) ∈ (I / J) * (J / I)) := rfl

/-- Unfolding characterization of `Submodule.IsWeaklyEquivalent`. -/
@[simp, grind =]
lemma isWeaklyEquivalent_iff (I J : Submodule S A) :
    IsWeaklyEquivalent I J ↔ (1 : A) ∈ (I / J) * (J / I) := Iff.rfl

/-- An $S$-submodule $I \subseteq A$ is invertible in its multiplicator order `I.leftOrder` if
$1_A \in I \cdot ((I / I) / I)$. -/
def IsInvertibleInMultiplicator (I : Submodule S A) : Prop :=
  (1 : A) ∈ I * ((I / I) / I)

/-- Definitional equality for `Submodule.IsInvertibleInMultiplicator`. -/
lemma isInvertibleInMultiplicator_def (I : Submodule S A) :
    IsInvertibleInMultiplicator I = ((1 : A) ∈ I * ((I / I) / I)) := rfl

/-- Unfolding characterization of `Submodule.IsInvertibleInMultiplicator`. -/
@[simp, grind =]
lemma isInvertibleInMultiplicator_iff (I : Submodule S A) :
    IsInvertibleInMultiplicator I ↔ (1 : A) ∈ I * ((I / I) / I) := Iff.rfl

/-- An $S$-submodule $I \subseteq A$ is an invertible fractional $S$-ideal if
$1_A \in I \cdot (1 / I)$. -/
def IsInvertibleFractionalIdeal (I : Submodule S A) : Prop :=
  (1 : A) ∈ I * (1 / I)

/-- Definitional equality for `Submodule.IsInvertibleFractionalIdeal`. -/
lemma isInvertibleFractionalIdeal_def (I : Submodule S A) :
    IsInvertibleFractionalIdeal I = ((1 : A) ∈ I * (1 / I)) := rfl

/-- Unfolding characterization of `Submodule.IsInvertibleFractionalIdeal`. -/
@[simp, grind =]
lemma isInvertibleFractionalIdeal_iff (I : Submodule S A) :
    IsInvertibleFractionalIdeal I ↔ (1 : A) ∈ I * (1 / I) := Iff.rfl

/-- Two $S$-submodules $I, J \subseteq A$ are unit-multiplier equivalent if there exists a unit
$u \in A^\times$ such that $I = (S \cdot u) \cdot J$, where $S \cdot u = \mathrm{span}_S(\{u\})$. -/
def IsUnitMulEquivalent (I J : Submodule S A) : Prop :=
  ∃ u : Aˣ, I = span S {(u : A)} * J

/-- Definitional equality for `Submodule.IsUnitMulEquivalent`. -/
lemma isUnitMulEquivalent_def (I J : Submodule S A) :
    IsUnitMulEquivalent I J = (∃ u : Aˣ, I = span S {(u : A)} * J) := rfl

/-- Unfolding characterization of `Submodule.IsUnitMulEquivalent`. -/
@[simp, grind =]
lemma isUnitMulEquivalent_iff (I J : Submodule S A) :
    IsUnitMulEquivalent I J ↔ ∃ u : Aˣ, I = span S {(u : A)} * J := Iff.rfl

/-- Two $S$-submodules $I, J \subseteq A$ are weakly equivalent if and only if
$(I / J) \cdot (J / I) = I / I$. -/
theorem isWeaklyEquivalent_iff_div_mul_eq (I J : Submodule S A) :
    IsWeaklyEquivalent I J ↔ (I / J) * (J / I) = I / I := by
  constructor
  · intro h
    apply le_antisymm (div_mul_div_le I J I)
    have h1 : (1 : Submodule S A) ≤ (I / J) * (J / I) := one_le.mpr h
    calc
      I / I = (I / I) * 1 := (mul_one _).symm
      _ ≤ (I / I) * ((I / J) * (J / I)) := _root_.mul_le_mul_right h1 _
      _ = ((I / I) * (I / J)) * (J / I) := (mul_assoc _ _ _).symm
      _ ≤ (I / J) * (J / I) := _root_.mul_le_mul_left (div_mul_div_le I I J) _
  · intro h
    rw [isWeaklyEquivalent_iff, h]
    exact one_mem_div_self I

/-- Weakly equivalent $S$-submodules $I \sim_{\mathrm{w}} J$ satisfy $I / I = J / J$. -/
theorem IsWeaklyEquivalent.div_self_eq {I J : Submodule S A} (h : IsWeaklyEquivalent I J) :
    I / I = J / J := by
  have hIJ : (I / J) * (J / I) = I / I := (isWeaklyEquivalent_iff_div_mul_eq I J).mp h
  have hJI : (J / I) * (I / J) = J / J := by
    apply (isWeaklyEquivalent_iff_div_mul_eq J I).mp
    rw [isWeaklyEquivalent_iff, mul_comm]
    exact h
  rw [← hIJ, mul_comm, hJI]

/-- Weakly equivalent $S$-submodules $I \sim_{\mathrm{w}} J$ have equal multiplicator orders
`I.leftOrder = J.leftOrder`. -/
theorem IsWeaklyEquivalent.leftOrder_eq {I J : Submodule S A} (h : IsWeaklyEquivalent I J) :
    I.leftOrder = J.leftOrder :=
  Subalgebra.toSubmodule_injective
    (by rw [toSubmodule_leftOrder, toSubmodule_leftOrder, h.div_self_eq])

/-- Whenever $I \sim_{\mathrm{w}} J$, the residual quotient satisfies $(I / J) \cdot J = I$. -/
theorem IsWeaklyEquivalent.div_mul_eq {I J : Submodule S A} (h : IsWeaklyEquivalent I J) :
    (I / J) * J = I := by
  apply le_antisymm (div_mul_le I J)
  have hIJ := (isWeaklyEquivalent_iff_div_mul_eq I J).mp h
  calc
    I = (I / I) * I := (div_self_mul_eq I).symm
    _ = ((I / J) * (J / I)) * I := by rw [hIJ]
    _ = (I / J) * ((J / I) * I) := mul_assoc _ _ _
    _ ≤ (I / J) * J := _root_.mul_le_mul_right (div_mul_le J I) _

/-- Reflexivity of weak equivalence: $I \sim_{\mathrm{w}} I$. -/
@[refl]
theorem IsWeaklyEquivalent.refl (I : Submodule S A) : IsWeaklyEquivalent I I := by
  rw [isWeaklyEquivalent_iff_div_mul_eq]
  exact div_self_mul_self I

/-- Symmetry of weak equivalence: if $I \sim_{\mathrm{w}} J$, then $J \sim_{\mathrm{w}} I$. -/
@[symm]
theorem IsWeaklyEquivalent.symm {I J : Submodule S A} (h : IsWeaklyEquivalent I J) :
    IsWeaklyEquivalent J I := by
  rw [isWeaklyEquivalent_iff, mul_comm]
  exact h

/-- Transitivity of weak equivalence: if $I \sim_{\mathrm{w}} J$ and $J \sim_{\mathrm{w}} K$, then
$I \sim_{\mathrm{w}} K$. -/
@[trans]
theorem IsWeaklyEquivalent.trans {I J K : Submodule S A}
    (hIJ : IsWeaklyEquivalent I J) (hJK : IsWeaklyEquivalent J K) :
    IsWeaklyEquivalent I K := by
  rw [isWeaklyEquivalent_iff]
  have h1 : (1 : A) = 1 * 1 := (mul_one 1).symm
  rw [h1]
  have hmem := Submodule.mul_mem_mul hIJ hJK
  have hle : ((I / J) * (J / I)) * ((J / K) * (K / J)) ≤ (I / K) * (K / I) := by
    calc
      ((I / J) * (J / I)) * ((J / K) * (K / J))
        = ((I / J) * (J / K)) * ((K / J) * (J / I)) := by
          simp only [mul_assoc, mul_comm (J / I), mul_left_comm (J / K)]
      _ ≤ (I / K) * (K / I) :=
        _root_.mul_le_mul' (div_mul_div_le I J K) (div_mul_div_le K J I)
  exact hle hmem

/-- Weak equivalence is a congruence with respect to submodule multiplication: if
$I_1 \sim_{\mathrm{w}} I_2$ and $J_1 \sim_{\mathrm{w}} J_2$, then
$I_1 \cdot J_1 \sim_{\mathrm{w}} I_2 \cdot J_2$. -/
theorem IsWeaklyEquivalent.mul {I₁ I₂ J₁ J₂ : Submodule S A}
    (hI : IsWeaklyEquivalent I₁ I₂) (hJ : IsWeaklyEquivalent J₁ J₂) :
    IsWeaklyEquivalent (I₁ * J₁) (I₂ * J₂) := by
  rw [isWeaklyEquivalent_iff]
  have h1 : (1 : A) = 1 * 1 := (mul_one 1).symm
  rw [h1]
  have hmem := Submodule.mul_mem_mul hI hJ
  have hle : ((I₁ / I₂) * (I₂ / I₁)) * ((J₁ / J₂) * (J₂ / J₁)) ≤
      ((I₁ * J₁) / (I₂ * J₂)) * ((I₂ * J₂) / (I₁ * J₁)) := by
    calc
      ((I₁ / I₂) * (I₂ / I₁)) * ((J₁ / J₂) * (J₂ / J₁))
        = ((I₁ / I₂) * (J₁ / J₂)) * ((I₂ / I₁) * (J₂ / J₁)) := by
          simp only [mul_assoc, mul_left_comm (I₂ / I₁)]
      _ ≤ ((I₁ * J₁) / (I₂ * J₂)) * ((I₂ * J₂) / (I₁ * J₁)) :=
        _root_.mul_le_mul'
          (div_mul_div_le_mul_div_mul I₁ I₂ J₁ J₂)
          (div_mul_div_le_mul_div_mul I₂ I₁ J₂ J₁)
  exact hle hmem

variable (S A) in
/-- The setoid of $S$-submodules of $A$ under weak equivalence $\sim_{\mathrm{w}}$. -/
def weakEquivSetoid : Setoid (Submodule S A) where
  r := IsWeaklyEquivalent
  iseqv := ⟨IsWeaklyEquivalent.refl, IsWeaklyEquivalent.symm, IsWeaklyEquivalent.trans⟩

/-- The underlying relation of `Submodule.weakEquivSetoid` is `Submodule.IsWeaklyEquivalent`. -/
@[simp, grind =]
lemma weakEquivSetoid_r (I J : Submodule S A) :
    (weakEquivSetoid S A).r I J ↔ IsWeaklyEquivalent I J := Iff.rfl

variable (S A) in
/-- The quotient $\mathcal{W}(S, A)$ of $S$-submodules of $A$ modulo weak equivalence. -/
def WeakEquivClass : Type _ := _root_.Quotient (weakEquivSetoid S A)

variable (S A) in
/-- Definitional equality for `Submodule.WeakEquivClass`. -/
lemma WeakEquivClass_def : WeakEquivClass S A = _root_.Quotient (weakEquivSetoid S A) := rfl

/-- Canonical quotient projection sending an $S$-submodule $I \subseteq A$ to its weak equivalence
class $[I] \in \mathcal{W}(S, A)$. -/
def WeakEquivClass.mk (I : Submodule S A) : WeakEquivClass S A :=
  _root_.Quotient.mk (weakEquivSetoid S A) I

/-- Definitional equality for `Submodule.WeakEquivClass.mk`. -/
lemma WeakEquivClass.mk_def (I : Submodule S A) :
    WeakEquivClass.mk I = _root_.Quotient.mk (weakEquivSetoid S A) I := rfl

/-- Two weak equivalence classes $[I]$ and $[J]$ are equal in $\mathcal{W}(S, A)$ if and only if
$I \sim_{\mathrm{w}} J$. -/
@[simp, grind =]
lemma WeakEquivClass.mk_eq_mk_iff {I J : Submodule S A} :
    WeakEquivClass.mk I = WeakEquivClass.mk J ↔ IsWeaklyEquivalent I J :=
  _root_.Quotient.eq

/-- Submodule multiplication descends to a commutative monoid structure on
`Submodule.WeakEquivClass S A` with identity $[1]$. -/
instance instCommMonoidWeakEquivClass : CommMonoid (WeakEquivClass S A) where
  mul := _root_.Quotient.map₂ (· * ·) fun _ _ hI _ _ hJ ↦ hI.mul hJ
  one := WeakEquivClass.mk 1
  mul_assoc a b c := _root_.Quotient.inductionOn₃ a b c fun I J K ↦
    _root_.Quotient.sound (by dsimp only; rw [mul_assoc])
  one_mul a := _root_.Quotient.inductionOn a fun I ↦
    _root_.Quotient.sound (by dsimp only; rw [one_mul])
  mul_one a := _root_.Quotient.inductionOn a fun I ↦
    _root_.Quotient.sound (by dsimp only; rw [mul_one])
  mul_comm a b := _root_.Quotient.inductionOn₂ a b fun I J ↦
    _root_.Quotient.sound (by dsimp only; rw [mul_comm])

/-- The weak equivalence class of the unit submodule $1$ is the multiplicative identity $1$. -/
@[simp, grind =]
lemma WeakEquivClass.mk_one : WeakEquivClass.mk (1 : Submodule S A) = 1 := rfl

/-- Multiplication in `Submodule.WeakEquivClass` lifts submodule multiplication:
$[I] \cdot [J] = [I \cdot J]$. -/
@[simp, grind =]
lemma WeakEquivClass.mk_mul (I J : Submodule S A) :
    WeakEquivClass.mk I * WeakEquivClass.mk J = WeakEquivClass.mk (I * J) := rfl

/-- An $S$-submodule $I \subseteq A$ is invertible in its multiplicator order if and only if
$I \sim_{\mathrm{w}} I / I$. -/
theorem isInvertibleInMultiplicator_iff_isWeaklyEquivalent_div_self (I : Submodule S A) :
    IsInvertibleInMultiplicator I ↔ IsWeaklyEquivalent I (I / I) := by
  rw [isInvertibleInMultiplicator_iff, isWeaklyEquivalent_iff, div_div_self]

/-- An $S$-submodule $I \subseteq A$ is invertible in its multiplicator order if and only if
$I \cdot ((I / I) / I) = I / I$. -/
theorem isInvertibleInMultiplicator_iff_mul_div_eq (I : Submodule S A) :
    IsInvertibleInMultiplicator I ↔ I * ((I / I) / I) = I / I := by
  rw [isInvertibleInMultiplicator_iff_isWeaklyEquivalent_div_self,
    isWeaklyEquivalent_iff_div_mul_eq, div_div_self]

/-- The unit $S$-submodule $1 \subseteq A$ is invertible in its multiplicator order. -/
lemma isInvertibleInMultiplicator_one : IsInvertibleInMultiplicator (1 : Submodule S A) := by
  rw [isInvertibleInMultiplicator_iff_isWeaklyEquivalent_div_self, Submodule.div_one]

/-- An $S$-submodule $I \subseteq A$ is an invertible fractional $S$-ideal if and only if
$I \sim_{\mathrm{w}} 1$. -/
theorem isInvertibleFractionalIdeal_iff_isWeaklyEquivalent_one (I : Submodule S A) :
    IsInvertibleFractionalIdeal I ↔ IsWeaklyEquivalent I 1 := by
  rw [isInvertibleFractionalIdeal_iff, isWeaklyEquivalent_iff, Submodule.div_one]

/-- An $S$-submodule $I \subseteq A$ is an invertible fractional $S$-ideal if and only if
$I \cdot (1 / I) = 1$. -/
theorem isInvertibleFractionalIdeal_iff_mul_one_div_eq_one (I : Submodule S A) :
    IsInvertibleFractionalIdeal I ↔ I * (1 / I) = 1 :=
  ⟨fun h ↦ le_antisymm (mul_div_le 1 I) (one_le.mpr h),
    fun h ↦ by rw [isInvertibleFractionalIdeal_iff, h]; exact mem_one.mpr ⟨1, map_one _⟩⟩

/-- The unit $S$-submodule $1 \subseteq A$ is an invertible fractional $S$-ideal. -/
lemma isInvertibleFractionalIdeal_one : IsInvertibleFractionalIdeal (1 : Submodule S A) := by
  rw [isInvertibleFractionalIdeal_iff_isWeaklyEquivalent_one]

/-- The weak equivalence class $[I] \in \mathcal{W}(S, A)$ equals $1 = [1]$ if and only if $I$ is
an invertible fractional $S$-ideal. -/
theorem weakEquivClass_mk_eq_one_iff (I : Submodule S A) :
    WeakEquivClass.mk I = 1 ↔ IsInvertibleFractionalIdeal I := by
  rw [← WeakEquivClass.mk_one, WeakEquivClass.mk_eq_mk_iff,
    isInvertibleFractionalIdeal_iff_isWeaklyEquivalent_one]

/-- A weak equivalence class $[I] \in \mathcal{W}(S, A)$ belongs to the unit group
$\mathcal{W}(S, A)^\times$ if and only if $I$ is an invertible fractional $S$-ideal. -/
theorem isUnit_weakEquivClass_mk_iff (I : Submodule S A) :
    IsUnit (WeakEquivClass.mk I) ↔ IsInvertibleFractionalIdeal I := by
  constructor
  · rintro ⟨⟨u, v, huv, _⟩, rfl⟩
    induction v using _root_.Quotient.inductionOn with | h J =>
    have hIJ : IsWeaklyEquivalent (I * J) 1 := _root_.Quotient.exact huv
    rw [← isInvertibleFractionalIdeal_iff_isWeaklyEquivalent_one] at hIJ
    rw [isInvertibleFractionalIdeal_iff] at hIJ ⊢
    have hle : (I * J) * (1 / (I * J)) ≤ I * (1 / I) := by
      rw [mul_assoc]
      apply _root_.mul_le_mul_right
      rw [le_div_iff_mul_le, mul_comm J, mul_assoc, mul_comm J I]
      exact div_mul_le 1 (I * J)
    exact hle hIJ
  · intro hI
    rw [← weakEquivClass_mk_eq_one_iff] at hI
    rw [hI]
    exact isUnit_one

/-- In any nontrivial commutative $S$-algebra $A$, the unit submodule $1$ and the zero submodule
$\bot$ are not weakly equivalent. -/
lemma not_isWeaklyEquivalent_one_bot [Nontrivial A] :
    ¬ IsWeaklyEquivalent (1 : Submodule S A) (⊥ : Submodule S A) := by
  intro h
  have hbot : (⊥ : Submodule S A) / 1 = ⊥ := Submodule.div_one ⊥
  rw [isWeaklyEquivalent_iff, hbot, mul_bot, mem_bot] at h
  exact one_ne_zero h

/-- In any nontrivial commutative $S$-algebra $A$, the zero submodule $\bot$ is not invertible in
its multiplicator order. -/
lemma not_isInvertibleInMultiplicator_bot [Nontrivial A] :
    ¬ IsInvertibleInMultiplicator (⊥ : Submodule S A) := by
  rw [isInvertibleInMultiplicator_iff, bot_mul, mem_bot]
  exact one_ne_zero

/-- In any nontrivial commutative $S$-algebra $A$, the zero submodule $\bot$ is not an invertible
fractional $S$-ideal. -/
lemma not_isInvertibleFractionalIdeal_bot [Nontrivial A] :
    ¬ IsInvertibleFractionalIdeal (⊥ : Submodule S A) := by
  rw [isInvertibleFractionalIdeal_iff, bot_mul, mem_bot]
  exact one_ne_zero

end DefinitionsAndWeakEquivalence

section MultiplierRing

variable {S A : Type*} [CommRing S] [CommRing A] [Algebra S A]

/-- Over commutative rings $S$ and $A$, weakly equivalent $S$-submodules $I \sim_{\mathrm{w}} J$
have identical additive multiplier rings. -/
theorem IsWeaklyEquivalent.multiplierRing_eq {I J : Submodule S A} (h : IsWeaklyEquivalent I J) :
    I.toAddSubgroup.multiplierRing = J.toAddSubgroup.multiplierRing := by
  rw [← toSubring_leftOrder, ← toSubring_leftOrder, h.leftOrder_eq]

end MultiplierRing

/-- Over $\mathbb{Z}$ inside $\mathbb{Q}$, the fractional $\mathbb{Z}$-ideal
$\mathbb{Z} \cdot 2 \ne 1$ is weakly equivalent to $1$. -/
lemma isWeaklyEquivalent_span_singleton_two_rat_one :
    IsWeaklyEquivalent (span ℤ ({(2 : ℚ)} : Set ℚ)) (1 : Submodule ℤ ℚ) := by
  rw [isWeaklyEquivalent_iff, Submodule.div_one]
  have h1 : (2 : ℚ) ∈ span ℤ ({(2 : ℚ)} : Set ℚ) := subset_span (Set.mem_singleton (2 : ℚ))
  have h2 : (1 / 2 : ℚ) ∈ (1 : Submodule ℤ ℚ) / span ℤ ({(2 : ℚ)} : Set ℚ) := by
    rw [mem_div_iff_forall_mul_mem]
    intro y hy
    rcases mem_span_singleton.mp hy with ⟨n, rfl⟩
    exact mem_one.mpr ⟨n, by rw [zsmul_eq_mul, eq_intCast]; ring⟩
  have hmem := Submodule.mul_mem_mul h1 h2
  norm_num at hmem
  exact hmem

section UnitMulEquivalenceAndLocalWeakEquiv

variable {S A : Type*} [CommSemiring S] [CommSemiring A] [Algebra S A]

/-- Scaling an $S$-submodule $J \subseteq A$ by $S \cdot u$ for $u \in A^\times$ cancels upon
scaling by $S \cdot u^{-1}$. -/
@[simp, grind =]
lemma span_singleton_unit_inv_mul_span_singleton_unit_mul (u : Aˣ) (J : Submodule S A) :
    span S {(↑u⁻¹ : A)} * (span S {(u : A)} * J) = J := by
  rw [← mul_assoc]
  have h1 : span S {(↑u⁻¹ : A)} * span S {(u : A)} = 1 := by
    rw [span_mul_span, Set.singleton_mul_singleton, Units.inv_mul, ← one_eq_span]
  rw [h1, one_mul]

/-- Reflexivity of unit-multiplier equivalence. -/
@[refl]
lemma IsUnitMulEquivalent.refl (I : Submodule S A) : IsUnitMulEquivalent I I :=
  ⟨1, by rw [Units.val_one, ← one_eq_span, one_mul]⟩

/-- Symmetry of unit-multiplier equivalence. -/
@[symm]
lemma IsUnitMulEquivalent.symm {I J : Submodule S A} (h : IsUnitMulEquivalent I J) :
    IsUnitMulEquivalent J I := by
  rcases h with ⟨u, rfl⟩
  exact ⟨u⁻¹, (span_singleton_unit_inv_mul_span_singleton_unit_mul u J).symm⟩

/-- Transitivity of unit-multiplier equivalence. -/
@[trans]
lemma IsUnitMulEquivalent.trans {I J K : Submodule S A}
    (hIJ : IsUnitMulEquivalent I J) (hJK : IsUnitMulEquivalent J K) :
    IsUnitMulEquivalent I K := by
  rcases hIJ with ⟨u, rfl⟩
  rcases hJK with ⟨v, rfl⟩
  refine ⟨u * v, ?_⟩
  rw [← mul_assoc, span_mul_span, Set.singleton_mul_singleton, Units.val_mul]

/-- Every unit $u \in A^\times$ lies in the submodule quotient $((S \cdot u) \cdot J) / J$. -/
theorem unit_mem_div_span_singleton_mul (u : Aˣ) (J : Submodule S A) :
    (u : A) ∈ (span S {(u : A)} * J) / J := by
  rw [mem_div_iff_forall_mul_mem]
  intro y hy
  exact Submodule.mul_mem_mul (subset_span (Set.mem_singleton (u : A))) hy

/-- Whenever $I = (S \cdot u) \cdot J$ for $u \in A^\times$, one has $u \in I / J$. -/
theorem unit_mem_div_of_eq_span_singleton_mul (u : Aˣ) {I J : Submodule S A}
    (h : I = span S {(u : A)} * J) : (u : A) ∈ I / J :=
  h ▸ unit_mem_div_span_singleton_mul u J

/-- For every unit $u \in A^\times$, its inverse $u^{-1}$ lies in $J / ((S \cdot u) \cdot J)$. -/
theorem unit_inv_mem_div_span_singleton_mul (u : Aˣ) (J : Submodule S A) :
    (↑u⁻¹ : A) ∈ J / (span S {(u : A)} * J) := by
  rw [mem_div_iff_forall_mul_mem]
  intro z hz
  rw [mem_span_singleton_mul] at hz
  rcases hz with ⟨y, hy, rfl⟩
  simpa [← mul_assoc] using hy

/-- Whenever $I = (S \cdot u) \cdot J$ for $u \in A^\times$, one has $u^{-1} \in J / I$. -/
theorem unit_inv_mem_div_of_eq_span_singleton_mul (u : Aˣ) {I J : Submodule S A}
    (h : I = span S {(u : A)} * J) : (↑u⁻¹ : A) ∈ J / I :=
  h ▸ unit_inv_mem_div_span_singleton_mul u J

/-- Unit-multiplier equivalent $S$-submodules are weakly equivalent. -/
theorem IsUnitMulEquivalent.isWeaklyEquivalent {I J : Submodule S A}
    (h : IsUnitMulEquivalent I J) : IsWeaklyEquivalent I J := by
  rcases h with ⟨u, hu⟩
  rw [isWeaklyEquivalent_iff]
  have hmem := Submodule.mul_mem_mul
    (unit_mem_div_of_eq_span_singleton_mul u hu)
    (unit_inv_mem_div_of_eq_span_singleton_mul u hu)
  rwa [Units.mul_inv] at hmem

/-- Canonical $S$-linear isomorphism $J \simeq_S (S \cdot u) \cdot J$ given by multiplication by
$u \in A^\times$, with inverse given by multiplication by $u^{-1}$. -/
def mulUnitLinearEquiv (u : Aˣ) (J : Submodule S A) :
    J ≃ₗ[S] (span S {(u : A)} * J : Submodule S A) where
  toFun y := ⟨(u : A) * y.1, unit_mem_div_span_singleton_mul u J y.1 y.2⟩
  map_add' y₁ y₂ := by ext; exact mul_add (u : A) y₁.1 y₂.1
  map_smul' r y := by ext; exact mul_smul_comm r (u : A) y.1
  invFun z := ⟨(↑u⁻¹ : A) * z.1, unit_inv_mem_div_span_singleton_mul u J z.1 z.2⟩
  left_inv y := by ext; simp [← mul_assoc]
  right_inv z := by ext; simp [← mul_assoc]

/-- Definitional equality for `Submodule.mulUnitLinearEquiv`. -/
lemma mulUnitLinearEquiv_def (u : Aˣ) (J : Submodule S A) :
    mulUnitLinearEquiv u J =
      { toFun := fun y ↦ ⟨(u : A) * y.1, unit_mem_div_span_singleton_mul u J y.1 y.2⟩
        map_add' := fun y₁ y₂ ↦ Subtype.ext (mul_add (u : A) y₁.1 y₂.1)
        map_smul' := fun r y ↦ Subtype.ext (mul_smul_comm r (u : A) y.1)
        invFun := fun z ↦ ⟨(↑u⁻¹ : A) * z.1, unit_inv_mem_div_span_singleton_mul u J z.1 z.2⟩
        left_inv := fun y ↦ by ext; simp [← mul_assoc]
        right_inv := fun z ↦ by ext; simp [← mul_assoc] } := rfl

/-- Forward evaluation of `Submodule.mulUnitLinearEquiv` in $A$ acts by multiplication by $u$. -/
@[simp, grind =]
lemma coe_mulUnitLinearEquiv_apply (u : Aˣ) (J : Submodule S A) (y : J) :
    ((mulUnitLinearEquiv u J y : (span S {(u : A)} * J : Submodule S A)) : A) =
      (u : A) * (y : A) := rfl

/-- Inverse evaluation of `Submodule.mulUnitLinearEquiv` in $A$ acts by multiplication by
$u^{-1}$. -/
@[simp, grind =]
lemma coe_mulUnitLinearEquiv_symm_apply (u : Aˣ) (J : Submodule S A)
    (z : (span S {(u : A)} * J : Submodule S A)) :
    ((mulUnitLinearEquiv u J).symm z : A) = (↑u⁻¹ : A) * (z : A) := rfl

/-- Canonical $S$-linear isomorphism $J \simeq_S I$ given by multiplication by $u \in A^\times$
whenever $I = (S \cdot u) \cdot J$. -/
def mulUnitLinearEquivOfEq (u : Aˣ) {I J : Submodule S A}
    (h : I = span S {(u : A)} * J) : J ≃ₗ[S] I where
  toFun y := ⟨(u : A) * y.1, unit_mem_div_of_eq_span_singleton_mul u h y.1 y.2⟩
  map_add' y₁ y₂ := by ext; exact mul_add (u : A) y₁.1 y₂.1
  map_smul' r y := by ext; exact mul_smul_comm r (u : A) y.1
  invFun z := ⟨(↑u⁻¹ : A) * z.1, unit_inv_mem_div_of_eq_span_singleton_mul u h z.1 z.2⟩
  left_inv y := by ext; simp [← mul_assoc]
  right_inv z := by ext; simp [← mul_assoc]

/-- Definitional equality for `Submodule.mulUnitLinearEquivOfEq`. -/
lemma mulUnitLinearEquivOfEq_def (u : Aˣ) {I J : Submodule S A}
    (h : I = span S {(u : A)} * J) :
    mulUnitLinearEquivOfEq u h =
      { toFun := fun y ↦ ⟨(u : A) * y.1, unit_mem_div_of_eq_span_singleton_mul u h y.1 y.2⟩
        map_add' := fun y₁ y₂ ↦ Subtype.ext (mul_add (u : A) y₁.1 y₂.1)
        map_smul' := fun r y ↦ Subtype.ext (mul_smul_comm r (u : A) y.1)
        invFun := fun z ↦ ⟨(↑u⁻¹ : A) * z.1, unit_inv_mem_div_of_eq_span_singleton_mul u h z.1 z.2⟩
        left_inv := fun y ↦ by ext; simp [← mul_assoc]
        right_inv := fun z ↦ by ext; simp [← mul_assoc] } := rfl

/-- Forward evaluation of `Submodule.mulUnitLinearEquivOfEq` in $A$ acts by multiplication by
$u$. -/
@[simp, grind =]
lemma coe_mulUnitLinearEquivOfEq_apply (u : Aˣ) {I J : Submodule S A}
    (h : I = span S {(u : A)} * J) (y : J) :
    ((mulUnitLinearEquivOfEq u h y : I) : A) = (u : A) * (y : A) := rfl

/-- Inverse evaluation of `Submodule.mulUnitLinearEquivOfEq` in $A$ acts by multiplication by
$u^{-1}$. -/
@[simp, grind =]
lemma coe_mulUnitLinearEquivOfEq_symm_apply (u : Aˣ) {I J : Submodule S A}
    (h : I = span S {(u : A)} * J) (z : I) :
    ((mulUnitLinearEquivOfEq u h).symm z : A) = (↑u⁻¹ : A) * (z : A) := rfl

/-- Unit-multiplier equivalent $S$-submodules $I$ and $J$ are $S$-linearly isomorphic. -/
theorem IsUnitMulEquivalent.nonempty_linearEquiv {I J : Submodule S A}
    (h : IsUnitMulEquivalent I J) : Nonempty (I ≃ₗ[S] J) := by
  rcases h with ⟨u, hu⟩
  exact ⟨(mulUnitLinearEquivOfEq u hu).symm⟩

/-- In any nontrivial commutative $S$-algebra $A$, $1$ and $\bot$ are not unit-multiplier
equivalent. -/
lemma not_isUnitMulEquivalent_one_bot [Nontrivial A] :
    ¬ IsUnitMulEquivalent (1 : Submodule S A) (⊥ : Submodule S A) :=
  fun h ↦ not_isWeaklyEquivalent_one_bot h.isWeaklyEquivalent

/-- If $x \in I / J$ and $y \in J / I$, then their product $x y$ belongs to the multiplicator
order `I.leftOrder`. -/
lemma mem_leftOrder_of_mem_div_mul_mem_div {I J : Submodule S A} {x y : A}
    (hx : x ∈ I / J) (hy : y ∈ J / I) : x * y ∈ I.leftOrder := by
  have hmem : x * y ∈ I / I := div_mul_div_le I J I (Submodule.mul_mem_mul hx hy)
  rwa [← toSubmodule_leftOrder] at hmem

private lemma exists_mul_eq_one_of_mul_isUnit_leftOrder {I J : Submodule S A} {x y : A}
    (hx : x ∈ I / J) (hy : y ∈ J / I)
    (hunit : IsUnit (⟨x * y, mem_leftOrder_of_mem_div_mul_mem_div hx hy⟩ : I.leftOrder)) :
    ∃ w ∈ I.leftOrder, (x * y) * w = 1 := by
  rcases hunit with ⟨u, hu⟩
  refine ⟨(↑u⁻¹ : I.leftOrder), (↑u⁻¹ : I.leftOrder).2, ?_⟩
  have hval : ((u : I.leftOrder) : A) * (↑u⁻¹ : I.leftOrder) = 1 :=
    congr_arg Subtype.val u.mul_inv
  have huv : ((u : I.leftOrder) : A) = x * y := congr_arg Subtype.val hu
  rwa [huv] at hval

/-- If $x \in I / J$ and $y \in J / I$ satisfy $x y \in \mathcal{O}_\ell(I)^\times$, then $x$ is
a unit in $A$. -/
theorem isUnit_of_mul_isUnit_leftOrder {I J : Submodule S A} {x y : A}
    (hx : x ∈ I / J) (hy : y ∈ J / I)
    (hunit : IsUnit (⟨x * y, mem_leftOrder_of_mem_div_mul_mem_div hx hy⟩ : I.leftOrder)) :
    IsUnit x := by
  obtain ⟨w, _, hxyw⟩ := exists_mul_eq_one_of_mul_isUnit_leftOrder hx hy hunit
  refine ⟨⟨x, y * w, ?_, ?_⟩, rfl⟩
  · rw [← mul_assoc, hxyw]
  · rw [mul_comm (y * w) x, ← mul_assoc, hxyw]

/-- If $x \in I / J$ and $y \in J / I$ satisfy $x y \in \mathcal{O}_\ell(I)^\times$, then
$I = (S \cdot x) \cdot J$. -/
theorem eq_span_singleton_mul_of_mul_isUnit_leftOrder {I J : Submodule S A} {x y : A}
    (hx : x ∈ I / J) (hy : y ∈ J / I)
    (hunit : IsUnit (⟨x * y, mem_leftOrder_of_mem_div_mul_mem_div hx hy⟩ : I.leftOrder)) :
    I = span S {x} * J := by
  obtain ⟨w, hw, hxyw⟩ := exists_mul_eq_one_of_mul_isUnit_leftOrder hx hy hunit
  apply le_antisymm
  · intro z hz
    rw [mem_span_singleton_mul]
    refine ⟨y * (w * z), hy (w * z) (mem_leftOrder_iff.mp hw z hz), ?_⟩
    calc
      x * (y * (w * z)) = ((x * y) * w) * z := by simp only [mul_assoc]
      _ = z := by rw [hxyw, one_mul]
  · rw [← le_div_iff_mul_le, span_singleton_le_iff_mem]
    exact hx

/-- If $x \in I / J$ and $y \in J / I$ satisfy $x y \in \mathcal{O}_\ell(I)^\times$, then $I$ and
$J$ are unit-multiplier equivalent. -/
theorem isUnitMulEquivalent_of_mul_isUnit_leftOrder {I J : Submodule S A} {x y : A}
    (hx : x ∈ I / J) (hy : y ∈ J / I)
    (hunit : IsUnit (⟨x * y, mem_leftOrder_of_mem_div_mul_mem_div hx hy⟩ : I.leftOrder)) :
    IsUnitMulEquivalent I J := by
  rcases isUnit_of_mul_isUnit_leftOrder hx hy hunit with ⟨u, rfl⟩
  exact ⟨u, eq_span_singleton_mul_of_mul_isUnit_leftOrder hx hy hunit⟩

/-- Two $S$-submodules $I, J \subseteq A$ are unit-multiplier equivalent if and only if there
exist $x \in I / J$ and $y \in J / I$ whose product $x y$ is a unit in `I.leftOrder`. -/
theorem isUnitMulEquivalent_iff_exists_mul_isUnit_leftOrder (I J : Submodule S A) :
    IsUnitMulEquivalent I J ↔
      ∃ (x : A) (hx : x ∈ I / J) (y : A) (hy : y ∈ J / I),
        IsUnit (⟨x * y, mem_leftOrder_of_mem_div_mul_mem_div hx hy⟩ : I.leftOrder) := by
  constructor
  · rintro ⟨u, rfl⟩
    have hu := unit_mem_div_span_singleton_mul u J
    have huinv := unit_inv_mem_div_span_singleton_mul u J
    refine ⟨(u : A), hu, (↑u⁻¹ : A), huinv, ?_⟩
    have heq : (⟨(u : A) * (↑u⁻¹ : A), mem_leftOrder_of_mem_div_mul_mem_div hu huinv⟩ :
        (span S {(u : A)} * J).leftOrder) = 1 := by
      ext
      exact u.mul_inv
    rw [heq]
    exact isUnit_one
  · rintro ⟨x, hx, y, hy, hunit⟩
    exact isUnitMulEquivalent_of_mul_isUnit_leftOrder hx hy hunit

/-- Whenever the multiplicator order `I.leftOrder` is a local semiring, weak equivalence
$I \sim_{\mathrm{w}} J$ coincides with unit-multiplier equivalence of $I$ and $J$. -/
theorem isWeaklyEquivalent_iff_isUnitMulEquivalent_of_isLocalRing
    (I J : Submodule S A) [IsLocalRing I.leftOrder] :
    IsWeaklyEquivalent I J ↔ IsUnitMulEquivalent I J := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.isWeaklyEquivalent⟩
  rw [isWeaklyEquivalent_iff] at h
  have hsum : ∀ z ∈ (I / J) * (J / I),
      ∃ (n : ℕ) (x y : Fin n → A),
        (∀ i, x i ∈ I / J) ∧ (∀ i, y i ∈ J / I) ∧ z = ∑ i : Fin n, x i * y i := by
    intro z hz
    refine Submodule.mul_induction_on hz (fun a ha b hb ↦ ?_) (fun a b ha hb ↦ ?_)
    · refine ⟨1, fun _ ↦ a, fun _ ↦ b, fun _ ↦ ha, fun _ ↦ hb, ?_⟩
      simp
    · rcases ha with ⟨n₁, x₁, y₁, hx₁, hy₁, rfl⟩
      rcases hb with ⟨n₂, x₂, y₂, hx₂, hy₂, rfl⟩
      refine ⟨n₁ + n₂, Fin.append x₁ x₂, Fin.append y₁ y₂, ?_, ?_, ?_⟩
      · intro i
        refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
        · simpa [Fin.append_left] using hx₁ i₁
        · simpa [Fin.append_right] using hx₂ i₂
      · intro i
        refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
        · simpa [Fin.append_left] using hy₁ i₁
        · simpa [Fin.append_right] using hy₂ i₂
      · rw [Fin.sum_univ_add]
        simp [Fin.append_left, Fin.append_right]
  rcases hsum 1 h with ⟨n, x, y, hx, hy, h1⟩
  let f : Fin n → I.leftOrder := fun i ↦
    ⟨x i * y i, mem_leftOrder_of_mem_div_mul_mem_div (hx i) (hy i)⟩
  have hfsum : ∑ i ∈ Finset.univ, f i = 1 := by
    ext
    simp [f, ← h1]
  have hu1 : IsUnit (∑ i ∈ Finset.univ, f i) := by
    rw [hfsum]
    exact isUnit_one
  rcases IsLocalRing.exists_of_isUnit_sum hu1 with ⟨i, _, hi⟩
  exact isUnitMulEquivalent_of_mul_isUnit_leftOrder (hx i) (hy i) hi

/-- Whenever the multiplicator order `I.leftOrder` is a local semiring, weakly equivalent
$S$-submodules $I \sim_{\mathrm{w}} J$ are $S$-linearly isomorphic. -/
theorem IsWeaklyEquivalent.nonempty_linearEquiv_of_isLocalRing
    {I J : Submodule S A} [IsLocalRing I.leftOrder] (h : IsWeaklyEquivalent I J) :
    Nonempty (I ≃ₗ[S] J) :=
  ((isWeaklyEquivalent_iff_isUnitMulEquivalent_of_isLocalRing I J).mp h).nonempty_linearEquiv

end UnitMulEquivalenceAndLocalWeakEquiv

/-- Over $\mathbb{Z}$ inside $\mathbb{Q}$, the distinct $\mathbb{Z}$-submodules
$\mathbb{Z} \cdot 2 \ne 1$ are unit-multiplier equivalent via $2 \in \mathbb{Q}^\times$. -/
lemma isUnitMulEquivalent_span_singleton_two_rat_one :
    IsUnitMulEquivalent (span ℤ ({(2 : ℚ)} : Set ℚ)) (1 : Submodule ℤ ℚ) :=
  ⟨Units.mk0 2 (by norm_num), by rw [Units.val_mk0, mul_one]⟩

end Submodule
