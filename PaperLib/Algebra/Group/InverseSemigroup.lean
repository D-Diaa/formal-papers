module

public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.Algebra.Order.Quantale
public import Mathlib.Algebra.Star.Basic
public import Mathlib.Order.CompleteBooleanAlgebra

/-!
# Inverse Semigroups, Stably Gelfand Quantale Partial Units, and Abstract Pseudogroups

This module formalizes semigroup inverses, inverse semigroups and the Vagner–Preston uniqueness of
inverses, the commuting semilattice of idempotents, compatibility of elements and subsets,
involutive and stably Gelfand quantales together with the inverse semigroup of relative partial
units $\mathcal{I}_b(Q)$, and abstract pseudogroups (complete infinitely distributive inverse
semigroups) together with their induced monoid structure and locale (`Order.Frame`) of idempotents.

## Main declarations

- `IsSemigroupInverse`, `InverseSemigroup`, `InverseSemigroup.idempotents`,
  `InverseSemigroup.mem_idempotents_iff_isIdempotentElem`: semigroup inverses, inverse semigroups,
  and their set of idempotents bridged to `IsIdempotentElem`.
- `InverseSemigroup.isSemigroupInverse_iff_eq_star`,
  `InverseSemigroup.existsUnique_isSemigroupInverse`: Vagner–Preston uniqueness of semigroup
  inverses in an inverse semigroup.
- `InverseSemigroup.AreCompatible`, `InverseSemigroup.IsCompatibleSet`: compatibility of elements
  and subsets in an inverse semigroup, preserved by left and right multiplication and involution.
- `IsInvolutiveQuantale`, `IsStablyGelfandQuantale`, `Quantale.twoSidedDownsegment`,
  `Quantale.partialUnitsRel`, `Quantale.partialUnits`,
  `InverseSemigroup.inverseSemigroupPartialUnitsRel`,
  `InverseSemigroup.instInverseSemigroupPartialUnits`: involutive and stably Gelfand quantale
  mixins and the inverse semigroup of partial units.
- `Pseudogroup`, `Pseudogroup.instMonoid`, `Pseudogroup.instCompleteLatticeIdempotents`,
  `Pseudogroup.instFrameIdempotents`: abstract pseudogroups, their multiplicative identity
  $1_P = \bigvee E(P)$, and the frame of idempotents $E(P) = {\downarrow 1_P}$.
-/

@[expose] public section

section InvolutiveQuantales

/-- An *involutive quantale* is a quantale equipped with an anti-multiplicative involution
distributing over arbitrary suprema. -/
class IsInvolutiveQuantale (Q : Type*) [Semigroup Q] [CompleteLattice Q] [StarMul Q] : Prop
    extends IsQuantale Q where
  /-- Involution distributes over arbitrary suprema. -/
  protected star_sSup_distrib (s : Set Q) : star (sSup s) = ⨆ a ∈ s, star a

/-- A *stably Gelfand quantale* is an involutive quantale satisfying $a \le a a^* a$ for all
$a \in Q$. -/
class IsStablyGelfandQuantale (Q : Type*) [Semigroup Q] [CompleteLattice Q] [StarMul Q] : Prop
    extends IsInvolutiveQuantale Q where
  /-- Every element satisfies the Gelfand inequality $a \le a a^* a$. -/
  protected le_mul_star_mul_self (a : Q) : a ≤ a * star a * a

namespace Quantale

/-- Two-sided elements $\mathrm{T}({\downarrow b}) = \{e \le b \mid e b \le e \land b e \le e\}$
of the principal downsegment below $b$. -/
def twoSidedDownsegment {Q : Type*} [Mul Q] [LE Q] (b : Q) : Set Q :=
  {e : Q | e ≤ b ∧ e * b ≤ e ∧ b * e ≤ e}

/-- Definitional formula for `Quantale.twoSidedDownsegment b`. -/
lemma twoSidedDownsegment_def {Q : Type*} [Mul Q] [LE Q] (b : Q) :
    twoSidedDownsegment b = {e : Q | e ≤ b ∧ e * b ≤ e ∧ b * e ≤ e} := rfl

/-- Membership characterization for `Quantale.twoSidedDownsegment b`. -/
@[simp, grind =] lemma mem_twoSidedDownsegment_iff {Q : Type*} [Mul Q] [LE Q] {b e : Q} :
    e ∈ twoSidedDownsegment b ↔ e ≤ b ∧ e * b ≤ e ∧ b * e ≤ e := Iff.rfl

/-- Relative partial units $\mathcal{I}_b(Q) =
\{a \in Q \mid a a^* \le b \land a^* a \le b \land a b \le a \land b a \le a\}$. -/
def partialUnitsRel {Q : Type*} [Mul Q] [Star Q] [LE Q] (b : Q) : Set Q :=
  {a : Q | a * star a ≤ b ∧ star a * a ≤ b ∧ a * b ≤ a ∧ b * a ≤ a}

/-- Definitional formula for `Quantale.partialUnitsRel b`. -/
lemma partialUnitsRel_def {Q : Type*} [Mul Q] [Star Q] [LE Q] (b : Q) :
    partialUnitsRel b = {a : Q | a * star a ≤ b ∧ star a * a ≤ b ∧ a * b ≤ a ∧ b * a ≤ a} := rfl

/-- Membership characterization for `Quantale.partialUnitsRel b`. -/
@[simp, grind =] lemma mem_partialUnitsRel_iff {Q : Type*} [Mul Q] [Star Q] [LE Q] {b a : Q} :
    a ∈ partialUnitsRel b ↔ a * star a ≤ b ∧ star a * a ≤ b ∧ a * b ≤ a ∧ b * a ≤ a := Iff.rfl

/-- Partial units $\mathcal{I}(U) = \mathcal{I}_1(U)$ of a unital involutive structure $U$. -/
def partialUnits (U : Type*) [Mul U] [One U] [Star U] [LE U] : Set U :=
  partialUnitsRel (1 : U)

/-- Definitional formula for `Quantale.partialUnits U` as `Quantale.partialUnitsRel 1`. -/
lemma partialUnits_def (U : Type*) [Mul U] [One U] [Star U] [LE U] :
    partialUnits U = partialUnitsRel (1 : U) := rfl

/-- Membership characterization for `Quantale.partialUnits U` in a preordered monoid with star. -/
@[simp, grind =] lemma mem_partialUnits_iff {U : Type*} [Monoid U] [Star U] [Preorder U] {a : U} :
    a ∈ partialUnits U ↔ a * star a ≤ 1 ∧ star a * a ≤ 1 := by
  simp only [partialUnits, mem_partialUnitsRel_iff, mul_one, one_mul, le_refl, and_true]

section Involutive

variable {Q : Type*} [Semigroup Q] [CompleteLattice Q] [StarMul Q] [IsInvolutiveQuantale Q]

/-- Involution distributes over arbitrary suprema in an involutive quantale. -/
theorem star_sSup_distrib (s : Set Q) : star (sSup s) = ⨆ a ∈ s, star a :=
  IsInvolutiveQuantale.star_sSup_distrib s

/-- Involution in an involutive quantale is monotone. -/
theorem star_mono : Monotone (star : Q → Q) := by
  intro a b hab
  have h := star_sSup_distrib ({a, b} : Set Q)
  rw [sSup_pair, sup_of_le_right hab, iSup_pair] at h
  exact le_sup_left.trans_eq h.symm

/-- Relative partial units $\mathcal{I}_b(Q)$ are closed under multiplication. -/
theorem mul_mem_partialUnitsRel {b a c : Q}
    (ha : a ∈ partialUnitsRel b) (hc : c ∈ partialUnitsRel b) :
    a * c ∈ partialUnitsRel b := by
  rcases ha with ⟨ha1, ha2, ha3, ha4⟩; rcases hc with ⟨hc1, hc2, hc3, hc4⟩
  refine ⟨?_, ?_, (mul_assoc a c b).trans_le (mul_le_mul' le_rfl hc3),
    (mul_assoc b a c).symm.trans_le (mul_le_mul' ha4 le_rfl)⟩
  · calc (a * c) * star (a * c) = a * (c * star c) * star a := by simp only [star_mul, mul_assoc]
      _ ≤ (a * b) * star a := mul_le_mul' (mul_le_mul' le_rfl hc1) le_rfl
      _ ≤ a * star a := mul_le_mul' ha3 le_rfl
      _ ≤ b := ha1
  · calc star (a * c) * (a * c) = star c * ((star a * a) * c) := by simp only [star_mul, mul_assoc]
      _ ≤ star c * (b * c) := mul_le_mul' le_rfl (mul_le_mul' ha2 le_rfl)
      _ ≤ star c * c := mul_le_mul' le_rfl hc4
      _ ≤ b := hc2

/-- For $b^* = b$, relative partial units $\mathcal{I}_b(Q)$ are closed under involution. -/
theorem star_mem_partialUnitsRel {b a : Q} (hb : star b = b)
    (ha : a ∈ partialUnitsRel b) : star a ∈ partialUnitsRel b := by
  rcases ha with ⟨ha1, ha2, ha3, ha4⟩
  refine ⟨by simpa only [star_star] using ha2, by simpa only [star_star] using ha1,
    by rw [← hb, ← star_mul]; exact star_mono ha4,
    by rw [← hb, ← star_mul]; exact star_mono ha3⟩

end Involutive

section StablyGelfand

variable {Q : Type*} [Semigroup Q] [CompleteLattice Q] [StarMul Q] [IsStablyGelfandQuantale Q]

/-- Every element of a stably Gelfand quantale satisfies $a \le a a^* a$. -/
theorem le_mul_star_mul_self (a : Q) : a ≤ a * star a * a :=
  IsStablyGelfandQuantale.le_mul_star_mul_self a

/-- Every relative partial unit $a \in \mathcal{I}_b(Q)$ satisfies $a a^* a = a$. -/
theorem mul_star_mul_self_of_mem_partialUnitsRel {b a : Q}
    (ha : a ∈ partialUnitsRel b) : a * star a * a = a :=
  le_antisymm ((mul_le_mul' ha.1 le_rfl).trans ha.2.2.2) (le_mul_star_mul_self a)

private lemma star_mem_twoSidedDownsegment {b e : Q} (hb : star b = b)
    (he : e ∈ twoSidedDownsegment b) : star e ∈ twoSidedDownsegment b :=
  ⟨(star_mono he.1).trans_eq hb,
    by rw [← hb, ← star_mul]; exact star_mono he.2.2,
    by rw [← hb, ← star_mul]; exact star_mono he.2.1⟩

private lemma inf_mem_twoSidedDownsegment {b e f : Q}
    (he : e ∈ twoSidedDownsegment b) (hf : f ∈ twoSidedDownsegment b) :
    e ⊓ f ∈ twoSidedDownsegment b :=
  ⟨inf_le_left.trans he.1,
    le_inf ((mul_le_mul' inf_le_left le_rfl).trans he.2.1)
      ((mul_le_mul' inf_le_right le_rfl).trans hf.2.1),
    le_inf ((mul_le_mul' le_rfl inf_le_left).trans he.2.2)
      ((mul_le_mul' le_rfl inf_le_right).trans hf.2.2)⟩

/-- On $\mathrm{T}({\downarrow b})$ for $b^* = b$, multiplication coincides with binary meet. -/
theorem mul_eq_inf_of_mem_twoSidedDownsegment {b e f : Q} (hb : star b = b)
    (he : e ∈ twoSidedDownsegment b) (hf : f ∈ twoSidedDownsegment b) : e * f = e ⊓ f := by
  refine le_antisymm
    (le_inf ((mul_le_mul' le_rfl hf.1).trans he.2.1) ((mul_le_mul' he.1 le_rfl).trans hf.2.2)) ?_
  have hsu : star (e ⊓ f) ≤ b :=
    (star_mem_twoSidedDownsegment hb (inf_mem_twoSidedDownsegment he hf)).1
  calc e ⊓ f ≤ (e ⊓ f) * star (e ⊓ f) * (e ⊓ f) := le_mul_star_mul_self (e ⊓ f)
    _ ≤ (e * b) * f := mul_le_mul' (mul_le_mul' inf_le_left hsu) inf_le_right
    _ ≤ e * f := mul_le_mul' he.2.1 le_rfl

/-- Elements of $\mathrm{T}({\downarrow b})$ commute when $b^* = b$ in a stably Gelfand quantale. -/
theorem mul_comm_of_mem_twoSidedDownsegment {b e f : Q} (hb : star b = b)
    (he : e ∈ twoSidedDownsegment b) (hf : f ∈ twoSidedDownsegment b) : e * f = f * e := by
  rw [mul_eq_inf_of_mem_twoSidedDownsegment hb he hf,
    mul_eq_inf_of_mem_twoSidedDownsegment hb hf he, inf_comm]

/-- Idempotent elements of $\mathcal{I}_b(Q)$ (for $b^* = b$) are precisely the elements of
$\mathrm{T}({\downarrow b})$. -/
theorem mem_partialUnitsRel_and_idempotent_iff_mem_twoSidedDownsegment {b e : Q}
    (hb : star b = b) :
    (e ∈ partialUnitsRel b ∧ e * e = e) ↔ e ∈ twoSidedDownsegment b := by
  refine ⟨fun ⟨he, hidem⟩ ↦ ⟨?_, he.2.2.1, he.2.2.2⟩, fun he ↦ ?_⟩
  · have hse : star e = star e * e * star e := by
      simpa only [star_mul, star_star, mul_assoc] using
        congrArg star (mul_star_mul_self_of_mem_partialUnitsRel he).symm
    have hle : star e ≤ e * star e := by
      calc star e = star e * (e * e) * star e := by rw [hidem, ← hse]
        _ = (star e * e) * (e * star e) := by simp only [mul_assoc]
        _ ≤ b * (e * star e) := mul_le_mul' he.2.1 le_rfl
        _ = (b * e) * star e := (mul_assoc b e (star e)).symm
        _ ≤ e * star e := mul_le_mul' he.2.2.2 le_rfl
    calc e = star (star e) := (star_star e).symm
      _ ≤ star (e * star e) := star_mono hle
      _ = e * star e := by rw [star_mul, star_star]
      _ ≤ b := he.1
  · have hse : star e ≤ b := (star_mem_twoSidedDownsegment hb he).1
    refine ⟨⟨(mul_le_mul' le_rfl hse).trans (he.2.1.trans he.1),
      (mul_le_mul' hse le_rfl).trans (he.2.2.trans he.1), he.2.1, he.2.2⟩, ?_⟩
    rw [mul_eq_inf_of_mem_twoSidedDownsegment hb he he, inf_idem]

end StablyGelfand

end Quantale

end InvolutiveQuantales

section InverseSemigroups

/-- Elements $s, t \in S$ are *semigroup inverses* if $s t s = s$ and $t s t = t$. -/
def IsSemigroupInverse {S : Type*} [Semigroup S] (s t : S) : Prop :=
  s * t * s = s ∧ t * s * t = t

/-- Definitional characterization of `IsSemigroupInverse s t`. -/
@[simp, grind =] lemma isSemigroupInverse_iff {S : Type*} [Semigroup S] {s t : S} :
    IsSemigroupInverse s t ↔ s * t * s = s ∧ t * s * t = t := Iff.rfl

namespace IsSemigroupInverse

variable {S : Type*} [Semigroup S] {s t : S}

/-- Symmetry of the semigroup inverse relation. -/
lemma symm (h : IsSemigroupInverse s t) : IsSemigroupInverse t s := ⟨h.2, h.1⟩

/-- If `s` and `t` are semigroup inverses, then `s * t` is idempotent. -/
lemma mul_right_idempotent (h : IsSemigroupInverse s t) : (s * t) * (s * t) = s * t := by
  rw [← mul_assoc, h.1]

/-- If `s` and `t` are semigroup inverses, then `t * s` is idempotent. -/
lemma mul_left_idempotent (h : IsSemigroupInverse s t) : (t * s) * (t * s) = t * s := by
  rw [← mul_assoc, h.2]

end IsSemigroupInverse

/-- An *inverse semigroup* is a semigroup with involutive anti-automorphism satisfying
$s s^* s = s$ and commutativity of idempotents. -/
class InverseSemigroup (S : Type*) extends Semigroup S, StarMul S where
  /-- Every element $s \in S$ satisfies $s s^* s = s$. -/
  mul_star_mul_self : ∀ s : S, s * star s * s = s
  /-- Any two idempotents $e, f \in S$ commute. -/
  comm_of_idempotent : ∀ {e f : S}, e * e = e → f * f = f → e * f = f * e

namespace InverseSemigroup

/-- The set $E(S) = \{e \in S \mid e^2 = e\}$ of idempotents of a semigroup $S$. -/
def idempotents (S : Type*) [Semigroup S] : Set S := {e : S | e * e = e}

/-- Definitional formula for `InverseSemigroup.idempotents S`. -/
lemma idempotents_def (S : Type*) [Semigroup S] : idempotents S = {e : S | e * e = e} := rfl

/-- Membership characterization for `InverseSemigroup.idempotents S`. -/
@[simp, grind =] lemma mem_idempotents_iff {S : Type*} [Semigroup S] {e : S} :
    e ∈ idempotents S ↔ e * e = e := Iff.rfl

/-- An element $e \in S$ belongs to $E(S)$ if and only if $e$ satisfies `IsIdempotentElem`. -/
theorem mem_idempotents_iff_isIdempotentElem {S : Type*} [Semigroup S] {e : S} :
    e ∈ idempotents S ↔ IsIdempotentElem e := Iff.rfl

variable {S : Type*} [InverseSemigroup S]

/-- In an inverse semigroup, $s^* s s^* = s^*$ for every $s \in S$. -/
@[simp, grind =]
theorem star_mul_self_mul_star (s : S) : star s * s * star s = star s := by
  simpa only [star_star] using InverseSemigroup.mul_star_mul_self (star s)

/-- In an inverse semigroup $S$, $s^*$ is a semigroup inverse of $s$ for every $s \in S$. -/
theorem isSemigroupInverse_star (s : S) : IsSemigroupInverse s (star s) :=
  ⟨InverseSemigroup.mul_star_mul_self s, star_mul_self_mul_star s⟩

/-- In an inverse semigroup, $s s^* \in E(S)$ for every $s \in S$. -/
theorem mul_star_self_mem_idempotents (s : S) : s * star s ∈ idempotents S :=
  (isSemigroupInverse_star s).mul_right_idempotent

/-- In an inverse semigroup, $s^* s \in E(S)$ for every $s \in S$. -/
theorem star_mul_self_mem_idempotents (s : S) : star s * s ∈ idempotents S :=
  (isSemigroupInverse_star s).mul_left_idempotent

/-- In an inverse semigroup, $t$ is a semigroup inverse of $s$ if and only if $t = s^*$. -/
theorem isSemigroupInverse_iff_eq_star (s t : S) : IsSemigroupInverse s t ↔ t = star s := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ isSemigroupInverse_star s⟩
  have hcomm1 : (t * s) * (star s * s) = (star s * s) * (t * s) :=
    InverseSemigroup.comm_of_idempotent h.mul_left_idempotent (star_mul_self_mem_idempotents s)
  have hcomm2 : (s * star s) * (s * t) = (s * t) * (s * star s) :=
    InverseSemigroup.comm_of_idempotent (mul_star_self_mem_idempotents s) h.mul_right_idempotent
  calc
    t = t * s * t := h.2.symm
    _ = t * (s * star s * s) * t := by rw [InverseSemigroup.mul_star_mul_self s]
    _ = (t * s) * (star s * s) * t := by simp only [mul_assoc]
    _ = (star s * s) * (t * s) * t := by rw [hcomm1]
    _ = star s * (s * t * s) * t := by simp only [mul_assoc]
    _ = star s * s * t := by rw [h.1]
    _ = star s * (s * star s * s) * t := by rw [InverseSemigroup.mul_star_mul_self s]
    _ = star s * ((s * star s) * (s * t)) := by simp only [mul_assoc]
    _ = star s * ((s * t) * (s * star s)) := by rw [hcomm2]
    _ = star s * (s * t * s) * star s := by simp only [mul_assoc]
    _ = star s * s * star s := by rw [h.1]
    _ = star s := star_mul_self_mul_star s

/-- Every element of an inverse semigroup has a unique semigroup inverse. -/
theorem existsUnique_isSemigroupInverse (s : S) : ∃! t : S, IsSemigroupInverse s t :=
  ⟨star s, isSemigroupInverse_star s, fun _ ht ↦ (isSemigroupInverse_iff_eq_star s _).mp ht⟩

/-- Every idempotent in an inverse semigroup is self-adjoint ($e^* = e$). -/
theorem star_eq_self_of_mem_idempotents {e : S} (he : e ∈ idempotents S) : star e = e :=
  ((isSemigroupInverse_iff_eq_star e e).mp
    ⟨by rw [mem_idempotents_iff.mp he, mem_idempotents_iff.mp he],
     by rw [mem_idempotents_iff.mp he, mem_idempotents_iff.mp he]⟩).symm

/-- The product of two idempotents in an inverse semigroup is an idempotent. -/
theorem mul_mem_idempotents {e f : S} (he : e ∈ idempotents S) (hf : f ∈ idempotents S) :
    e * f ∈ idempotents S := by
  rw [mem_idempotents_iff]
  calc
    (e * f) * (e * f) = e * (f * e) * f := by simp only [mul_assoc]
    _ = (e * e) * (f * f) := by
      rw [InverseSemigroup.comm_of_idempotent hf he]; simp only [mul_assoc]
    _ = e * f := by rw [mem_idempotents_iff.mp he, mem_idempotents_iff.mp hf]

/-- Two elements $s, t \in S$ are *compatible* ($s \sim t$) if $s^* t, s t^* \in E(S)$. -/
def AreCompatible (s t : S) : Prop :=
  star s * t ∈ idempotents S ∧ s * star t ∈ idempotents S

/-- Definitional characterization of `InverseSemigroup.AreCompatible s t`. -/
@[simp, grind =] lemma areCompatible_iff {s t : S} :
    AreCompatible s t ↔ star s * t ∈ idempotents S ∧ s * star t ∈ idempotents S := Iff.rfl

/-- A subset $X \subseteq S$ is *compatible* if its elements are pairwise compatible. -/
def IsCompatibleSet (X : Set S) : Prop :=
  ∀ ⦃s⦄, s ∈ X → ∀ ⦃t⦄, t ∈ X → AreCompatible s t

/-- Definitional characterization of `InverseSemigroup.IsCompatibleSet X`. -/
@[simp, grind =] lemma isCompatibleSet_iff {X : Set S} :
    IsCompatibleSet X ↔ ∀ ⦃s⦄, s ∈ X → ∀ ⦃t⦄, t ∈ X → AreCompatible s t := Iff.rfl

/-- Compatibility of elements in an inverse semigroup is reflexive. -/
lemma AreCompatible.refl (s : S) : AreCompatible s s :=
  ⟨star_mul_self_mem_idempotents s, mul_star_self_mem_idempotents s⟩

/-- Compatibility of elements in an inverse semigroup is symmetric. -/
lemma AreCompatible.symm {s t : S} (h : AreCompatible s t) : AreCompatible t s := by
  have h1 := star_eq_self_of_mem_idempotents h.1
  have h2 := star_eq_self_of_mem_idempotents h.2
  rw [star_mul, star_star] at h1 h2
  exact ⟨by rw [h1]; exact h.1, by rw [h2]; exact h.2⟩

/-- Any two idempotents in an inverse semigroup are compatible. -/
lemma AreCompatible.of_mem_idempotents {e f : S} (he : e ∈ idempotents S)
    (hf : f ∈ idempotents S) : AreCompatible e f := by
  rw [areCompatible_iff, star_eq_self_of_mem_idempotents he, star_eq_self_of_mem_idempotents hf]
  exact ⟨mul_mem_idempotents he hf, mul_mem_idempotents he hf⟩

/-- In any inverse semigroup, the set of idempotents $E(S)$ is a compatible subset. -/
theorem isCompatibleSet_idempotents : IsCompatibleSet (idempotents S) :=
  fun _ he _ hf ↦ AreCompatible.of_mem_idempotents he hf

/-- The empty set in an inverse semigroup is compatible. -/
lemma isCompatibleSet_empty : IsCompatibleSet (∅ : Set S) := fun _ hx ↦ False.elim hx

/-- Every subset of a compatible set is compatible. -/
lemma IsCompatibleSet.mono {X Y : Set S} (hXY : X ⊆ Y) (hY : IsCompatibleSet Y) :
    IsCompatibleSet X := fun _ hx _ hy ↦ hY (hXY hx) (hXY hy)

/-- The elementwise involution of a compatible set is compatible. -/
lemma IsCompatibleSet.image_star {X : Set S} (hX : IsCompatibleSet X) :
    IsCompatibleSet (star '' X) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  rw [areCompatible_iff, star_star, star_star]
  exact ⟨(hX hx hy).2, (hX hx hy).1⟩

/-- Conjugating an idempotent $e \in E(S)$ by $d \in S$ yields an idempotent $d^* e d \in E(S)$. -/
theorem conj_mem_idempotents (d : S) {e : S} (he : e ∈ idempotents S) :
    star d * e * d ∈ idempotents S := by
  rw [mem_idempotents_iff]
  calc
    (star d * e * d) * (star d * e * d) = star d * (e * (d * star d)) * e * d := by
      simp only [mul_assoc]
    _ = (star d * d * star d) * (e * e) * d := by
      rw [InverseSemigroup.comm_of_idempotent he (mul_star_self_mem_idempotents d)]
      simp only [mul_assoc]
    _ = star d * e * d := by rw [star_mul_self_mul_star d, mem_idempotents_iff.mp he]

/-- Moving an idempotent $e \in E(S)$ past an element $d \in S$: $e d = d (d^* e d)$. -/
theorem idempotent_mul_eq_mul_conj (d : S) {e : S} (he : e ∈ idempotents S) :
    e * d = d * (star d * e * d) := by
  calc
    e * d = e * (d * star d * d) := by rw [InverseSemigroup.mul_star_mul_self d]
    _ = (e * (d * star d)) * d := by simp only [mul_assoc]
    _ = ((d * star d) * e) * d := by
      rw [InverseSemigroup.comm_of_idempotent he (mul_star_self_mem_idempotents d)]
    _ = d * (star d * e * d) := by simp only [mul_assoc]

/-- Left multiplication preserves compatibility in an inverse semigroup. -/
theorem AreCompatible.mul_left {x y : S} (h : AreCompatible x y) (s : S) :
    AreCompatible (s * x) (s * y) := by
  refine ⟨?_, ?_⟩
  · have h_eq : star (s * x) * (s * y) = (star x * (star s * s) * x) * (star x * y) := by
      calc
        star (s * x) * (s * y) = (star x * x * star x) * (star s * s) * y := by
          rw [star_mul_self_mul_star x]; simp only [star_mul, mul_assoc]
        _ = star x * ((x * star x) * (star s * s)) * y := by simp only [mul_assoc]
        _ = (star x * (star s * s) * x) * (star x * y) := by
          rw [InverseSemigroup.comm_of_idempotent (mul_star_self_mem_idempotents x)
            (star_mul_self_mem_idempotents s)]
          simp only [mul_assoc]
    rw [h_eq]
    exact mul_mem_idempotents (conj_mem_idempotents x (star_mul_self_mem_idempotents s)) h.1
  · have h_eq : (s * x) * star (s * y) = star (star s) * (x * star y) * star s := by
      simp only [star_mul, star_star, mul_assoc]
    rw [h_eq]; exact conj_mem_idempotents (star s) h.2

/-- Right multiplication preserves compatibility in an inverse semigroup. -/
theorem AreCompatible.mul_right {x y : S} (h : AreCompatible x y) (s : S) :
    AreCompatible (x * s) (y * s) := by
  have hxy : AreCompatible (star x) (star y) :=
    ⟨by simpa only [areCompatible_iff, star_star] using h.2,
     by simpa only [areCompatible_iff, star_star] using h.1⟩
  have hstar : AreCompatible (star s * star x) (star s * star y) := hxy.mul_left (star s)
  refine ⟨by simpa only [star_mul, star_star, mul_assoc] using hstar.2,
    by simpa only [star_mul, star_star, mul_assoc] using hstar.1⟩

/-- Left multiplication of a compatible subset in an inverse semigroup is compatible. -/
theorem isCompatibleSet_image_mul_left {X : Set S} (hX : IsCompatibleSet X) (s : S) :
    IsCompatibleSet ((s * ·) '' X) := fun _ ⟨_, hx, hxe⟩ _ ⟨_, hy, hye⟩ ↦
  hxe ▸ hye ▸ (hX hx hy).mul_left s

/-- Right multiplication of a compatible subset in an inverse semigroup is compatible. -/
theorem isCompatibleSet_image_mul_right {X : Set S} (hX : IsCompatibleSet X) (s : S) :
    IsCompatibleSet ((· * s) '' X) := fun _ ⟨_, hx, hxe⟩ _ ⟨_, hy, hye⟩ ↦
  hxe ▸ hye ▸ (hX hx hy).mul_right s

/-- Right-idempotent characterization of the natural partial order on an inverse semigroup. -/
theorem exists_mul_idempotent_iff (s t : S) :
    (∃ e ∈ idempotents S, s = t * e) ↔ s = t * star s * s := by
  constructor
  · rintro ⟨e, he, rfl⟩
    have he_star : star e = e := star_eq_self_of_mem_idempotents he
    calc
      t * e = (t * star t * t) * (e * e) := by
        rw [InverseSemigroup.mul_star_mul_self t, mem_idempotents_iff.mp he]
      _ = t * ((star t * t) * e) * e := by simp only [mul_assoc]
      _ = t * (e * (star t * t)) * e := by
        rw [InverseSemigroup.comm_of_idempotent (star_mul_self_mem_idempotents t) he]
      _ = t * star (t * e) * (t * e) := by simp only [star_mul, he_star, mul_assoc]
  · intro h
    exact ⟨star s * s, star_mul_self_mem_idempotents s, h.trans (mul_assoc t (star s) s)⟩

/-- Left-idempotent characterization of the natural partial order on an inverse semigroup. -/
theorem exists_idempotent_mul_iff (s t : S) :
    (∃ f ∈ idempotents S, s = f * t) ↔ s = t * star s * s := by
  constructor
  · rintro ⟨f, hf, rfl⟩
    rw [idempotent_mul_eq_mul_conj t hf]
    exact (exists_mul_idempotent_iff _ t).mp
      ⟨star t * f * t, conj_mem_idempotents t hf, rfl⟩
  · intro h
    refine ⟨t * (star s * s) * star t, ?_, ?_⟩
    · simpa only [star_star] using
        conj_mem_idempotents (star t) (star_mul_self_mem_idempotents s)
    · calc
        s = t * (star s * s) := by rw [← mul_assoc, ← h]
        _ = (t * star t * t) * (star s * s) := by rw [InverseSemigroup.mul_star_mul_self t]
        _ = t * ((star t * t) * (star s * s)) := by simp only [mul_assoc]
        _ = t * ((star s * s) * (star t * t)) := by
          rw [InverseSemigroup.comm_of_idempotent (star_mul_self_mem_idempotents t)
            (star_mul_self_mem_idempotents s)]
        _ = (t * (star s * s) * star t) * t := by simp only [mul_assoc]


/-- In a stably Gelfand quantale $Q$, the relative partial units $\mathcal{I}_b(Q)$ with respect to
a self-adjoint element $b \in Q$ ($b^* = b$) form an inverse semigroup. -/
@[instance_reducible]
def inverseSemigroupPartialUnitsRel {Q : Type*} [Semigroup Q] [CompleteLattice Q] [StarMul Q]
    [IsStablyGelfandQuantale Q] {b : Q} (hb : star b = b) :
    InverseSemigroup (Quantale.partialUnitsRel b) where
  mul a c := ⟨a.val * c.val, Quantale.mul_mem_partialUnitsRel a.prop c.prop⟩
  mul_assoc a c d := Subtype.ext (mul_assoc a.val c.val d.val)
  star a := ⟨star a.val, Quantale.star_mem_partialUnitsRel hb a.prop⟩
  star_involutive a := Subtype.ext (star_star a.val)
  star_mul a c := Subtype.ext (star_mul a.val c.val)
  mul_star_mul_self a := Subtype.ext (Quantale.mul_star_mul_self_of_mem_partialUnitsRel a.prop)
  comm_of_idempotent {e f} he hf := Subtype.ext <|
    Quantale.mul_comm_of_mem_twoSidedDownsegment hb
      ((Quantale.mem_partialUnitsRel_and_idempotent_iff_mem_twoSidedDownsegment hb).mp
        ⟨e.prop, congrArg Subtype.val he⟩)
      ((Quantale.mem_partialUnitsRel_and_idempotent_iff_mem_twoSidedDownsegment hb).mp
        ⟨f.prop, congrArg Subtype.val hf⟩)

/-- In a unital stably Gelfand quantale $U$, the partial units $\mathcal{I}(U) = \mathcal{I}_1(U)$
form an inverse semigroup. -/
instance instInverseSemigroupPartialUnits {U : Type*} [Monoid U] [CompleteLattice U] [StarMul U]
    [IsStablyGelfandQuantale U] : InverseSemigroup (Quantale.partialUnits U) :=
  inverseSemigroupPartialUnitsRel (star_one U)

/-- Multiplication in `Quantale.partialUnits U` agrees with multiplication in `U`. -/
@[simp, grind =] lemma coe_mul_partialUnits {U : Type*} [Monoid U] [CompleteLattice U] [StarMul U]
    [IsStablyGelfandQuantale U] (a c : Quantale.partialUnits U) :
    ((a * c : Quantale.partialUnits U) : U) = a.val * c.val := rfl

/-- Star involution in `Quantale.partialUnits U` agrees with star involution in `U`. -/
@[simp, grind =] lemma coe_star_partialUnits {U : Type*} [Monoid U] [CompleteLattice U] [StarMul U]
    [IsStablyGelfandQuantale U] (a : Quantale.partialUnits U) :
    ((star a : Quantale.partialUnits U) : U) = star a.val := rfl

end InverseSemigroup

end InverseSemigroups

section AbstractPseudogroups

open InverseSemigroup

/-- A *pseudogroup* is a complete infinitely distributive inverse semigroup. -/
class Pseudogroup (S : Type*) extends InverseSemigroup S, PartialOrder S, SupSet S where
  /-- The partial order is the natural partial order $s \le t \iff s = t s^* s$. -/
  le_iff_eq_mul_star_self : ∀ s t : S, s ≤ t ↔ s = t * star s * s
  /-- Every compatible subset $X \subseteq S$ has $\bigsqcup X$ as its least upper bound. -/
  isLUB_sSup : ∀ {X : Set S}, IsCompatibleSet X → IsLUB X (sSup X)
  /-- Left multiplication distributes over joins of compatible subsets. -/
  mul_sSup_of_isCompatibleSet :
    ∀ (s : S) {X : Set S}, IsCompatibleSet X → s * sSup X = sSup ((s * ·) '' X)
  /-- Right multiplication distributes over joins of compatible subsets. -/
  sSup_mul_of_isCompatibleSet :
    ∀ {X : Set S}, IsCompatibleSet X → ∀ (s : S), sSup X * s = sSup ((· * s) '' X)

namespace Pseudogroup

variable {P : Type*} [Pseudogroup P]

/-- Every element of a compatible subset is bounded above by its join. -/
lemma le_sSup_of_isCompatibleSet {X : Set P} (hX : IsCompatibleSet X) {x : P} (hx : x ∈ X) :
    x ≤ sSup X := (Pseudogroup.isLUB_sSup hX).1 hx

/-- The join of a compatible subset is bounded above by any upper bound of the subset. -/
lemma sSup_le_of_isCompatibleSet {X : Set P} (hX : IsCompatibleSet X) {b : P}
    (hb : ∀ x ∈ X, x ≤ b) : sSup X ≤ b := (Pseudogroup.isLUB_sSup hX).2 hb

/-- In a pseudogroup, the natural partial order is monotone with respect to multiplication. -/
theorem mul_le_mul {a b c d : P} (hab : a ≤ b) (hcd : c ≤ d) : a * c ≤ b * d := by
  rw [Pseudogroup.le_iff_eq_mul_star_self, ← exists_mul_idempotent_iff] at hab hcd ⊢
  rcases hab with ⟨e, he, rfl⟩; rcases hcd with ⟨f, hf, rfl⟩
  refine ⟨(star d * e * d) * f, mul_mem_idempotents (conj_mem_idempotents d he) hf, ?_⟩
  calc
    (b * e) * (d * f) = b * (e * d) * f := by simp only [mul_assoc]
    _ = (b * d) * ((star d * e * d) * f) := by
      rw [idempotent_mul_eq_mul_conj d he]; simp only [mul_assoc]

/-- In a pseudogroup, the involution preserves the natural partial order. -/
theorem star_mono {a b : P} (hab : a ≤ b) : star a ≤ star b := by
  rw [Pseudogroup.le_iff_eq_mul_star_self, ← exists_idempotent_mul_iff] at hab
  rw [Pseudogroup.le_iff_eq_mul_star_self, ← exists_mul_idempotent_iff]
  rcases hab with ⟨f, hf, rfl⟩
  exact ⟨f, hf, by rw [star_mul, star_eq_self_of_mem_idempotents hf]⟩

/-- Right multiplication by an idempotent is decreasing in the natural partial order. -/
lemma mul_idempotent_le {x e : P} (he : e ∈ idempotents P) : x * e ≤ x :=
  (Pseudogroup.le_iff_eq_mul_star_self _ _).mpr ((exists_mul_idempotent_iff _ _).mp ⟨e, he, rfl⟩)

/-- Left multiplication by an idempotent is decreasing in the natural partial order. -/
lemma idempotent_mul_le {e x : P} (he : e ∈ idempotents P) : e * x ≤ x :=
  (Pseudogroup.le_iff_eq_mul_star_self _ _).mpr ((exists_idempotent_mul_iff _ _).mp ⟨e, he, rfl⟩)

/-- Any element below an idempotent in a pseudogroup is an idempotent. -/
lemma mem_idempotents_of_le {x e : P} (hxe : x ≤ e) (he : e ∈ idempotents P) :
    x ∈ idempotents P := by
  rcases (exists_mul_idempotent_iff x e).mpr
    ((Pseudogroup.le_iff_eq_mul_star_self x e).mp hxe) with ⟨f, hf, rfl⟩
  exact mul_mem_idempotents he hf

/-- On idempotents of a pseudogroup, the natural partial order is `e ≤ f ↔ e = e * f`. -/
lemma le_iff_eq_mul_of_mem_idempotents {e f : P} (he : e ∈ idempotents P)
    (hf : f ∈ idempotents P) : e ≤ f ↔ e = e * f := by
  refine ⟨fun hef ↦ ?_, fun h ↦ h ▸ (InverseSemigroup.comm_of_idempotent he hf).trans_le
    (mul_idempotent_le he)⟩
  calc
    e = f * star e * e := (Pseudogroup.le_iff_eq_mul_star_self e f).mp hef
    _ = f * (e * e) := by rw [star_eq_self_of_mem_idempotents he, mul_assoc]
    _ = e * f := by rw [mem_idempotents_iff.mp he, InverseSemigroup.comm_of_idempotent hf he]

/-- Any two elements bounded above by a common element in a pseudogroup are compatible. -/
lemma areCompatible_of_le_of_le {a b u : P} (ha : a ≤ u) (hb : b ≤ u) : AreCompatible a b := by
  rw [Pseudogroup.le_iff_eq_mul_star_self, ← exists_mul_idempotent_iff] at ha hb
  rcases ha with ⟨e, he, rfl⟩; rcases hb with ⟨f, hf, rfl⟩
  refine ⟨?_, ?_⟩
  · have h_eq : star (u * e) * (u * f) = e * (star u * u) * f := by
      simp only [star_mul, star_eq_self_of_mem_idempotents he, mul_assoc]
    exact h_eq ▸ mul_mem_idempotents (mul_mem_idempotents he (star_mul_self_mem_idempotents u)) hf
  · have h_eq : (u * e) * star (u * f) = star (star u) * (e * f) * star u := by
      simp only [star_mul, star_star, star_eq_self_of_mem_idempotents hf, mul_assoc]
    exact h_eq ▸ conj_mem_idempotents (star u) (mul_mem_idempotents he hf)

/-- Comparable elements in a pseudogroup are compatible. -/
lemma areCompatible_of_le {a b : P} (hab : a ≤ b) : AreCompatible a b :=
  areCompatible_of_le_of_le hab le_rfl

/-- Involution distributes over the join of a compatible subset in a pseudogroup. -/
lemma star_sSup_of_isCompatibleSet {X : Set P} (hX : IsCompatibleSet X) :
    star (sSup X) = sSup (star '' X) := by
  have hle : ∀ {Y : Set P}, IsCompatibleSet Y → sSup (star '' Y) ≤ star (sSup Y) := fun hY ↦
    sSup_le_of_isCompatibleSet hY.image_star
      (by rintro _ ⟨_, hy, rfl⟩; exact star_mono (le_sSup_of_isCompatibleSet hY hy))
  exact le_antisymm
    (by simpa only [star_star, Set.image_image, Set.image_id'] using star_mono (hle hX.image_star))
    (hle hX)

/-- In a pseudogroup $P$, the join of any subset $X \subseteq E(P)$ is an idempotent. -/
theorem sSup_mem_idempotents {X : Set P} (hX : X ⊆ idempotents P) : sSup X ∈ idempotents P := by
  have hXc : IsCompatibleSet X := isCompatibleSet_idempotents.mono hX
  rw [mem_idempotents_iff]
  refine le_antisymm ?_ (sSup_le_of_isCompatibleSet hXc fun x hx ↦
    (mem_idempotents_iff.mp (hX hx)).symm.trans_le
      (mul_le_mul (le_sSup_of_isCompatibleSet hXc hx) (le_sSup_of_isCompatibleSet hXc hx)))
  rw [sSup_mul_of_isCompatibleSet hXc]
  refine sSup_le_of_isCompatibleSet (isCompatibleSet_image_mul_right hXc (sSup X)) ?_
  rintro _ ⟨x, hx, rfl⟩
  dsimp only; rw [mul_sSup_of_isCompatibleSet x hXc]
  refine sSup_le_of_isCompatibleSet (isCompatibleSet_image_mul_left hXc x) ?_
  rintro _ ⟨y, hy, rfl⟩
  exact (mul_idempotent_le (hX hy)).trans (le_sSup_of_isCompatibleSet hXc hx)

/-- Right multiplication by the join of all idempotents is the identity. -/
lemma mul_sSup_idempotents (s : P) : s * sSup (idempotents P) = s := by
  rw [mul_sSup_of_isCompatibleSet s isCompatibleSet_idempotents]
  have hc := isCompatibleSet_image_mul_left isCompatibleSet_idempotents s
  exact le_antisymm
    (sSup_le_of_isCompatibleSet hc (by rintro _ ⟨_, he, rfl⟩; exact mul_idempotent_le he))
    (le_sSup_of_isCompatibleSet hc ⟨star s * s, star_mul_self_mem_idempotents s,
      (mul_assoc s (star s) s).symm.trans (InverseSemigroup.mul_star_mul_self s)⟩)

/-- Left multiplication by the join of all idempotents is the identity. -/
lemma sSup_idempotents_mul (s : P) : sSup (idempotents P) * s = s := by
  rw [sSup_mul_of_isCompatibleSet isCompatibleSet_idempotents s]
  have hc := isCompatibleSet_image_mul_right isCompatibleSet_idempotents s
  exact le_antisymm
    (sSup_le_of_isCompatibleSet hc (by rintro _ ⟨_, he, rfl⟩; exact idempotent_mul_le he))
    (le_sSup_of_isCompatibleSet hc
      ⟨s * star s, mul_star_self_mem_idempotents s, InverseSemigroup.mul_star_mul_self s⟩)

/-- Every pseudogroup $P$ is a monoid with multiplicative identity $1_P = \bigvee E(P)$. -/
instance instMonoid : Monoid P where
  one := sSup (idempotents P)
  one_mul := sSup_idempotents_mul
  mul_one := mul_sSup_idempotents

/-- In any pseudogroup $P$, the multiplicative identity is $1_P = \bigvee E(P)$. -/
theorem one_eq_sSup_idempotents : (1 : P) = sSup (idempotents P) := rfl

/-- The multiplicative identity of a pseudogroup is an idempotent. -/
lemma one_mem_idempotents : (1 : P) ∈ idempotents P := mul_one (1 : P)

/-- An element of a pseudogroup is an idempotent if and only if it is at most `1`. -/
lemma mem_idempotents_iff_le_one {e : P} : e ∈ idempotents P ↔ e ≤ 1 :=
  ⟨fun he ↦ le_sSup_of_isCompatibleSet isCompatibleSet_idempotents he,
    fun he ↦ mem_idempotents_of_le he one_mem_idempotents⟩

/-- In a pseudogroup $P$, the set of idempotents $E(P)$ equals $\downarrow 1_P$. -/
theorem idempotents_eq_Iic_one : idempotents P = Set.Iic (1 : P) :=
  Set.ext fun _ ↦ mem_idempotents_iff_le_one

/-- The unordered pair of two idempotents of `P` is a subset of `idempotents P`. -/
lemma pair_subset_idempotents (e f : idempotents P) :
    ({e.val, f.val} : Set P) ⊆ idempotents P := by
  rintro _ (rfl | rfl) <;> [exact e.prop; exact f.prop]

/-- The coercion image of any subset of `idempotents P` lies in `idempotents P`. -/
lemma coe_image_subset_idempotents (U : Set (idempotents P)) :
    Subtype.val '' U ⊆ idempotents P := fun _ ⟨u, _, hu⟩ ↦ hu ▸ u.prop

/-- Complete lattice structure on the idempotents $E(P)$ of a pseudogroup $P$. -/
noncomputable instance instCompleteLatticeIdempotents : CompleteLattice (idempotents P) where
  sup e f := ⟨sSup {e.val, f.val}, sSup_mem_idempotents (pair_subset_idempotents e f)⟩
  le_sup_left e f := le_sSup_of_isCompatibleSet
    (isCompatibleSet_idempotents.mono (pair_subset_idempotents e f)) (Or.inl rfl)
  le_sup_right e f := le_sSup_of_isCompatibleSet
    (isCompatibleSet_idempotents.mono (pair_subset_idempotents e f)) (Or.inr rfl)
  sup_le e f _ heg hfg := sSup_le_of_isCompatibleSet
    (isCompatibleSet_idempotents.mono (pair_subset_idempotents e f))
    (by rintro _ (rfl | rfl) <;> [exact heg; exact hfg])
  inf e f := ⟨e.val * f.val, mul_mem_idempotents e.prop f.prop⟩
  inf_le_left _ f := mul_idempotent_le f.prop
  inf_le_right e _ := idempotent_mul_le e.prop
  le_inf e f g hef heg := by
    rw [Subtype.mk_le_mk,
      le_iff_eq_mul_of_mem_idempotents e.prop (mul_mem_idempotents f.prop g.prop),
      ← mul_assoc, ← (le_iff_eq_mul_of_mem_idempotents e.prop f.prop).mp hef,
      ← (le_iff_eq_mul_of_mem_idempotents e.prop g.prop).mp heg]
  sSup U := ⟨sSup (Subtype.val '' U), sSup_mem_idempotents (coe_image_subset_idempotents U)⟩
  isLUB_sSup U :=
    let hc := isCompatibleSet_idempotents.mono (coe_image_subset_idempotents U)
    ⟨fun u hu ↦ le_sSup_of_isCompatibleSet hc ⟨u, hu, rfl⟩,
      fun _ hb ↦ sSup_le_of_isCompatibleSet hc (by rintro _ ⟨_, hu, rfl⟩; exact hb hu)⟩
  sInf U := ⟨sSup {x : P | x ∈ idempotents P ∧ ∀ u ∈ U, x ≤ u.val},
    sSup_mem_idempotents fun _ hx ↦ hx.1⟩
  isGLB_sInf U :=
    let hc := isCompatibleSet_idempotents.mono
      (fun _ hx ↦ hx.1 : {x : P | x ∈ idempotents P ∧ ∀ u ∈ U, x ≤ u.val} ⊆ idempotents P)
    ⟨fun u hu ↦ sSup_le_of_isCompatibleSet hc fun _ hx ↦ hx.2 u hu,
      fun b hb ↦ le_sSup_of_isCompatibleSet hc ⟨b.prop, fun _ hu ↦ hb hu⟩⟩
  top := ⟨1, one_mem_idempotents⟩
  le_top e := mem_idempotents_iff_le_one.mp e.prop
  bot := ⟨sSup ∅, sSup_mem_idempotents (Set.empty_subset _)⟩
  bot_le _ := sSup_le_of_isCompatibleSet isCompatibleSet_empty fun _ hx ↦ False.elim hx

/-- The top idempotent of a pseudogroup `P` coerces to `1 : P`. -/
@[simp] theorem coe_top_idempotents : ((⊤ : idempotents P) : P) = 1 := rfl

/-- The binary supremum of two idempotents of `P` coerces to `sSup {e.val, f.val}`. -/
@[simp] theorem coe_sup_idempotents (e f : idempotents P) :
    ((e ⊔ f : idempotents P) : P) = sSup {e.val, f.val} := rfl

/-- The binary infimum of two idempotents of `P` coerces to their product `e.val * f.val`. -/
@[simp] theorem coe_inf_idempotents (e f : idempotents P) :
    ((e ⊓ f : idempotents P) : P) = e.val * f.val := rfl

/-- The supremum of a subset `U` of `idempotents P` coerces to `sSup (Subtype.val '' U)`. -/
@[simp] theorem coe_sSup_idempotents (U : Set (idempotents P)) :
    ((sSup U : idempotents P) : P) = sSup (Subtype.val '' U) := rfl

/-- In any pseudogroup $P$, the idempotents $E(P)$ form a locale (`Order.Frame`). -/
noncomputable instance instFrameIdempotents : Order.Frame (idempotents P) :=
  Order.Frame.ofMinimalAxioms
    { inf_sSup_le_iSup_inf := fun e U ↦ by
        have hc := isCompatibleSet_idempotents.mono (coe_image_subset_idempotents U)
        rw [← Subtype.coe_le_coe, coe_inf_idempotents, coe_sSup_idempotents,
          mul_sSup_of_isCompatibleSet e.val hc]
        refine sSup_le_of_isCompatibleSet (isCompatibleSet_image_mul_left hc e.val) ?_
        rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        exact Subtype.coe_le_coe.mpr
          (le_iSup₂ (f := fun (u : idempotents P) (_ : u ∈ U) ↦ e ⊓ u) u hu) }

end Pseudogroup

end AbstractPseudogroups
