module

public import PaperLib.Order.Lattice.InvolutionKleeneLattice

/-!
# Brouwer–Zadeh Lattices, $\mathrm{PBZ}^*$-Lattices, Antiortholattices, and Their Congruences

This module formalizes Brouwer–Zadeh lattices (BZ-lattices), the trivial Brouwer complement,
$\mathrm{PBZ}^*$-lattices, antiortholattices, and Brouwer–Zadeh lattice congruences
$\mathrm{Con}_{\mathbb{BZL}}(L)$:

1. **Brouwer–Zadeh lattices (`BZLattice`) and the trivial Brouwer complement
   (`HasTrivialBrouwerComplement`)**:
   - Pseudo-Kleene algebras equipped with an order-reversing unary Brouwer complement
     `BZLattice.brouwer` ($\cdot^\sim$) satisfying $a \wedge a^\sim = 0$, $a \le a^{\sim\sim}$, and
     $a^{\sim\sim} = a^{\sim\prime}$, with identities $a^\sim \le a'$, $1^\sim = 0$, $0^\sim = 1$,
     $a^\sim = 1 \iff a = 0$, $\mathrm{IsCompl}(a^\sim, a^{\sim\prime})$, and
     $a^{\sim\sim\sim} = a^\sim$.
2. **$\mathrm{PBZ}^*$-lattices (`PBZStarLattice`) and antiortholattices (`IsAntiortholattice`,
   `Antiortholattice`)**:
   - Paraorthomodular BZ-lattices satisfying $(a \wedge a')^\sim = a^\sim \vee a^{\prime\sim}$,
     canonical promotion `OrthomodularLattice.toPBZStarLattice` with $a^\sim = a'$, equivalence of
     antiortholattices with the trivial Brouwer complement
     (`PBZStarLattice.isAntiortholattice_iff_hasTrivialBrouwerComplement`), converse constructor
     `Antiortholattice.ofTrivialBrouwer`, and separating models on `KleeneThreeChain` and
     `Bool × Bool`.
3. **Brouwer–Zadeh lattice congruences (`BZLatticeCon`)**:
   - Complete lattice structure on $\mathrm{Con}_{\mathbb{BZL}}(L)$, $0$-separating congruences
     `BZLatticeCon.IsZeroCon`, and Mureșan's congruence decomposition
     $\mathrm{Con}_{\mathbb{BZL}}(A) \simeq_o \mathrm{Con}_{\mathbb{I}0}(A)^\top$
     (`Antiortholattice.bzLatticeConOrderIso`) and cardinality identity
     $|\mathrm{Con}_{\mathbb{BZL}}(A)| = |\mathrm{Con}_{\mathbb{I}0}(A)| + 1$
     (`Antiortholattice.card_bzLatticeCon`).

## Main declarations

- `BZLattice`, `BZLattice.brouwer`, `BZLattice.brouwer_le_inv`, `BZLattice.isCompl_brouwer_inv`,
  `BZLattice.brouwer_brouwer_brouwer`: Brouwer–Zadeh lattices and basic Brouwer complement laws.
- `HasTrivialBrouwerComplement`, `hasTrivialBrouwerComplement_iff`,
  `hasTrivialBrouwerComplement_iff_forall_ne_bot`: the trivial Brouwer complement predicate.
- `PBZStarLattice`, `OrthomodularLattice.toPBZStarLattice`: $\mathrm{PBZ}^*$-lattices and the
  canonical instance from orthomodular lattices.
- `IsAntiortholattice`, `Antiortholattice`,
  `PBZStarLattice.isAntiortholattice_iff_hasTrivialBrouwerComplement`,
  `Antiortholattice.ofTrivialBrouwer`, `KleeneThreeChain.instAntiortholattice`: antiortholattices,
  their trivial Brouwer complement characterization, and canonical instances.
- `BZLatticeCon`, `BZLatticeCon.instCompleteLattice`, `BZLatticeCon.IsZeroCon`: Brouwer–Zadeh
  lattice congruences $\mathrm{Con}_{\mathbb{BZL}}(L)$ and $0$-separating congruences
  $\mathrm{Con}_{\mathbb{BZL}0}(L)$.
- `Antiortholattice.isZeroCon_or_eq_top`, `Antiortholattice.bzLatticeConOrderIso`,
  `Antiortholattice.card_bzLatticeCon`: Mureșan's congruence lattice decomposition
  $\mathrm{Con}_{\mathbb{BZL}}(A) \simeq_o \mathrm{Con}_{\mathbb{I}0}(A)^\top$ for nontrivial
  antiortholattices.
-/

@[expose] public section

section BrouwerZadehAndAntiortholattices

open InvolutionLattice

/-- A **Brouwer–Zadeh lattice** (or **BZ-lattice**) is a pseudo-Kleene algebra $L$ equipped with an
order-reversing unary operation ($\cdot^\sim$), called the **Brouwer complement**, satisfying
$a \wedge a^\sim = 0$ and $a \le a^{\sim\sim} = a^{\sim\prime}$ for all $a \in L$. -/
class BZLattice (L : Type*) extends PseudoKleeneAlgebra L where
  /-- The unary Brouwer complement operation $a \mapsto a^\sim$ on a BZ-lattice. -/
  brouwer : L → L
  /-- The Brouwer complement is order-reversing ($a \le b \implies b^\sim \le a^\sim$). -/
  brouwer_antitone : ∀ ⦃a b : L⦄, a ≤ b → brouwer b ≤ brouwer a
  /-- Intuitionistic non-contradiction law: $a \wedge a^\sim = 0$ for all $a \in L$. -/
  inf_brouwer_self : ∀ a : L, a ⊓ brouwer a = ⊥
  /-- Double Brouwer complement inflation law: $a \le a^{\sim\sim}$ for all $a \in L$. -/
  le_brouwer_brouwer : ∀ a : L, a ≤ brouwer (brouwer a)
  /-- Interconnection law: $a^{\sim\sim} = (a^\sim)'$ for all $a \in L$. -/
  brouwer_brouwer_eq_inv_brouwer : ∀ a : L, brouwer (brouwer a) = inv (brouwer a)

attribute [simp, grind =] BZLattice.inf_brouwer_self

namespace BZLattice

variable {L : Type*} [BZLattice L]

/-- The Brouwer complement $\cdot^\sim : L \to L$ on a BZ-lattice is antitone. -/
theorem antitone_brouwer : Antitone (fun x : L ↦ brouwer x) :=
  fun _ _ h ↦ brouwer_antitone h

/-- Intuitionistic non-contradiction in reversed order: $a^\sim \wedge a = 0$. -/
@[simp, grind =]
lemma brouwer_inf_self (a : L) : brouwer a ⊓ a = ⊥ := by rw [inf_comm, inf_brouwer_self]

/-- In any BZ-lattice $L$, $a \le (a^\sim)'$ for all $a \in L$. -/
theorem le_inv_brouwer (a : L) : a ≤ inv (brouwer a) := by
  rw [← brouwer_brouwer_eq_inv_brouwer]; exact le_brouwer_brouwer a

/-- In any BZ-lattice $L$, $a^\sim \le a'$ for all $a \in L$. -/
theorem brouwer_le_inv (a : L) : brouwer a ≤ inv a :=
  le_inv_iff_inv_le.mp (le_inv_brouwer a)

/-- In any BZ-lattice $L$, $1^\sim = 0$. -/
@[simp, grind =]
theorem brouwer_top : brouwer (⊤ : L) = ⊥ := by
  have h := inf_brouwer_self (⊤ : L); rwa [top_inf_eq] at h

/-- In any BZ-lattice $L$, $0^\sim = 1$. -/
@[simp, grind =]
theorem brouwer_bot : brouwer (⊥ : L) = ⊤ := by
  calc
    brouwer (⊥ : L) = brouwer (brouwer (⊤ : L)) := by rw [brouwer_top]
    _ = inv (brouwer (⊤ : L)) := brouwer_brouwer_eq_inv_brouwer ⊤
    _ = inv (⊥ : L) := by rw [brouwer_top]
    _ = ⊤ := inv_bot

/-- In any BZ-lattice $L$, $a^\sim = 1$ if and only if $a = 0$. -/
@[simp, grind =]
theorem brouwer_eq_top_iff {a : L} : brouwer a = ⊤ ↔ a = ⊥ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · calc
      a = a ⊓ ⊤ := (inf_top_eq a).symm
      _ = a ⊓ brouwer a := by rw [h]
      _ = ⊥ := inf_brouwer_self a
  · rintro rfl; exact brouwer_bot

/-- In any BZ-lattice $L$, $a^\sim \wedge (a^\sim)' = 0$. -/
@[simp, grind =]
lemma inf_inv_brouwer_self (a : L) : brouwer a ⊓ inv (brouwer a) = ⊥ := by
  rw [← brouwer_brouwer_eq_inv_brouwer, inf_brouwer_self]

/-- In any BZ-lattice $L$, $a^\sim \vee (a^\sim)' = 1$. -/
@[simp, grind =]
lemma sup_inv_brouwer_self (a : L) : brouwer a ⊔ inv (brouwer a) = ⊤ :=
  sup_inv_eq_top_iff_inf_inv_eq_bot.mpr (inf_inv_brouwer_self a)

/-- For every element $a$ of a BZ-lattice $L$, $(a^\sim)'$ is a bounded lattice complement of
$a^\sim$. -/
theorem isCompl_brouwer_inv (a : L) : IsCompl (brouwer a) (inv (brouwer a)) :=
  isCompl_inv_iff_inf_eq_bot.mpr (inf_inv_brouwer_self a)

/-- Triple Brouwer complement law: $a^{\sim\sim\sim} = a^\sim$ for all $a \in L$. -/
@[simp, grind =]
theorem brouwer_brouwer_brouwer (a : L) : brouwer (brouwer (brouwer a)) = brouwer a :=
  le_antisymm (brouwer_antitone (le_brouwer_brouwer a)) (le_brouwer_brouwer (brouwer a))

end BZLattice

/-- A BZ-lattice $L$ has the **trivial Brouwer complement** if $0^\sim = 1$ and $a^\sim = 0$ for
all $a \in L \setminus \{0\}$. -/
def HasTrivialBrouwerComplement (L : Type*) [BZLattice L] : Prop :=
  BZLattice.brouwer (⊥ : L) = ⊤ ∧ ∀ a : L, a ≠ ⊥ → BZLattice.brouwer a = ⊥

/-- Definitional unfolding of `HasTrivialBrouwerComplement`. -/
@[simp, grind =]
lemma hasTrivialBrouwerComplement_iff (L : Type*) [BZLattice L] :
    HasTrivialBrouwerComplement L ↔
      BZLattice.brouwer (⊥ : L) = ⊤ ∧ ∀ a : L, a ≠ ⊥ → BZLattice.brouwer a = ⊥ := Iff.rfl

/-- Since $0^\sim = 1$ holds in every BZ-lattice, `HasTrivialBrouwerComplement` on $L$ is
equivalent to $a^\sim = 0$ for all $a \in L \setminus \{0\}$. -/
theorem hasTrivialBrouwerComplement_iff_forall_ne_bot (L : Type*) [BZLattice L] :
    HasTrivialBrouwerComplement L ↔ ∀ a : L, a ≠ ⊥ → BZLattice.brouwer a = ⊥ :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨BZLattice.brouwer_bot, h⟩⟩

namespace HasTrivialBrouwerComplement

variable {L : Type*} [BZLattice L]

/-- In a BZ-lattice with the trivial Brouwer complement, $0^\sim = 1$. -/
theorem brouwer_bot (h : HasTrivialBrouwerComplement L) : BZLattice.brouwer (⊥ : L) = ⊤ := h.1

/-- In a BZ-lattice with the trivial Brouwer complement, $a^\sim = 0$ for every $a \ne 0$. -/
theorem brouwer_eq_bot_of_ne_bot (h : HasTrivialBrouwerComplement L) {a : L} (ha : a ≠ ⊥) :
    BZLattice.brouwer a = ⊥ := h.2 a ha

end HasTrivialBrouwerComplement

/-- A **$\mathrm{PBZ}^*$-lattice** is a paraorthomodular BZ-lattice satisfying the $\mathrm{PBZ}^*$
identity $(a \wedge a')^\sim = a^\sim \vee a^{\prime\sim}$ for all $a \in L$. -/
class PBZStarLattice (L : Type*) extends BZLattice L where
  /-- Paraorthomodularity: $a \le b$ and $a' \wedge b = 0$ imply $a = b$. -/
  paraorthomodular : ∀ ⦃a b : L⦄, a ≤ b → inv a ⊓ b = ⊥ → a = b
  /-- The $\mathrm{PBZ}^*$ identity: $(a \wedge a')^\sim = a^\sim \vee a^{\prime\sim}$. -/
  brouwer_inf_inv : ∀ a : L, brouwer (a ⊓ inv a) = brouwer a ⊔ brouwer (inv a)

namespace PBZStarLattice

/-- Every $\mathrm{PBZ}^*$-lattice is paraorthomodular. -/
theorem isParaorthomodular (L : Type*) [PBZStarLattice L] : IsParaorthomodular L :=
  fun _ _ h₁ h₂ ↦ paraorthomodular h₁ h₂

end PBZStarLattice

namespace OrthomodularLattice

/- Safe global instance: every `OrthomodularLattice` is canonically a `PBZStarLattice` with
`brouwer := inv`, sharing the same `PseudoKleeneAlgebra` base. -/
/-- Every orthomodular lattice is a $\mathrm{PBZ}^*$-lattice with $a^\sim = a'$. -/
instance toPBZStarLattice {L : Type*} [OrthomodularLattice L] :
    PBZStarLattice L where
  brouwer := inv
  brouwer_antitone _ _ h := inv_antitone h
  inf_brouwer_self := inf_inv_self
  le_brouwer_brouwer a := (InvolutionLattice.inv_inv a).ge
  brouwer_brouwer_eq_inv_brouwer _ := rfl
  paraorthomodular _ _ h₁ h₂ := OrthomodularLattice.isParaorthomodular L _ _ h₁ h₂
  brouwer_inf_inv a := inv_inf a (inv a)

/-- On an orthomodular lattice, the Brouwer complement from `OrthomodularLattice.toPBZStarLattice`
agrees with the involution. -/
@[simp, grind =]
lemma brouwer_eq_inv {L : Type*} [OrthomodularLattice L] (a : L) :
    BZLattice.brouwer a = inv a := rfl

end OrthomodularLattice

/-- A $\mathrm{PBZ}^*$-lattice $L$ is an **antiortholattice** if $0$ and $1$ are its only elements
whose Kleene complements are bounded lattice complements. -/
def IsAntiortholattice (L : Type*) [PBZStarLattice L] : Prop :=
  ∀ a : L, IsCompl a (inv a) → a = ⊥ ∨ a = ⊤

/-- Definitional unfolding of `IsAntiortholattice`. -/
@[simp, grind =]
lemma isAntiortholattice_iff (L : Type*) [PBZStarLattice L] :
    IsAntiortholattice L ↔ ∀ a : L, IsCompl a (inv a) → a = ⊥ ∨ a = ⊤ := Iff.rfl

/-- Typeclass for **antiortholattices**: $\mathrm{PBZ}^*$-lattices in which $0$ and $1$ are the
only elements whose Kleene complements are bounded lattice complements. -/
class Antiortholattice (L : Type*) extends PBZStarLattice L where
  /-- Only $0$ and $1$ have bounded lattice complements equal to their Kleene complements. -/
  eq_bot_or_eq_top_of_isCompl_inv : ∀ a : L, IsCompl a (inv a) → a = ⊥ ∨ a = ⊤

namespace PBZStarLattice

variable {L : Type*} [PBZStarLattice L]

/-- **Characterization of Antiortholattices**: A $\mathrm{PBZ}^*$-lattice $L$ is an
antiortholattice if and only if its Brouwer complement is trivial. -/
theorem isAntiortholattice_iff_hasTrivialBrouwerComplement :
    IsAntiortholattice L ↔ HasTrivialBrouwerComplement L := by
  rw [isAntiortholattice_iff, hasTrivialBrouwerComplement_iff_forall_ne_bot]
  constructor
  · intro h a ha
    rcases h (BZLattice.brouwer a) (BZLattice.isCompl_brouwer_inv a) with hbot | htop
    · exact hbot
    · exact False.elim (ha (BZLattice.brouwer_eq_top_iff.mp htop))
  · intro h a hc
    have hinf : a ⊓ inv a = ⊥ := isCompl_inv_iff_inf_eq_bot.mp hc
    by_cases ha : a = ⊥
    · exact Or.inl ha
    · by_cases ha' : a = ⊤
      · exact Or.inr ha'
      · have hinv : inv a ≠ ⊥ := mt inv_eq_bot_iff.mp ha'
        have hb : BZLattice.brouwer (a ⊓ inv a) = ⊥ := by
          rw [PBZStarLattice.brouwer_inf_inv, h a ha, h (inv a) hinv, sup_bot_eq]
        rw [hinf, BZLattice.brouwer_bot] at hb
        exact Or.inl (le_bot_iff.mp (hb ▸ le_top))

end PBZStarLattice

namespace Antiortholattice

variable {A : Type*} [Antiortholattice A]

variable (A) in
/-- Every `Antiortholattice` satisfies the predicate `IsAntiortholattice`. -/
theorem isAntiortholattice : IsAntiortholattice A := eq_bot_or_eq_top_of_isCompl_inv

variable (A) in
/-- Every antiortholattice has the trivial Brouwer complement. -/
theorem hasTrivialBrouwerComplement : HasTrivialBrouwerComplement A :=
  PBZStarLattice.isAntiortholattice_iff_hasTrivialBrouwerComplement.mp (isAntiortholattice A)

/-- In an antiortholattice, $a^\sim = 0$ for every $a \ne 0$. -/
theorem brouwer_eq_bot_of_ne_bot {a : A} (ha : a ≠ ⊥) : BZLattice.brouwer a = ⊥ :=
  (hasTrivialBrouwerComplement A).brouwer_eq_bot_of_ne_bot ha

/-- In an antiortholattice, $a \wedge a' = 0$ implies $a = 0$ or $a = 1$. -/
theorem eq_bot_or_eq_top_of_inf_inv_eq_bot {a : A} (h : a ⊓ inv a = ⊥) : a = ⊥ ∨ a = ⊤ :=
  eq_bot_or_eq_top_of_isCompl_inv a (isCompl_inv_iff_inf_eq_bot.mpr h)

/-- Any bounded involution lattice in which $0$ and $1$ are the only elements satisfying
$a \wedge a' = 0$ is automatically paraorthomodular. -/
theorem isParaorthomodular_of_eq_bot_or_eq_top {M : Type*} [BoundedInvolutionLattice M]
    (h : ∀ a : M, a ⊓ inv a = ⊥ → a = ⊥ ∨ a = ⊤) :
    IsParaorthomodular M := by
  intro a b hab hbot
  have hainf : a ⊓ inv a = ⊥ := by
    apply le_bot_iff.mp
    calc
      a ⊓ inv a ≤ b ⊓ inv a := inf_le_inf_right (inv a) hab
      _ = inv a ⊓ b := inf_comm b (inv a)
      _ = ⊥ := hbot
  rcases h a hainf with rfl | rfl
  · calc
      (⊥ : M) = inv (⊥ : M) ⊓ b := hbot.symm
      _ = ⊤ ⊓ b := by rw [inv_bot]
      _ = b := top_inf_eq b
  · exact (top_unique hab).symm

/-- The trivial Brouwer complement $a^\sim = 1$ if $a = 0$ and $a^\sim = 0$ if $a \ne 0$ on a
type with $\bot$ and $\top$. -/
noncomputable def trivialBrouwer {M : Type*} [Bot M] [Top M] (a : M) : M :=
  @ite _ (a = ⊥) (Classical.propDecidable _) ⊤ ⊥

/-- Definitional unfolding of `Antiortholattice.trivialBrouwer`. -/
lemma trivialBrouwer_def {M : Type*} [Bot M] [Top M] (a : M) :
    trivialBrouwer a = @ite _ (a = ⊥) (Classical.propDecidable _) ⊤ ⊥ := rfl

/-- The trivial Brouwer complement sends $\bot$ to $\top$. -/
@[simp, grind =]
lemma trivialBrouwer_bot {M : Type*} [Bot M] [Top M] : trivialBrouwer (⊥ : M) = ⊤ := by
  classical simp [trivialBrouwer]

/-- The trivial Brouwer complement sends every nonzero element $a \ne \bot$ to $\bot$. -/
@[simp, grind =]
lemma trivialBrouwer_of_ne_bot {M : Type*} [Bot M] [Top M] {a : M} (ha : a ≠ ⊥) :
    trivialBrouwer a = ⊥ := by classical simp [trivialBrouwer, ha]

/-- Equip a pseudo-Kleene algebra $M$ satisfying $\forall a \in M,\; a \wedge a' = 0 \to a = 0 \lor
a = 1$ with the trivial Brouwer complement to form an `Antiortholattice`. -/
@[instance_reducible]
noncomputable def ofTrivialBrouwer {M : Type*} [PseudoKleeneAlgebra M]
    (h : ∀ a : M, a ⊓ inv a = ⊥ → a = ⊥ ∨ a = ⊤) :
    Antiortholattice M where
  brouwer := trivialBrouwer
  brouwer_antitone a b hab := by
    by_cases hb : b = ⊥
    · have ha : a = ⊥ := le_bot_iff.mp (hb ▸ hab); simp [ha, hb]
    · simp [hb]
  inf_brouwer_self a := by by_cases ha : a = ⊥ <;> simp [ha]
  le_brouwer_brouwer a := by
    by_cases ha : a = ⊥
    · subst ha; exact bot_le
    · simp [ha]
  brouwer_brouwer_eq_inv_brouwer a := by
    by_cases ha : a = ⊥
    · subst ha; by_cases htop : (⊤ : M) = ⊥ <;> simp [htop]
    · simp [ha]
  paraorthomodular a b hab hbot := isParaorthomodular_of_eq_bot_or_eq_top h a b hab hbot
  brouwer_inf_inv a := by
    by_cases ha : a = ⊥
    · simp [ha]
    · by_cases ha' : a = ⊤
      · simp [ha']
      · have hinv : inv a ≠ ⊥ := mt inv_eq_bot_iff.mp ha'
        have hinf : a ⊓ inv a ≠ ⊥ := fun h0 ↦ (h a h0).elim ha ha'
        simp [ha, hinv, hinf]
  eq_bot_or_eq_top_of_isCompl_inv a hc := h a (isCompl_inv_iff_inf_eq_bot.mp hc)

end Antiortholattice

namespace KleeneThreeChain

/-- Trivial Brouwer complement on the three-element Kleene chain $\mathcal{L}_3$. -/
def brouwer : KleeneThreeChain → KleeneThreeChain
  | .bot => .top
  | .mid => .bot
  | .top => .bot

/-- The Brouwer complement sends `KleeneThreeChain.bot` to `KleeneThreeChain.top`. -/
@[simp, grind =] lemma brouwer_bot : brouwer .bot = .top := rfl

/-- The Brouwer complement sends `KleeneThreeChain.mid` to `KleeneThreeChain.bot`. -/
@[simp, grind =] lemma brouwer_mid : brouwer .mid = .bot := rfl

/-- The Brouwer complement sends `KleeneThreeChain.top` to `KleeneThreeChain.bot`. -/
@[simp, grind =] lemma brouwer_top : brouwer .top = .bot := rfl

/- Safe global instance: concrete antiortholattice structure on `KleeneThreeChain`. -/
/-- `KleeneThreeChain` ($\mathcal{L}_3$) equipped with its trivial Brouwer complement is an
antiortholattice. -/
instance instAntiortholattice : Antiortholattice KleeneThreeChain where
  brouwer := brouwer
  brouwer_antitone x y := by cases x <;> cases y <;> decide
  inf_brouwer_self x := by cases x <;> rfl
  le_brouwer_brouwer x := by cases x <;> decide
  brouwer_brouwer_eq_inv_brouwer x := by cases x <;> rfl
  paraorthomodular x y := by cases x <;> cases y <;> decide
  brouwer_inf_inv x := by cases x <;> rfl
  eq_bot_or_eq_top_of_isCompl_inv x hx := by
    have h0 : x ⊓ InvolutionLattice.inv x = ⊥ :=
      InvolutionLattice.isCompl_inv_iff_inf_eq_bot.mp hx
    clear hx
    cases x <;> revert h0 <;> decide

end KleeneThreeChain

/-- The four-element Boolean algebra on `Bool × Bool` does not have a trivial Brouwer complement,
since $(\mathrm{true}, \mathrm{false}) \ne \bot$ has Brouwer complement
$(\mathrm{false}, \mathrm{true}) \ne \bot$. -/
theorem not_hasTrivialBrouwerComplement_bool_prod :
    ¬ HasTrivialBrouwerComplement (Bool × Bool) := by
  rw [hasTrivialBrouwerComplement_iff_forall_ne_bot]
  intro h
  have htf : BZLattice.brouwer (true, false) = (false, false) := h (true, false) (by decide)
  revert htf
  decide

/-- The four-element Boolean algebra on `Bool × Bool` is not an antiortholattice. -/
theorem not_isAntiortholattice_bool_prod : ¬ IsAntiortholattice (Bool × Bool) := by
  rw [PBZStarLattice.isAntiortholattice_iff_hasTrivialBrouwerComplement]
  exact not_hasTrivialBrouwerComplement_bool_prod

/-- Satisfiability witness for `HasTrivialBrouwerComplement` on a nontrivial carrier. -/
theorem exists_hasTrivialBrouwerComplement :
    ∃ (L : Type) (_ : Nontrivial L) (_ : PBZStarLattice L), HasTrivialBrouwerComplement L :=
  ⟨KleeneThreeChain, inferInstance, inferInstance,
    Antiortholattice.hasTrivialBrouwerComplement KleeneThreeChain⟩

/-- Non-tautology witness for `HasTrivialBrouwerComplement` on a nontrivial carrier. -/
theorem exists_not_hasTrivialBrouwerComplement :
    ∃ (L : Type) (_ : Nontrivial L) (_ : PBZStarLattice L), ¬ HasTrivialBrouwerComplement L :=
  ⟨Bool × Bool, inferInstance, inferInstance, not_hasTrivialBrouwerComplement_bool_prod⟩

/-- Satisfiability witness for `IsAntiortholattice` on a nontrivial carrier. -/
theorem exists_isAntiortholattice :
    ∃ (L : Type) (_ : Nontrivial L) (_ : PBZStarLattice L), IsAntiortholattice L :=
  ⟨KleeneThreeChain, inferInstance, inferInstance,
    Antiortholattice.isAntiortholattice KleeneThreeChain⟩

/-- Non-tautology witness for `IsAntiortholattice` on a nontrivial carrier. -/
theorem exists_not_isAntiortholattice :
    ∃ (L : Type) (_ : Nontrivial L) (_ : PBZStarLattice L), ¬ IsAntiortholattice L :=
  ⟨Bool × Bool, inferInstance, inferInstance, not_isAntiortholattice_bool_prod⟩

end BrouwerZadehAndAntiortholattices

section BZLatticeCongruences

open Cardinal InvolutionLattice BZLattice

/-- A **BZ-lattice congruence** ($\theta \in \mathrm{Con}_{\mathbb{BZL}}(L)$) on a Brouwer–Zadeh
lattice $L$ is an involution lattice congruence that also preserves the Brouwer complement
operation $\cdot^\sim$. -/
structure BZLatticeCon (L : Type*) [BZLattice L] extends InvLatticeCon L where
  /-- Compatibility of the congruence relation with the Brouwer complement operation. -/
  brouwer' : ∀ {x y : L}, r x y → r (brouwer x) (brouwer y)

namespace BZLatticeCon

variable {L : Type*} [BZLattice L]

/- Safe global instance: canonical `FunLike` coercion on `BZLatticeCon L`. -/
/-- Coercion of a `BZLatticeCon` to its underlying binary relation on $L$. -/
instance instFunLike : FunLike (BZLatticeCon L) L (L → Prop) where
  coe c := c.r
  coe_injective := by
    rintro ⟨⟨⟨⟨r₁, _⟩, _, _⟩, _⟩, _⟩ ⟨⟨⟨⟨r₂, _⟩, _, _⟩, _⟩, _⟩ hr
    subst hr; rfl

/-- The underlying relation `c.r` of a `BZLatticeCon` coincides with its function coercion. -/
lemma r_eq_coe (c : BZLatticeCon L) : c.r = c := rfl

/-- Evaluating `c.toInvLatticeCon` on a pair agrees with evaluating `c`. -/
@[simp, grind =]
lemma coe_toInvLatticeCon (c : BZLatticeCon L) (x y : L) : c.toInvLatticeCon x y ↔ c x y :=
  Iff.rfl

/-- Two BZ-lattice congruences are equal iff they relate the same pairs of elements. -/
@[ext]
lemma ext {c₁ c₂ : BZLatticeCon L} (h : ∀ x y : L, c₁ x y ↔ c₂ x y) : c₁ = c₂ :=
  DFunLike.ext c₁ c₂ fun x ↦ funext fun y ↦ propext (h x y)

/-- The forgetful map $\mathrm{Con}_{\mathbb{BZL}}(L) \to \mathrm{Con}_{\mathbb{I}}(L)$ is
injective. -/
theorem toInvLatticeCon_injective :
    Function.Injective (BZLatticeCon.toInvLatticeCon : BZLatticeCon L → InvLatticeCon L) :=
  fun _ _ h ↦ ext fun x y ↦ InvLatticeCon.ext_iff.mp h x y

/-- Reflexivity of a BZ-lattice congruence. -/
@[refl, simp] lemma refl (c : BZLatticeCon L) (x : L) : c x x := c.iseqv.refl x

/-- Symmetry of a BZ-lattice congruence. -/
@[symm] lemma symm {c : BZLatticeCon L} {x y : L} (h : c x y) : c y x := c.iseqv.symm h

/-- Transitivity of a BZ-lattice congruence. -/
@[trans]
lemma trans {c : BZLatticeCon L} {x y z : L} (h₁ : c x y) (h₂ : c y z) : c x z :=
  c.iseqv.trans h₁ h₂

/-- Compatibility of a BZ-lattice congruence with meet. -/
lemma map_inf {c : BZLatticeCon L} {w x y z : L} (h₁ : c w x) (h₂ : c y z) :
    c (w ⊓ y) (x ⊓ z) := c.inf h₁ h₂

/-- Compatibility of a BZ-lattice congruence with join. -/
lemma map_sup {c : BZLatticeCon L} {w x y z : L} (h₁ : c w x) (h₂ : c y z) :
    c (w ⊔ y) (x ⊔ z) := c.sup h₁ h₂

/-- Compatibility of a BZ-lattice congruence with the involution operation. -/
lemma map_inv {c : BZLatticeCon L} {x y : L} (h : c x y) : c (inv x) (inv y) := c.inv' h

/-- Compatibility of a BZ-lattice congruence with the Brouwer complement. -/
lemma map_brouwer {c : BZLatticeCon L} {x y : L} (h : c x y) : c (brouwer x) (brouwer y) :=
  c.brouwer' h

/- Safe global instance: canonical `PartialOrder` on `BZLatticeCon L`. -/
/-- Partial order on `BZLatticeCon` by inclusion of congruence relations. -/
instance instPartialOrder : PartialOrder (BZLatticeCon L) where
  le c₁ c₂ := ∀ ⦃x y : L⦄, c₁ x y → c₂ x y
  le_refl _ _ _ h := h
  le_trans _ _ _ h₁ h₂ _ _ h := h₂ (h₁ h)
  le_antisymm _ _ h₁ h₂ := ext fun _ _ ↦ ⟨fun h ↦ h₁ h, fun h ↦ h₂ h⟩

/-- Characterization of the order on `BZLatticeCon` by pointwise implication of relations. -/
@[simp, grind =]
lemma le_def {c₁ c₂ : BZLatticeCon L} : c₁ ≤ c₂ ↔ ∀ ⦃x y : L⦄, c₁ x y → c₂ x y := Iff.rfl

/- Safe global instance: canonical `Bot` on `BZLatticeCon L`. -/
/-- Bottom (diagonal) congruence $\Delta_L$ on a BZ-lattice $L$. -/
instance instBot : Bot (BZLatticeCon L) where
  bot := { toInvLatticeCon := ⊥, brouwer' := fun h ↦ congrArg brouwer h }

/-- Evaluation of the diagonal BZ-lattice congruence $\bot$. -/
@[simp, grind =] lemma bot_apply (x y : L) : (⊥ : BZLatticeCon L) x y ↔ x = y := Iff.rfl

/-- Forgetting Brouwer compatibility of $\bot$ yields the bottom `InvLatticeCon`. -/
@[simp, grind =] lemma toInvLatticeCon_bot : (⊥ : BZLatticeCon L).toInvLatticeCon = ⊥ := rfl

/- Safe global instance: canonical `Top` on `BZLatticeCon L`. -/
/-- Top (universal) congruence $\nabla_L$ on a BZ-lattice $L$. -/
instance instTop : Top (BZLatticeCon L) where
  top := { toInvLatticeCon := ⊤, brouwer' := fun _ ↦ trivial }

/-- Evaluation of the universal BZ-lattice congruence $\top$. -/
@[simp, grind =] lemma top_apply (x y : L) : (⊤ : BZLatticeCon L) x y ↔ True := Iff.rfl

/-- Forgetting Brouwer compatibility of $\top$ yields the top `InvLatticeCon`. -/
@[simp, grind =] lemma toInvLatticeCon_top : (⊤ : BZLatticeCon L).toInvLatticeCon = ⊤ := rfl

/-- A BZ-lattice congruence equals $\top$ if and only if it relates all pairs. -/
lemma eq_top_iff {c : BZLatticeCon L} : c = ⊤ ↔ ∀ x y : L, c x y := by
  rw [BZLatticeCon.ext_iff]; simp

/-- On a nontrivial BZ-lattice, the bottom and top congruences are distinct. -/
lemma bot_ne_top [Nontrivial L] : (⊥ : BZLatticeCon L) ≠ ⊤ :=
  fun h ↦ InvLatticeCon.bot_ne_top (congrArg toInvLatticeCon h)

/-- A nontrivial BZ-lattice `L` has at least two distinct BZ-lattice congruences. -/
instance instNontrivial [Nontrivial L] : Nontrivial (BZLatticeCon L) := ⟨⟨⊥, ⊤, bot_ne_top⟩⟩

/- Safe global instance: canonical `Min` on `BZLatticeCon L`. -/
/-- Binary intersection of BZ-lattice congruences. -/
instance instInf : Min (BZLatticeCon L) where
  min c₁ c₂ :=
    { toInvLatticeCon := c₁.toInvLatticeCon ⊓ c₂.toInvLatticeCon
      brouwer' := fun h ↦ ⟨c₁.map_brouwer h.1, c₂.map_brouwer h.2⟩ }

/-- Evaluation of the binary meet of two BZ-lattice congruences. -/
@[simp, grind =]
lemma inf_apply (c₁ c₂ : BZLatticeCon L) (x y : L) : (c₁ ⊓ c₂) x y ↔ c₁ x y ∧ c₂ x y := Iff.rfl

/- Safe global instance: canonical `InfSet` on `BZLatticeCon L`. -/
/-- Arbitrary intersection of BZ-lattice congruences. -/
instance instInfSet : InfSet (BZLatticeCon L) where
  sInf S :=
    { r := fun x y ↦ ∀ c ∈ S, c x y
      iseqv :=
        { refl := fun x c _ ↦ c.refl x
          symm := fun h c hc ↦ c.symm (h c hc)
          trans := fun h₁ h₂ c hc ↦ c.trans (h₁ c hc) (h₂ c hc) }
      inf := fun h₁ h₂ c hc ↦ c.map_inf (h₁ c hc) (h₂ c hc)
      sup := fun h₁ h₂ c hc ↦ c.map_sup (h₁ c hc) (h₂ c hc)
      inv' := fun h c hc ↦ c.map_inv (h c hc)
      brouwer' := fun h c hc ↦ c.map_brouwer (h c hc) }

/-- Evaluation of the infimum of a set of BZ-lattice congruences. -/
@[simp, grind =]
lemma sInf_apply (S : Set (BZLatticeCon L)) (x y : L) : sInf S x y ↔ ∀ c ∈ S, c x y := Iff.rfl

/- Safe global instance: canonical `CompleteLattice` on `BZLatticeCon L`. -/
/-- `BZLatticeCon` ($\mathrm{Con}_{\mathbb{BZL}}(L)$) forms a complete lattice under inclusion. -/
instance instCompleteLattice : CompleteLattice (BZLatticeCon L) where
  __ := completeLatticeOfInf (BZLatticeCon L) fun _ ↦
    ⟨fun _ hc _ _ h ↦ h _ hc, fun _ h _ _ hxy _ hc ↦ h hc hxy⟩
  bot := ⊥
  bot_le c _ _ h := h ▸ c.refl _
  top := ⊤
  le_top _ _ _ _ := trivial
  inf := (· ⊓ ·)
  inf_le_left _ _ _ _ h := h.1
  inf_le_right _ _ _ _ h := h.2
  le_inf _ _ _ h₁ h₂ _ _ h := ⟨h₁ h, h₂ h⟩

/-- A BZ-lattice congruence $\theta \in \mathrm{Con}_{\mathbb{BZL}}(L)$ is **$0$-separating**
($\theta \in \mathrm{Con}_{\mathbb{BZL}0}(L)$) if $0/\theta = \{0\}$. -/
def IsZeroCon (c : BZLatticeCon L) : Prop := c.toInvLatticeCon.IsZeroCon

/-- Definitional unfolding of `BZLatticeCon.IsZeroCon`. -/
@[simp, grind =]
lemma isZeroCon_iff (c : BZLatticeCon L) : c.IsZeroCon ↔ ∀ x : L, c ⊥ x → x = ⊥ := Iff.rfl

/-- The underlying involution congruence of `c` is $0$-separating if and only if `c` is. -/
lemma toInvLatticeCon_isZeroCon_iff (c : BZLatticeCon L) :
    c.toInvLatticeCon.IsZeroCon ↔ c.IsZeroCon := Iff.rfl

/-- The diagonal BZ-congruence $\Delta_L = \bot$ is $0$-separating. -/
theorem isZeroCon_bot : (⊥ : BZLatticeCon L).IsZeroCon := InvLatticeCon.isZeroCon_bot

/-- On any nontrivial BZ-lattice $L$, the universal congruence $\nabla_L = \top$ is not
$0$-separating. -/
theorem not_isZeroCon_top [Nontrivial L] : ¬ (⊤ : BZLatticeCon L).IsZeroCon :=
  InvLatticeCon.not_isZeroCon_top

/-- Satisfiability witness for `BZLatticeCon.IsZeroCon` on a nontrivial carrier. -/
theorem exists_isZeroCon :
    ∃ (L : Type) (_ : Nontrivial L) (_ : BZLattice L) (c : BZLatticeCon L), c.IsZeroCon :=
  ⟨KleeneThreeChain, inferInstance, inferInstance, ⊥, isZeroCon_bot⟩

/-- Non-tautology witness for `BZLatticeCon.IsZeroCon` on a nontrivial carrier. -/
theorem exists_not_isZeroCon :
    ∃ (L : Type) (_ : Nontrivial L) (_ : BZLattice L) (c : BZLatticeCon L), ¬ c.IsZeroCon :=
  ⟨KleeneThreeChain, inferInstance, inferInstance, ⊤, not_isZeroCon_top⟩

end BZLatticeCon

namespace Antiortholattice

variable {A : Type*} [Antiortholattice A]

/-- In an antiortholattice $A$, every BZ-lattice congruence
$\theta \in \mathrm{Con}_{\mathbb{BZL}}(A)$ is either $0$-separating
($\theta \in \mathrm{Con}_{\mathbb{BZL}0}(A)$) or the universal congruence $\nabla_A = \top$. -/
theorem isZeroCon_or_eq_top (c : BZLatticeCon A) : c.IsZeroCon ∨ c = ⊤ := by
  by_cases h0 : c.IsZeroCon
  · exact Or.inl h0
  · right
    rw [BZLatticeCon.isZeroCon_iff] at h0
    push Not at h0
    rcases h0 with ⟨a, hba, ha⟩
    have hbr : c (brouwer (⊥ : A)) (brouwer a) := c.map_brouwer hba
    rw [brouwer_bot, brouwer_eq_bot_of_ne_bot ha] at hbr
    have h_bot_all : ∀ x : A, c ⊥ x := fun x ↦ by
      have hx : c (⊥ ⊓ x) (⊤ ⊓ x) := c.map_inf (c.symm hbr) (c.refl x)
      rwa [bot_inf_eq, top_inf_eq] at hx
    rw [BZLatticeCon.eq_top_iff]
    exact fun x y ↦ c.trans (c.symm (h_bot_all x)) (h_bot_all y)

/-- In an antiortholattice $A$, every proper BZ-lattice congruence $\theta \ne \top$ is
$0$-separating. -/
theorem isZeroCon_of_ne_top {c : BZLatticeCon A} (hc : c ≠ ⊤) : c.IsZeroCon :=
  (isZeroCon_or_eq_top c).resolve_right hc

/-- In an antiortholattice $A$, every $0$-separating involution lattice congruence
$\theta \in \mathrm{Con}_{\mathbb{I}0}(A)$ preserves the Brouwer complement. -/
theorem map_brouwer_of_isZeroCon {c : InvLatticeCon A} (hc : c.IsZeroCon) {x y : A}
    (hxy : c x y) : c (brouwer x) (brouwer y) := by
  by_cases hx : x = ⊥
  · subst hx; rw [hc y hxy]
  · by_cases hy : y = ⊥
    · subst hy; exact (hx (hc x (c.symm hxy))).elim
    · rw [brouwer_eq_bot_of_ne_bot hx, brouwer_eq_bot_of_ne_bot hy]

/-- Lift a $0$-separating involution lattice congruence $\theta \in \mathrm{Con}_{\mathbb{I}0}(A)$
on an antiortholattice $A$ to a BZ-lattice congruence in $\mathrm{Con}_{\mathbb{BZL}0}(A)$. -/
def bzLatticeConOfIsZeroCon (c : InvLatticeCon A) (hc : c.IsZeroCon) : BZLatticeCon A where
  toInvLatticeCon := c
  brouwer' h := map_brouwer_of_isZeroCon hc h

/-- Forgetting Brouwer compatibility after `bzLatticeConOfIsZeroCon` recovers `c`. -/
@[simp, grind =]
lemma toInvLatticeCon_bzLatticeConOfIsZeroCon (c : InvLatticeCon A) (hc : c.IsZeroCon) :
    (bzLatticeConOfIsZeroCon c hc).toInvLatticeCon = c := rfl

/-- Evaluation of `Antiortholattice.bzLatticeConOfIsZeroCon` on a pair of elements. -/
@[simp, grind =]
lemma bzLatticeConOfIsZeroCon_apply (c : InvLatticeCon A) (hc : c.IsZeroCon) (x y : A) :
    bzLatticeConOfIsZeroCon c hc x y ↔ c x y := Iff.rfl

/-- The BZ-lattice congruence lifted from a $0$-separating involution congruence is
$0$-separating. -/
lemma isZeroCon_bzLatticeConOfIsZeroCon (c : InvLatticeCon A) (hc : c.IsZeroCon) :
    (bzLatticeConOfIsZeroCon c hc).IsZeroCon := hc

/-- On a nontrivial antiortholattice, any BZ-congruence lifted from a $0$-separating involution
congruence is proper ($\ne \top$). -/
lemma bzLatticeConOfIsZeroCon_ne_top [Nontrivial A] (c : InvLatticeCon A) (hc : c.IsZeroCon) :
    bzLatticeConOfIsZeroCon c hc ≠ ⊤ := fun htop ↦
  BZLatticeCon.not_isZeroCon_top (L := A) (htop ▸ hc)

/-- Map a BZ-lattice congruence on an antiortholattice $A$ into the one-point top extension
$\mathrm{Con}_{\mathbb{I}0}(A)^\top$ (`WithTop {c : InvLatticeCon A // c.IsZeroCon}`). -/
noncomputable def bzLatticeConToWithTop (c : BZLatticeCon A) :
    WithTop {c : InvLatticeCon A // c.IsZeroCon} :=
  @dite _ (c = ⊤) (Classical.propDecidable _) (fun _ ↦ ⊤) fun hc ↦
    WithTop.some ⟨c.toInvLatticeCon,
      (BZLatticeCon.toInvLatticeCon_isZeroCon_iff c).mpr (isZeroCon_of_ne_top hc)⟩

/-- Definitional unfolding of `Antiortholattice.bzLatticeConToWithTop`. -/
lemma bzLatticeConToWithTop_def (c : BZLatticeCon A) :
    bzLatticeConToWithTop c =
      @dite _ (c = ⊤) (Classical.propDecidable _) (fun _ ↦ ⊤) fun hc ↦
        WithTop.some ⟨c.toInvLatticeCon,
          (BZLatticeCon.toInvLatticeCon_isZeroCon_iff c).mpr (isZeroCon_of_ne_top hc)⟩ := rfl

/-- Map an element of $\mathrm{Con}_{\mathbb{I}0}(A)^\top$
(`WithTop {c : InvLatticeCon A // c.IsZeroCon}`) to a BZ-lattice congruence on an antiortholattice
$A$. -/
def bzLatticeConOfWithTop :
    WithTop {c : InvLatticeCon A // c.IsZeroCon} → BZLatticeCon A :=
  WithTop.recTopCoe ⊤ fun c ↦ bzLatticeConOfIsZeroCon c.1 c.2

/-- Definitional unfolding of `Antiortholattice.bzLatticeConOfWithTop`. -/
lemma bzLatticeConOfWithTop_def :
    (bzLatticeConOfWithTop : WithTop {c : InvLatticeCon A // c.IsZeroCon} → BZLatticeCon A) =
      WithTop.recTopCoe ⊤ fun c ↦ bzLatticeConOfIsZeroCon c.1 c.2 := rfl

/-- `Antiortholattice.bzLatticeConToWithTop` sends $\top$ to $\top$. -/
@[simp, grind =]
lemma bzLatticeConToWithTop_top : bzLatticeConToWithTop (⊤ : BZLatticeCon A) = ⊤ := by
  classical simp [bzLatticeConToWithTop]

/-- Evaluation of `Antiortholattice.bzLatticeConToWithTop` on a proper BZ-congruence
$c \ne \top$. -/
lemma bzLatticeConToWithTop_of_ne_top {c : BZLatticeCon A} (hc : c ≠ ⊤) :
    bzLatticeConToWithTop c =
      WithTop.some ⟨c.toInvLatticeCon,
        (BZLatticeCon.toInvLatticeCon_isZeroCon_iff c).mpr (isZeroCon_of_ne_top hc)⟩ := by
  classical simp [bzLatticeConToWithTop, hc]

/-- `Antiortholattice.bzLatticeConOfWithTop` sends $\top$ to $\top$. -/
@[simp, grind =]
lemma bzLatticeConOfWithTop_top :
    bzLatticeConOfWithTop (⊤ : WithTop {c : InvLatticeCon A // c.IsZeroCon}) = ⊤ := rfl

/-- Evaluation of `Antiortholattice.bzLatticeConOfWithTop` on a coerced $0$-separating involution
congruence. -/
@[simp, grind =]
lemma bzLatticeConOfWithTop_coe (c : {c : InvLatticeCon A // c.IsZeroCon}) :
    bzLatticeConOfWithTop (c : WithTop {c : InvLatticeCon A // c.IsZeroCon}) =
      bzLatticeConOfIsZeroCon c.1 c.2 := rfl

variable (A) in
/-- (**Mureșan**) Canonical order isomorphism $\mathrm{Con}_{\mathbb{BZL}}(A) \simeq_o
\mathrm{Con}_{\mathbb{I}0}(A)^\top$ (`WithTop {c : InvLatticeCon A // c.IsZeroCon}`) for any
nontrivial antiortholattice $A$. -/
noncomputable def bzLatticeConOrderIso [Nontrivial A] :
    BZLatticeCon A ≃o WithTop {c : InvLatticeCon A // c.IsZeroCon} where
  toFun := bzLatticeConToWithTop
  invFun := bzLatticeConOfWithTop
  left_inv c := by
    by_cases hc : c = ⊤
    · subst hc; simp
    · rw [bzLatticeConToWithTop_of_ne_top hc, bzLatticeConOfWithTop_coe]; ext x y; rfl
  right_inv x := by
    induction x using WithTop.recTopCoe with
    | top => simp
    | coe c =>
      rw [bzLatticeConOfWithTop_coe,
        bzLatticeConToWithTop_of_ne_top (bzLatticeConOfIsZeroCon_ne_top c.1 c.2)]
      rfl
  map_rel_iff' {c₁ c₂} := by
    by_cases h₁ : c₁ = ⊤ <;> by_cases h₂ : c₂ = ⊤
    · subst h₁ h₂; simp
    · subst h₁
      rw [Equiv.coe_fn_mk, bzLatticeConToWithTop_top, bzLatticeConToWithTop_of_ne_top h₂]
      simp [top_le_iff, h₂]
    · subst h₂; simp
    · rw [Equiv.coe_fn_mk, bzLatticeConToWithTop_of_ne_top h₁,
        bzLatticeConToWithTop_of_ne_top h₂, WithTop.coe_le_coe, Subtype.mk_le_mk]
      exact Iff.rfl

variable (A) in
/-- The underlying function of `Antiortholattice.bzLatticeConOrderIso` is
`Antiortholattice.bzLatticeConToWithTop`. -/
lemma bzLatticeConOrderIso_def [Nontrivial A] :
    (bzLatticeConOrderIso A : BZLatticeCon A → WithTop {c : InvLatticeCon A // c.IsZeroCon}) =
      bzLatticeConToWithTop := rfl

/-- Evaluation of `Antiortholattice.bzLatticeConOrderIso` on a BZ-lattice congruence. -/
@[simp, grind =]
lemma bzLatticeConOrderIso_apply [Nontrivial A] (c : BZLatticeCon A) :
    bzLatticeConOrderIso A c = bzLatticeConToWithTop c := rfl

/-- Evaluation of the inverse of `Antiortholattice.bzLatticeConOrderIso`. -/
@[simp, grind =]
lemma bzLatticeConOrderIso_symm_apply [Nontrivial A]
    (x : WithTop {c : InvLatticeCon A // c.IsZeroCon}) :
    (bzLatticeConOrderIso A).symm x = bzLatticeConOfWithTop x := rfl

variable (A) in
/-- For any nontrivial antiortholattice $A$,
$|\mathrm{Con}_{\mathbb{BZL}}(A)| = |\mathrm{Con}_{\mathbb{I}0}(A)| + 1$. -/
theorem card_bzLatticeCon [Nontrivial A] :
    #(BZLatticeCon A) = #{c : InvLatticeCon A // c.IsZeroCon} + 1 :=
  (Cardinal.mk_congr (bzLatticeConOrderIso A).toEquiv).trans Cardinal.mk_option

end Antiortholattice

end BZLatticeCongruences
