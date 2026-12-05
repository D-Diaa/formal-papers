module

public import Mathlib.Order.Ideal
public import Mathlib.Order.CompleteBooleanAlgebra
public import Mathlib.Order.CompactlyGenerated.Basic
public import Mathlib.Order.Hom.Lattice

import PaperLib.Order.Lattice.Neutral
import PaperLib.Order.Lattice.FilterIdeal
import PaperLib.Order.Semilattice.Subfit
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Set.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Order.Basic
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.Bounds.Defs
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Order.CompleteLattice.Defs
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Directed
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.Lattice.Congruence
import Mathlib.Order.ModularLattice
import Mathlib.Order.Notation
import Mathlib.Order.UpperLower.Basic
import Mathlib.Order.UpperLower.Principal

/-!
# Grätzer–Schmidt Standard, Distributive, and Neutral Ideals, Congruences, and Ideal Frames

This module formalizes the Grätzer–Schmidt hierarchy of ideals in arbitrary lattices and the
algebraic coherent frame structure of the ideal lattice of a bounded distributive lattice:

1. **Grätzer–Schmidt ideal hierarchy (`[Lattice L]`)**:
   - Defines `IsDistributiveLatticeIdeal`, `IsStandardLatticeIdeal`,
     `IsDuallyStandardLatticeIdeal`, and `IsNeutralLatticeIdeal` on `Order.Ideal L`, together
     with `_def` / `@[simp, grind =] _iff` APIs, closure properties (`⊤`, `⊥`, distributive
     lattices, meets/joins of neutral ideals, joins of standard ideals), cancellation, the
     implication chain
     `IsNeutralLatticeIdeal → IsStandardLatticeIdeal → IsDistributiveLatticeIdeal`,
     `isNeutralLatticeIdeal_iff_standard_and_duallyStandard`,
     `isNeutralLatticeIdeal_iff_latticeEmbedding`, and Grätzer's elementwise characterization
     `isStandardLatticeIdeal_iff_elementwise`.
2. **Grätzer–Schmidt congruence kernel (`grätzerSchmidt_standardIdeal_congrKernel`)**:
   - Defines `IsLatticeCongr` and `standardIdealRel I`, and proves
     `IsStandardLatticeIdeal I ↔ IsLatticeCongr (standardIdealRel I)` together with the
     `[OrderBot L]` reformulation, identification of `I` as a congruence class, and minimality
     among lattice congruences collapsing `I`.
3. **Pentagon separation witnesses (`PentagonLattice`)**:
   - Constructs the five-element non-modular pentagon lattice $N_5$ and proves strict separation
     witnesses showing `Neutral ⊊ Standard ⊊ Distributive ⊊ All Ideals`, alongside nontrivial
     neutral ideal witnesses on `Fin 3` and `Bool × Bool`.
4. **Ideal frame of a distributive lattice (`distributiveLattice_idealLattice_frame`)**:
   - Characterizes `sSup` in `Order.Ideal L`, proves the infinite frame distributive law
     `inf_sSup_ideal_eq`, constructs the non-instance `idealFrame`, characterizes compact ideals
     as principal ideals (`isCompactElement_ideal_iff_principal`), proves
     `isCompactlyGenerated_ideal` and coherence (`isCompactElement_ideal_inf`,
     `isCompactElement_ideal_top`), and packages `distributiveLattice_idealLattice_frame` with
     concrete `Fin 3` and `Bool` witnesses.

## Main declarations

- `Order.DavisBekicPriestley.IsDistributiveLatticeIdeal`,
  `Order.DavisBekicPriestley.IsStandardLatticeIdeal`,
  `Order.DavisBekicPriestley.IsDuallyStandardLatticeIdeal`,
  `Order.DavisBekicPriestley.IsNeutralLatticeIdeal`: Grätzer–Schmidt ideal classes and API.
- `Order.DavisBekicPriestley.isNeutralLatticeIdeal_iff_standard_and_duallyStandard`,
  `Order.DavisBekicPriestley.isNeutralLatticeIdeal_iff_latticeEmbedding`,
  `Order.DavisBekicPriestley.isStandardLatticeIdeal_iff_elementwise`: characterizations.
- `Order.DavisBekicPriestley.IsLatticeCongr`,
  `Order.DavisBekicPriestley.standardIdealRel`,
  `Order.DavisBekicPriestley.grätzerSchmidt_standardIdeal_congrKernel`: congruence kernel
  theorem and minimality.
- `Order.DavisBekicPriestley.PentagonLattice`: explicit $N_5$ separation witnesses.
- `Order.DavisBekicPriestley.idealFrame`,
  `Order.DavisBekicPriestley.isCompactElement_ideal_iff_principal`,
  `Order.DavisBekicPriestley.distributiveLattice_idealLattice_frame`: algebraic coherent frame
  of ideals of a distributive lattice.
-/

public section

namespace Order.DavisBekicPriestley

section Hierarchy

variable {L : Type*} [Lattice L]

/-- An ideal `I` of a lattice `L` is *distributive* if `I ⊔ ·` distributes over binary meets in
`Order.Ideal L`. -/
def IsDistributiveLatticeIdeal (I : Order.Ideal L) : Prop :=
  ∀ J K : Order.Ideal L, I ⊔ (J ⊓ K) = (I ⊔ J) ⊓ (I ⊔ K)

/-- Characterization of `IsDistributiveLatticeIdeal`. -/
@[simp, grind =]
theorem isDistributiveLatticeIdeal_iff {I : Order.Ideal L} :
    IsDistributiveLatticeIdeal I ↔
      ∀ J K : Order.Ideal L, I ⊔ (J ⊓ K) = (I ⊔ J) ⊓ (I ⊔ K) :=
  Iff.rfl

/-- Unfolding equation for `IsDistributiveLatticeIdeal`. -/
theorem isDistributiveLatticeIdeal_def :
    (IsDistributiveLatticeIdeal : Order.Ideal L → Prop) =
      fun I ↦ ∀ J K : Order.Ideal L, I ⊔ (J ⊓ K) = (I ⊔ J) ⊓ (I ⊔ K) := by
  funext I
  exact propext isDistributiveLatticeIdeal_iff

/-- An ideal `I` of a lattice `L` is *standard* (Grätzer–Schmidt Definition 254) if
`J ⊓ (I ⊔ K) = (J ⊓ I) ⊔ (J ⊓ K)` for all ideals `J, K : Order.Ideal L`. -/
def IsStandardLatticeIdeal (I : Order.Ideal L) : Prop :=
  ∀ J K : Order.Ideal L, J ⊓ (I ⊔ K) = (J ⊓ I) ⊔ (J ⊓ K)

/-- Characterization of `IsStandardLatticeIdeal`. -/
@[simp, grind =]
theorem isStandardLatticeIdeal_iff {I : Order.Ideal L} :
    IsStandardLatticeIdeal I ↔
      ∀ J K : Order.Ideal L, J ⊓ (I ⊔ K) = (J ⊓ I) ⊔ (J ⊓ K) :=
  Iff.rfl

/-- Unfolding equation for `IsStandardLatticeIdeal`. -/
theorem isStandardLatticeIdeal_def :
    (IsStandardLatticeIdeal : Order.Ideal L → Prop) =
      fun I ↦ ∀ J K : Order.Ideal L, J ⊓ (I ⊔ K) = (J ⊓ I) ⊔ (J ⊓ K) := by
  funext I
  exact propext isStandardLatticeIdeal_iff

/-- An ideal `I` of a lattice `L` is *dually standard* if
`J ⊔ (I ⊓ K) = (J ⊔ I) ⊓ (J ⊔ K)` for all ideals `J, K : Order.Ideal L`. -/
def IsDuallyStandardLatticeIdeal (I : Order.Ideal L) : Prop :=
  ∀ J K : Order.Ideal L, J ⊔ (I ⊓ K) = (J ⊔ I) ⊓ (J ⊔ K)

/-- Characterization of `IsDuallyStandardLatticeIdeal`. -/
@[simp, grind =]
theorem isDuallyStandardLatticeIdeal_iff {I : Order.Ideal L} :
    IsDuallyStandardLatticeIdeal I ↔
      ∀ J K : Order.Ideal L, J ⊔ (I ⊓ K) = (J ⊔ I) ⊓ (J ⊔ K) :=
  Iff.rfl

/-- Unfolding equation for `IsDuallyStandardLatticeIdeal`. -/
theorem isDuallyStandardLatticeIdeal_def :
    (IsDuallyStandardLatticeIdeal : Order.Ideal L → Prop) =
      fun I ↦ ∀ J K : Order.Ideal L, J ⊔ (I ⊓ K) = (J ⊔ I) ⊓ (J ⊔ K) := by
  funext I
  exact propext isDuallyStandardLatticeIdeal_iff

/-- An ideal `I` of a lattice `L` is *neutral* if it satisfies the symmetric median distributive
triple identity `(I ⊓ J) ⊔ (J ⊓ K) ⊔ (K ⊓ I) = (I ⊔ J) ⊓ (J ⊔ K) ⊓ (K ⊔ I)` for all ideals
`J, K : Order.Ideal L`. -/
def IsNeutralLatticeIdeal (I : Order.Ideal L) : Prop :=
  ∀ J K : Order.Ideal L,
    (I ⊓ J) ⊔ (J ⊓ K) ⊔ (K ⊓ I) = (I ⊔ J) ⊓ (J ⊔ K) ⊓ (K ⊔ I)

/-- Characterization of `IsNeutralLatticeIdeal`. -/
@[simp, grind =]
theorem isNeutralLatticeIdeal_iff {I : Order.Ideal L} :
    IsNeutralLatticeIdeal I ↔
      ∀ J K : Order.Ideal L,
        (I ⊓ J) ⊔ (J ⊓ K) ⊔ (K ⊓ I) = (I ⊔ J) ⊓ (J ⊔ K) ⊓ (K ⊔ I) :=
  Iff.rfl

/-- Unfolding equation for `IsNeutralLatticeIdeal`. -/
theorem isNeutralLatticeIdeal_def :
    (IsNeutralLatticeIdeal : Order.Ideal L → Prop) =
      fun I ↦ ∀ J K : Order.Ideal L,
        (I ⊓ J) ⊔ (J ⊓ K) ⊔ (K ⊓ I) = (I ⊔ J) ⊓ (J ⊔ K) ⊓ (K ⊔ I) := by
  funext I
  exact propext isNeutralLatticeIdeal_iff

private lemma isNeutralLatticeIdeal_iff_orderIsNeutral {I : Order.Ideal L} :
    IsNeutralLatticeIdeal I ↔ Order.IsNeutral I := by
  rw [isNeutralLatticeIdeal_iff, Order.isNeutral_iff_gratzer]
  constructor
  · intro h J K
    calc (I ⊓ J) ⊔ (I ⊓ K) ⊔ (J ⊓ K)
        = (I ⊓ J) ⊔ (J ⊓ K) ⊔ (K ⊓ I) := by
          rw [sup_assoc, sup_comm (I ⊓ K) (J ⊓ K), inf_comm I K, ← sup_assoc]
      _ = (I ⊔ J) ⊓ (J ⊔ K) ⊓ (K ⊔ I) := h J K
      _ = (I ⊔ J) ⊓ (I ⊔ K) ⊓ (J ⊔ K) := by
          rw [inf_assoc, inf_comm (J ⊔ K) (K ⊔ I), sup_comm K I, ← inf_assoc]
  · intro h J K
    calc (I ⊓ J) ⊔ (J ⊓ K) ⊔ (K ⊓ I)
        = (I ⊓ J) ⊔ (I ⊓ K) ⊔ (J ⊓ K) := by
          rw [sup_assoc, sup_comm (J ⊓ K) (K ⊓ I), inf_comm K I, ← sup_assoc]
      _ = (I ⊔ J) ⊓ (I ⊔ K) ⊓ (J ⊔ K) := h J K
      _ = (I ⊔ J) ⊓ (J ⊔ K) ⊓ (K ⊔ I) := by
          rw [inf_assoc, inf_comm (I ⊔ K) (J ⊔ K), sup_comm I K, ← inf_assoc]

/-- Birkhoff–Grätzer characterization of neutral ideals via distributivity of `I ⊓ ·` and `I ⊔ ·`
and injectivity of `J ↦ (I ⊓ J, I ⊔ J)`. -/
theorem isNeutralLatticeIdeal_iff_distrib_and_injective {I : Order.Ideal L} :
    IsNeutralLatticeIdeal I ↔
      (∀ J K : Order.Ideal L, I ⊓ (J ⊔ K) = (I ⊓ J) ⊔ (I ⊓ K)) ∧
      (∀ J K : Order.Ideal L, I ⊔ (J ⊓ K) = (I ⊔ J) ⊓ (I ⊔ K)) ∧
      Function.Injective (fun J : Order.Ideal L ↦ (I ⊓ J, I ⊔ J)) :=
  isNeutralLatticeIdeal_iff_orderIsNeutral.trans Order.isNeutral_iff_distrib_and_injective

/-- For a neutral ideal `I`, `I ⊓ ·` distributes over binary ideal joins. -/
theorem IsNeutralLatticeIdeal.inf_sup {I : Order.Ideal L} (hI : IsNeutralLatticeIdeal I)
    (J K : Order.Ideal L) : I ⊓ (J ⊔ K) = (I ⊓ J) ⊔ (I ⊓ K) :=
  (isNeutralLatticeIdeal_iff_orderIsNeutral.mp hI).inf_sup J K

/-- For a neutral ideal `I`, `I ⊔ ·` distributes over binary ideal meets. -/
theorem IsNeutralLatticeIdeal.sup_inf {I : Order.Ideal L} (hI : IsNeutralLatticeIdeal I)
    (J K : Order.Ideal L) : I ⊔ (J ⊓ K) = (I ⊔ J) ⊓ (I ⊔ K) :=
  (isNeutralLatticeIdeal_iff_orderIsNeutral.mp hI).sup_inf J K

/-- For a neutral ideal `I`, the pairing `J ↦ (I ⊓ J, I ⊔ J)` is injective. -/
theorem IsNeutralLatticeIdeal.injective_pair {I : Order.Ideal L} (hI : IsNeutralLatticeIdeal I) :
    Function.Injective (fun J : Order.Ideal L ↦ (I ⊓ J, I ⊔ J)) :=
  (isNeutralLatticeIdeal_iff_orderIsNeutral.mp hI).injective_pair

/-- Every neutral ideal is standard. -/
theorem IsNeutralLatticeIdeal.isStandard {I : Order.Ideal L} (hI : IsNeutralLatticeIdeal I) :
    IsStandardLatticeIdeal I :=
  (isNeutralLatticeIdeal_iff_orderIsNeutral.mp hI).distrib_inf

/-- Every neutral ideal is dually standard. -/
theorem IsNeutralLatticeIdeal.isDuallyStandard {I : Order.Ideal L}
    (hI : IsNeutralLatticeIdeal I) : IsDuallyStandardLatticeIdeal I :=
  (isNeutralLatticeIdeal_iff_orderIsNeutral.mp hI).distrib_sup

/-- Every standard ideal is distributive. -/
theorem IsStandardLatticeIdeal.isDistributive {I : Order.Ideal L}
    (hI : IsStandardLatticeIdeal I) : IsDistributiveLatticeIdeal I := by
  intro J K
  symm
  calc (I ⊔ J) ⊓ (I ⊔ K)
      = ((I ⊔ J) ⊓ I) ⊔ ((I ⊔ J) ⊓ K) := hI (I ⊔ J) K
    _ = I ⊔ (K ⊓ (I ⊔ J)) := by
        rw [inf_eq_right.mpr le_sup_left, inf_comm (I ⊔ J) K]
    _ = I ⊔ ((K ⊓ I) ⊔ (K ⊓ J)) := by rw [hI K J]
    _ = (I ⊔ (K ⊓ I)) ⊔ (J ⊓ K) := by rw [← sup_assoc, inf_comm K J]
    _ = I ⊔ (J ⊓ K) := by rw [sup_eq_left.mpr (inf_le_right : K ⊓ I ≤ I)]

/-- Standard ideals satisfy cancellation: if `I ⊓ J = I ⊓ K` and `I ⊔ J = I ⊔ K`, then
`J = K`. -/
theorem IsStandardLatticeIdeal.cancel {I : Order.Ideal L} (hI : IsStandardLatticeIdeal I)
    {J K : Order.Ideal L} (hinf : I ⊓ J = I ⊓ K) (hsup : I ⊔ J = I ⊔ K) : J = K := by
  have le_of : ∀ A B : Order.Ideal L, I ⊓ A = I ⊓ B → I ⊔ A = I ⊔ B → A ≤ B := by
    intro A B hABinf hABsup
    calc A = A ⊓ (I ⊔ A) := (inf_eq_left.mpr le_sup_right).symm
      _ = A ⊓ (I ⊔ B) := by rw [hABsup]
      _ = (A ⊓ I) ⊔ (A ⊓ B) := hI A B
      _ = (I ⊓ B) ⊔ (A ⊓ B) := by rw [inf_comm A I, hABinf]
      _ ≤ B := sup_le inf_le_right inf_le_right
  exact le_antisymm (le_of J K hinf hsup) (le_of K J hinf.symm hsup.symm)

/-- For a dually standard ideal `I`, `I ⊓ ·` distributes over binary ideal joins. -/
theorem IsDuallyStandardLatticeIdeal.inf_sup {I : Order.Ideal L}
    (hI : IsDuallyStandardLatticeIdeal I) (J K : Order.Ideal L) :
    I ⊓ (J ⊔ K) = (I ⊓ J) ⊔ (I ⊓ K) := by
  symm
  calc (I ⊓ J) ⊔ (I ⊓ K)
      = ((I ⊓ J) ⊔ I) ⊓ ((I ⊓ J) ⊔ K) := hI (I ⊓ J) K
    _ = I ⊓ (K ⊔ (I ⊓ J)) := by
        rw [sup_eq_right.mpr inf_le_left, sup_comm (I ⊓ J) K]
    _ = I ⊓ ((K ⊔ I) ⊓ (K ⊔ J)) := by rw [hI K J]
    _ = (I ⊓ (K ⊔ I)) ⊓ (J ⊔ K) := by rw [← inf_assoc, sup_comm K J]
    _ = I ⊓ (J ⊔ K) := by rw [inf_eq_left.mpr (le_sup_right : I ≤ K ⊔ I)]

/-- An ideal `I` is neutral if and only if it is both standard and dually standard. -/
theorem isNeutralLatticeIdeal_iff_standard_and_duallyStandard {I : Order.Ideal L} :
    IsNeutralLatticeIdeal I ↔ IsStandardLatticeIdeal I ∧ IsDuallyStandardLatticeIdeal I := by
  refine ⟨fun h ↦ ⟨h.isStandard, h.isDuallyStandard⟩, fun ⟨hs, hds⟩ ↦ ?_⟩
  rw [isNeutralLatticeIdeal_iff_distrib_and_injective]
  refine ⟨hds.inf_sup, hs.isDistributive, fun J K hJK ↦ ?_⟩
  exact hs.cancel (congr_arg Prod.fst hJK) (congr_arg Prod.snd hJK)

/-- An ideal `I` is neutral if and only if `J ↦ (J ⊓ I, J ⊔ I)` is an injective lattice
homomorphism `Order.Ideal L → Order.Ideal L × Order.Ideal L`. -/
theorem isNeutralLatticeIdeal_iff_latticeEmbedding {I : Order.Ideal L} :
    IsNeutralLatticeIdeal I ↔
      ∃ φ : LatticeHom (Order.Ideal L) (Order.Ideal L × Order.Ideal L),
        (∀ J : Order.Ideal L, φ J = (J ⊓ I, J ⊔ I)) ∧ Function.Injective φ := by
  constructor
  · intro hI
    refine ⟨{
      toFun := fun J ↦ (J ⊓ I, J ⊔ I)
      map_sup' := fun J K ↦ Prod.ext
        (by
          change (J ⊔ K) ⊓ I = (J ⊓ I) ⊔ (K ⊓ I)
          rw [inf_comm (J ⊔ K) I, hI.inf_sup, inf_comm I J, inf_comm I K])
        (by
          change (J ⊔ K) ⊔ I = (J ⊔ I) ⊔ (K ⊔ I)
          calc (J ⊔ K) ⊔ I = (J ⊔ K) ⊔ (I ⊔ I) := by rw [sup_idem]
            _ = (J ⊔ I) ⊔ (K ⊔ I) := sup_sup_sup_comm J K I I)
      map_inf' := fun J K ↦ Prod.ext
        (by
          change (J ⊓ K) ⊓ I = (J ⊓ I) ⊓ (K ⊓ I)
          calc (J ⊓ K) ⊓ I = (J ⊓ K) ⊓ (I ⊓ I) := by rw [inf_idem]
            _ = (J ⊓ I) ⊓ (K ⊓ I) := inf_inf_inf_comm J K I I)
        (by
          change (J ⊓ K) ⊔ I = (J ⊔ I) ⊓ (K ⊔ I)
          rw [sup_comm (J ⊓ K) I, hI.sup_inf, sup_comm I J, sup_comm I K])
    }, fun _ ↦ rfl, fun J K hJK ↦ ?_⟩
    apply hI.injective_pair
    have h1 : J ⊓ I = K ⊓ I := congr_arg Prod.fst hJK
    have h2 : J ⊔ I = K ⊔ I := congr_arg Prod.snd hJK
    dsimp only
    exact Prod.ext (by rw [inf_comm I J, inf_comm I K, h1])
      (by rw [sup_comm I J, sup_comm I K, h2])
  · rintro ⟨φ, hφ, hinj⟩
    rw [isNeutralLatticeIdeal_iff_distrib_and_injective]
    refine ⟨fun J K ↦ ?_, fun J K ↦ ?_, fun J K hJK ↦ ?_⟩
    · have hsup := congr_arg Prod.fst (φ.map_sup' J K)
      change (φ (J ⊔ K)).1 = (φ J ⊔ φ K).1 at hsup
      rw [hφ (J ⊔ K), hφ J, hφ K] at hsup
      dsimp only at hsup
      rw [inf_comm I (J ⊔ K), inf_comm I J, inf_comm I K]
      exact hsup
    · have hinf := congr_arg Prod.snd (φ.map_inf' J K)
      change (φ (J ⊓ K)).2 = (φ J ⊓ φ K).2 at hinf
      rw [hφ (J ⊓ K), hφ J, hφ K] at hinf
      dsimp only at hinf
      rw [sup_comm I (J ⊓ K), sup_comm I J, sup_comm I K]
      exact hinf
    · apply hinj
      rw [hφ J, hφ K]
      have h1 : I ⊓ J = I ⊓ K := congr_arg Prod.fst hJK
      have h2 : I ⊔ J = I ⊔ K := congr_arg Prod.snd hJK
      exact Prod.ext (by rw [inf_comm J I, inf_comm K I, h1])
        (by rw [sup_comm J I, sup_comm K I, h2])

/-- The top ideal `⊤` is neutral whenever `L` is nonempty. -/
theorem isNeutralLatticeIdeal_top [Nonempty L] :
    IsNeutralLatticeIdeal (⊤ : Order.Ideal L) :=
  isNeutralLatticeIdeal_iff_orderIsNeutral.mpr Order.isNeutral_top

/-- The top ideal `⊤` is standard whenever `L` is nonempty. -/
theorem isStandardLatticeIdeal_top [Nonempty L] :
    IsStandardLatticeIdeal (⊤ : Order.Ideal L) :=
  (isNeutralLatticeIdeal_top (L := L)).isStandard

/-- The top ideal `⊤` is dually standard whenever `L` is nonempty. -/
theorem isDuallyStandardLatticeIdeal_top [Nonempty L] :
    IsDuallyStandardLatticeIdeal (⊤ : Order.Ideal L) :=
  (isNeutralLatticeIdeal_top (L := L)).isDuallyStandard

/-- The top ideal `⊤` is distributive whenever `L` is nonempty. -/
theorem isDistributiveLatticeIdeal_top [Nonempty L] :
    IsDistributiveLatticeIdeal (⊤ : Order.Ideal L) :=
  (isStandardLatticeIdeal_top (L := L)).isDistributive

/-- The bottom ideal `⊥` is neutral when `L` has a bottom element. -/
theorem isNeutralLatticeIdeal_bot [OrderBot L] :
    IsNeutralLatticeIdeal (⊥ : Order.Ideal L) :=
  isNeutralLatticeIdeal_iff_orderIsNeutral.mpr Order.isNeutral_bot

/-- The bottom ideal `⊥` is standard when `L` has a bottom element. -/
theorem isStandardLatticeIdeal_bot [OrderBot L] :
    IsStandardLatticeIdeal (⊥ : Order.Ideal L) :=
  (isNeutralLatticeIdeal_bot (L := L)).isStandard

/-- The bottom ideal `⊥` is dually standard when `L` has a bottom element. -/
theorem isDuallyStandardLatticeIdeal_bot [OrderBot L] :
    IsDuallyStandardLatticeIdeal (⊥ : Order.Ideal L) :=
  (isNeutralLatticeIdeal_bot (L := L)).isDuallyStandard

/-- The bottom ideal `⊥` is distributive when `L` has a bottom element. -/
theorem isDistributiveLatticeIdeal_bot [OrderBot L] :
    IsDistributiveLatticeIdeal (⊥ : Order.Ideal L) :=
  (isStandardLatticeIdeal_bot (L := L)).isDistributive

/-- The meet of two neutral ideals is neutral. -/
theorem IsNeutralLatticeIdeal.inf {I J : Order.Ideal L} (hI : IsNeutralLatticeIdeal I)
    (hJ : IsNeutralLatticeIdeal J) : IsNeutralLatticeIdeal (I ⊓ J) :=
  isNeutralLatticeIdeal_iff_orderIsNeutral.mpr
    ((isNeutralLatticeIdeal_iff_orderIsNeutral.mp hI).inf
      (isNeutralLatticeIdeal_iff_orderIsNeutral.mp hJ))

/-- The join of two neutral ideals is neutral. -/
theorem IsNeutralLatticeIdeal.sup {I J : Order.Ideal L} (hI : IsNeutralLatticeIdeal I)
    (hJ : IsNeutralLatticeIdeal J) : IsNeutralLatticeIdeal (I ⊔ J) :=
  isNeutralLatticeIdeal_iff_orderIsNeutral.mpr
    ((isNeutralLatticeIdeal_iff_orderIsNeutral.mp hI).sup
      (isNeutralLatticeIdeal_iff_orderIsNeutral.mp hJ))

private lemma principal_inf_principal (x y : L) :
    Order.Ideal.principal x ⊓ Order.Ideal.principal y = Order.Ideal.principal (x ⊓ y) := by
  ext z
  change z ∈ Order.Ideal.principal x ⊓ Order.Ideal.principal y ↔ z ∈ Order.Ideal.principal (x ⊓ y)
  simp only [Order.Ideal.mem_inf, Order.Ideal.mem_principal, le_inf_iff]

/-- Grätzer's elementwise characterization of standard ideals (Grätzer, Lemma 258): `I` is
standard if and only if `x ≤ y ⊔ i` with `i ∈ I` implies `x ≤ y` or `x = (x ⊓ y) ⊔ i'` for some
`i' ∈ I`. -/
theorem isStandardLatticeIdeal_iff_elementwise {I : Order.Ideal L} :
    IsStandardLatticeIdeal I ↔
      ∀ x y : L, ∀ i ∈ I, x ≤ y ⊔ i → x ≤ y ∨ ∃ i' ∈ I, x = (x ⊓ y) ⊔ i' := by
  constructor
  · intro hI x y i hi hxy
    have hxJ : x ∈ Order.Ideal.principal x ⊓ (I ⊔ Order.Ideal.principal y) := by
      refine ⟨Order.Ideal.mem_principal_self, i, hi, y, Order.Ideal.mem_principal_self, ?_⟩
      exact hxy.trans_eq (sup_comm y i)
    rw [hI (Order.Ideal.principal x) (Order.Ideal.principal y), Order.Ideal.mem_sup] at hxJ
    obtain ⟨u, hu, v, hv, hxu⟩ := hxJ
    rw [Order.Ideal.mem_inf, Order.Ideal.mem_principal] at hu hv
    have hle : x ≤ (x ⊓ y) ⊔ u :=
      hxu.trans (sup_le le_sup_right ((le_inf hv.1 hv.2).trans le_sup_left))
    have hge : (x ⊓ y) ⊔ u ≤ x := sup_le inf_le_left hu.1
    exact Or.inr ⟨u, hu.2, le_antisymm hle hge⟩
  · intro h J K
    refine le_antisymm ?_ (le_inf (sup_le inf_le_left inf_le_left)
      (sup_le (inf_le_right.trans le_sup_left) (inf_le_right.trans le_sup_right)))
    intro x hx
    rcases hx with ⟨hxJ, hxIK⟩
    change x ∈ I ⊔ K at hxIK
    rw [Order.Ideal.mem_sup] at hxIK
    obtain ⟨i, hi, y, hy, hxy⟩ := hxIK
    rw [sup_comm i y] at hxy
    rcases h x y i hi hxy with hle | ⟨i', hi', hxeq⟩
    · exact Order.Ideal.mem_of_mem_of_le (⟨hxJ, K.lower hle hy⟩ : x ∈ J ⊓ K) le_sup_right
    · have hi'J : i' ∈ J := J.lower (hxeq ▸ le_sup_right) hxJ
      have hxyJ : x ⊓ y ∈ J := J.lower inf_le_left hxJ
      have hxyK : x ⊓ y ∈ K := K.lower inf_le_right hy
      change x ∈ (J ⊓ I) ⊔ (J ⊓ K)
      rw [Order.Ideal.mem_sup]
      exact ⟨i', ⟨hi'J, hi'⟩, x ⊓ y, ⟨hxyJ, hxyK⟩, (hxeq.trans (sup_comm (x ⊓ y) i')).le⟩

/-- Elementwise characterization of standard ideals in a lattice with bottom element. -/
theorem isStandardLatticeIdeal_iff_elementwise_of_orderBot [OrderBot L] {I : Order.Ideal L} :
    IsStandardLatticeIdeal I ↔
      ∀ x y : L, ∀ i ∈ I, x ≤ y ⊔ i → ∃ i' ∈ I, x = (x ⊓ y) ⊔ i' := by
  rw [isStandardLatticeIdeal_iff_elementwise]
  refine ⟨fun h x y i hi hxy ↦ ?_, fun h x y i hi hxy ↦ Or.inr (h x y i hi hxy)⟩
  rcases h x y i hi hxy with hle | hex
  · exact ⟨⊥, I.bot_mem, by rw [inf_eq_left.mpr hle, sup_bot_eq]⟩
  · exact hex

/-- The join of two standard ideals is standard. -/
theorem IsStandardLatticeIdeal.sup {I₁ I₂ : Order.Ideal L}
    (h₁ : IsStandardLatticeIdeal I₁) (h₂ : IsStandardLatticeIdeal I₂) :
    IsStandardLatticeIdeal (I₁ ⊔ I₂) := by
  rw [isStandardLatticeIdeal_iff_elementwise] at h₁ h₂ ⊢
  intro x y i hi hxy
  rw [Order.Ideal.mem_sup] at hi
  obtain ⟨i₁, hi₁, i₂, hi₂, hii⟩ := hi
  have hxy' : x ≤ (y ⊔ i₁) ⊔ i₂ := hxy.trans (by
    rw [sup_assoc]
    exact sup_le_sup_left hii y)
  rcases h₂ x (y ⊔ i₁) i₂ hi₂ hxy' with h1 | ⟨i₂', hi₂', hx2⟩
  · rcases h₁ x y i₁ hi₁ h1 with hle | ⟨i₁', hi₁', hx1⟩
    · exact Or.inl hle
    · exact Or.inr ⟨i₁', Order.Ideal.mem_of_mem_of_le hi₁' le_sup_left, hx1⟩
  · have hz_le : x ⊓ (y ⊔ i₁) ≤ y ⊔ i₁ := inf_le_right
    rcases h₁ (x ⊓ (y ⊔ i₁)) y i₁ hi₁ hz_le with hle | ⟨i₁', hi₁', hz1⟩
    · have hsub : x ⊓ (y ⊔ i₁) ≤ x ⊓ y := le_inf inf_le_left hle
      have hxle : x ≤ (x ⊓ y) ⊔ i₂' :=
        calc x = (x ⊓ (y ⊔ i₁)) ⊔ i₂' := hx2
          _ ≤ (x ⊓ y) ⊔ i₂' := sup_le_sup_right hsub i₂'
      have hxge : (x ⊓ y) ⊔ i₂' ≤ x := sup_le inf_le_left (hx2 ▸ le_sup_right)
      exact Or.inr ⟨i₂', Order.Ideal.mem_of_mem_of_le hi₂' le_sup_right, le_antisymm hxle hxge⟩
    · refine Or.inr ⟨i₁' ⊔ i₂', ⟨i₁', hi₁', i₂', hi₂', le_rfl⟩, ?_⟩
      have h1 : (x ⊓ (y ⊔ i₁)) ⊓ y ≤ x ⊓ y := inf_le_inf_right y inf_le_left
      have h2 : i₁' ≤ x := (hz1 ▸ le_sup_right : i₁' ≤ x ⊓ (y ⊔ i₁)).trans inf_le_left
      have h3 : i₂' ≤ x := hx2 ▸ le_sup_right
      have hxle : x ≤ (x ⊓ y) ⊔ (i₁' ⊔ i₂') := by
        calc x = (x ⊓ (y ⊔ i₁)) ⊔ i₂' := hx2
          _ = (((x ⊓ (y ⊔ i₁)) ⊓ y ⊔ i₁')) ⊔ i₂' := by nth_rw 1 [hz1]
          _ = (x ⊓ (y ⊔ i₁)) ⊓ y ⊔ (i₁' ⊔ i₂') := sup_assoc _ _ _
          _ ≤ (x ⊓ y) ⊔ (i₁' ⊔ i₂') := sup_le_sup_right h1 _
      exact le_antisymm hxle (sup_le inf_le_left (sup_le h2 h3))

end Hierarchy

section DistribHierarchy

variable {L : Type*} [DistribLattice L]

/-- Every ideal of a distributive lattice is neutral. -/
theorem isNeutralLatticeIdeal_of_distribLattice (I : Order.Ideal L) :
    IsNeutralLatticeIdeal I := by
  apply isNeutralLatticeIdeal_iff_orderIsNeutral.mpr
  rw [Order.isNeutral_iff_distrib_and_injective]
  refine ⟨fun A B ↦ ?_, fun A B ↦ ?_, fun A B hAB ↦ ?_⟩
  · ext x
    change x ∈ I ⊓ (A ⊔ B) ↔ x ∈ (I ⊓ A) ⊔ (I ⊓ B)
    simp only [Order.Ideal.mem_inf, Order.Ideal.mem_sup]
    constructor
    · rintro ⟨hxI, a, ha, b, hb, hxa⟩
      obtain ⟨a', ha', b', hb', rfl⟩ := Order.Ideal.eq_sup_of_le_sup ha hb hxa
      exact ⟨a', ⟨I.lower le_sup_left hxI, ha'⟩, b', ⟨I.lower le_sup_right hxI, hb'⟩, le_rfl⟩
    · rintro ⟨u, ⟨huI, huA⟩, v, ⟨hvI, hvB⟩, hxu⟩
      exact ⟨I.lower hxu (I.sup_mem huI hvI), u, huA, v, hvB, hxu⟩
  · ext x
    change x ∈ I ⊔ (A ⊓ B) ↔ x ∈ (I ⊔ A) ⊓ (I ⊔ B)
    simp only [Order.Ideal.mem_sup, Order.Ideal.mem_inf]
    constructor
    · rintro ⟨i, hi, j, ⟨hjA, hjB⟩, hxj⟩
      exact ⟨⟨i, hi, j, hjA, hxj⟩, ⟨i, hi, j, hjB, hxj⟩⟩
    · rintro ⟨⟨i₁, hi₁, a, ha, hxa⟩, ⟨i₂, hi₂, b, hb, hxb⟩⟩
      refine ⟨i₁ ⊔ i₂, I.sup_mem hi₁ hi₂, a ⊓ b,
        ⟨A.lower inf_le_left ha, B.lower inf_le_right hb⟩, ?_⟩
      calc x ≤ (i₁ ⊔ a) ⊓ (i₂ ⊔ b) := le_inf hxa hxb
        _ ≤ ((i₁ ⊔ i₂) ⊔ a) ⊓ ((i₁ ⊔ i₂) ⊔ b) :=
            inf_le_inf (sup_le_sup_right le_sup_left a) (sup_le_sup_right le_sup_right b)
        _ = (i₁ ⊔ i₂) ⊔ (a ⊓ b) := (sup_inf_left (i₁ ⊔ i₂) a b).symm
  · have hinf : I ⊓ A = I ⊓ B := congr_arg Prod.fst hAB
    have hsup : I ⊔ A = I ⊔ B := congr_arg Prod.snd hAB
    have le_of : ∀ X Y : Order.Ideal L, I ⊓ X = I ⊓ Y → I ⊔ X = I ⊔ Y → X ≤ Y := by
      intro X Y hXYinf hXYsup x hx
      have hx_sup : x ∈ I ⊔ Y := hXYsup ▸ Order.Ideal.mem_of_mem_of_le hx le_sup_right
      rw [Order.Ideal.mem_sup] at hx_sup
      obtain ⟨i, hi, y, hy, hxy⟩ := hx_sup
      have hxi : x ⊓ i ∈ I ⊓ X := ⟨I.lower inf_le_right hi, X.lower inf_le_left hx⟩
      have hxiY : x ⊓ i ∈ Y := (hXYinf ▸ hxi).2
      have hxyY : x ⊓ y ∈ Y := Y.lower inf_le_right hy
      have hx_eq : x = (x ⊓ i) ⊔ (x ⊓ y) := by
        calc x = x ⊓ (i ⊔ y) := (inf_eq_left.mpr hxy).symm
          _ = (x ⊓ i) ⊔ (x ⊓ y) := inf_sup_left x i y
      exact hx_eq ▸ Y.sup_mem hxiY hxyY
    exact le_antisymm (le_of A B hinf hsup) (le_of B A hinf.symm hsup.symm)

/-- Every ideal of a distributive lattice is standard. -/
theorem isStandardLatticeIdeal_of_distribLattice (I : Order.Ideal L) :
    IsStandardLatticeIdeal I :=
  (isNeutralLatticeIdeal_of_distribLattice I).isStandard

/-- Every ideal of a distributive lattice is dually standard. -/
theorem isDuallyStandardLatticeIdeal_of_distribLattice (I : Order.Ideal L) :
    IsDuallyStandardLatticeIdeal I :=
  (isNeutralLatticeIdeal_of_distribLattice I).isDuallyStandard

/-- Every ideal of a distributive lattice is distributive. -/
theorem isDistributiveLatticeIdeal_of_distribLattice (I : Order.Ideal L) :
    IsDistributiveLatticeIdeal I :=
  (isStandardLatticeIdeal_of_distribLattice I).isDistributive

end DistribHierarchy

section CongruenceKernel

variable {L : Type*} [Lattice L]

/-- A binary relation `r` on a lattice `L` is a *lattice congruence* if it is an equivalence
relation compatible with both `⊔` and `⊓`. -/
def IsLatticeCongr (r : L → L → Prop) : Prop :=
  Equivalence r ∧
    (∀ a b c d : L, r a b → r c d → r (a ⊔ c) (b ⊔ d)) ∧
    (∀ a b c d : L, r a b → r c d → r (a ⊓ c) (b ⊓ d))

/-- Characterization of `IsLatticeCongr`. -/
@[simp, grind =]
theorem isLatticeCongr_iff {r : L → L → Prop} :
    IsLatticeCongr r ↔
      Equivalence r ∧
        (∀ a b c d : L, r a b → r c d → r (a ⊔ c) (b ⊔ d)) ∧
        (∀ a b c d : L, r a b → r c d → r (a ⊓ c) (b ⊓ d)) :=
  Iff.rfl

/-- Unfolding equation for `IsLatticeCongr`. -/
theorem isLatticeCongr_def :
    (IsLatticeCongr : (L → L → Prop) → Prop) = fun r ↦
      Equivalence r ∧
        (∀ a b c d : L, r a b → r c d → r (a ⊔ c) (b ⊔ d)) ∧
        (∀ a b c d : L, r a b → r c d → r (a ⊓ c) (b ⊓ d)) := by
  funext r
  exact propext isLatticeCongr_iff

/-- The Grätzer–Schmidt relation induced by an ideal `I`: `x ~_I y` holds when `x = y` or
`x ⊔ y = (x ⊓ y) ⊔ i` for some `i ∈ I`. -/
def standardIdealRel (I : Order.Ideal L) (x y : L) : Prop :=
  x = y ∨ ∃ i ∈ I, x ⊔ y = (x ⊓ y) ⊔ i

/-- Characterization of `standardIdealRel`. -/
@[simp, grind =]
theorem standardIdealRel_iff {I : Order.Ideal L} {x y : L} :
    standardIdealRel I x y ↔ x = y ∨ ∃ i ∈ I, x ⊔ y = (x ⊓ y) ⊔ i :=
  Iff.rfl

/-- Unfolding equation for `standardIdealRel`. -/
theorem standardIdealRel_def :
    (standardIdealRel : Order.Ideal L → L → L → Prop) =
      fun I x y ↦ x = y ∨ ∃ i ∈ I, x ⊔ y = (x ⊓ y) ⊔ i := by
  funext I x y
  exact propext standardIdealRel_iff

/-- In a lattice with bottom, `standardIdealRel I x y` simplifies to
`∃ i ∈ I, x ⊔ y = (x ⊓ y) ⊔ i`. -/
theorem standardIdealRel_iff_of_orderBot [OrderBot L] (I : Order.Ideal L) (x y : L) :
    standardIdealRel I x y ↔ ∃ i ∈ I, x ⊔ y = (x ⊓ y) ⊔ i := by
  refine ⟨?_, Or.inr⟩
  rintro (rfl | h)
  · exact ⟨⊥, I.bot_mem, by simp⟩
  · exact h

private lemma standardIdealRel_refl (I : Order.Ideal L) (x : L) :
    standardIdealRel I x x :=
  Or.inl rfl

private lemma standardIdealRel_symm (I : Order.Ideal L) {x y : L}
    (h : standardIdealRel I x y) : standardIdealRel I y x := by
  rcases h with rfl | ⟨i, hi, heq⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨i, hi, by rw [sup_comm, inf_comm, heq]⟩

private lemma standardIdealRel_of_sup_le {I : Order.Ideal L} (hI : IsStandardLatticeIdeal I)
    {x y i : L} (hi : i ∈ I) (hle : x ⊔ y ≤ (x ⊓ y) ⊔ i) : standardIdealRel I x y := by
  have helem := isStandardLatticeIdeal_iff_elementwise.mp hI (x ⊔ y) (x ⊓ y) i hi hle
  rcases helem with hle' | ⟨i', hi', heq⟩
  · exact Or.inl (le_antisymm (le_sup_left.trans (hle'.trans inf_le_right))
      (le_sup_right.trans (hle'.trans inf_le_left)))
  · have hinf : (x ⊔ y) ⊓ (x ⊓ y) = x ⊓ y := inf_eq_right.mpr (inf_le_left.trans le_sup_left)
    rw [hinf] at heq
    exact Or.inr ⟨i', hi', heq⟩

private lemma standardIdealRel_inf_right {I : Order.Ideal L} (hI : IsStandardLatticeIdeal I)
    {a b c : L} (hab : standardIdealRel I a b) : standardIdealRel I (a ⊓ c) (b ⊓ c) := by
  rcases hab with rfl | ⟨i, hi, heq⟩
  · exact standardIdealRel_refl I _
  · let u : L := c ⊓ ((a ⊓ b) ⊔ i)
    have huJ : u ∈ Order.Ideal.principal c := Order.Ideal.mem_principal.mpr inf_le_left
    have huIK : u ∈ I ⊔ Order.Ideal.principal (a ⊓ b) := by
      refine ⟨i, hi, a ⊓ b, Order.Ideal.mem_principal_self, ?_⟩
      exact (inf_le_right : u ≤ (a ⊓ b) ⊔ i).trans_eq (sup_comm (a ⊓ b) i)
    have hu : u ∈ Order.Ideal.principal c ⊓ (I ⊔ Order.Ideal.principal (a ⊓ b)) := ⟨huJ, huIK⟩
    rw [hI (Order.Ideal.principal c) (Order.Ideal.principal (a ⊓ b)), Order.Ideal.mem_sup] at hu
    obtain ⟨i₁, hi₁, z, hz, huz⟩ := hu
    rw [Order.Ideal.mem_inf, Order.Ideal.mem_principal] at hi₁ hz
    have hle_u : u ≤ ((a ⊓ c) ⊓ (b ⊓ c)) ⊔ i₁ := by
      have hz' : z ≤ (a ⊓ c) ⊓ (b ⊓ c) :=
        le_inf (le_inf (hz.2.trans inf_le_left) hz.1) (le_inf (hz.2.trans inf_le_right) hz.1)
      exact huz.trans (sup_le le_sup_right (hz'.trans le_sup_left))
    have ha_le : a ⊓ c ≤ u := by
      calc a ⊓ c = c ⊓ a := inf_comm a c
        _ ≤ c ⊓ (a ⊔ b) := inf_le_inf_left c le_sup_left
        _ = u := by rw [heq]
    have hb_le : b ⊓ c ≤ u := by
      calc b ⊓ c = c ⊓ b := inf_comm b c
        _ ≤ c ⊓ (a ⊔ b) := inf_le_inf_left c le_sup_right
        _ = u := by rw [heq]
    exact standardIdealRel_of_sup_le hI hi₁.2 ((sup_le ha_le hb_le).trans hle_u)

private lemma standardIdealRel_trans {I : Order.Ideal L} (hI : IsStandardLatticeIdeal I)
    {x y z : L} (hxy : standardIdealRel I x y) (hyz : standardIdealRel I y z) :
    standardIdealRel I x z := by
  rcases hxy with rfl | ⟨i, hi, heq1⟩
  · exact hyz
  · rcases hyz with rfl | ⟨j, hj, heq2⟩
    · exact Or.inr ⟨i, hi, heq1⟩
    · have h1 : standardIdealRel I (y ⊓ x) (z ⊓ x) :=
        standardIdealRel_inf_right hI (Or.inr ⟨j, hj, heq2⟩)
      rw [inf_comm y x, inf_comm z x] at h1
      have hk₁ : ∃ k₁ ∈ I, x ≤ (x ⊓ z) ⊔ k₁ := by
        rcases h1 with heq | ⟨i₁, hi₁, hrel⟩
        · exact ⟨i, hi, le_sup_left.trans (heq1.le.trans (by rw [heq]))⟩
        · have hsub : x ⊓ y ≤ (x ⊓ z) ⊔ i₁ :=
            (le_sup_left : x ⊓ y ≤ (x ⊓ y) ⊔ (x ⊓ z)).trans
              (hrel.le.trans (sup_le_sup_right inf_le_right i₁))
          exact ⟨i₁ ⊔ i, I.sup_mem hi₁ hi,
            (le_sup_left.trans heq1.le).trans (by
              rw [← sup_assoc]
              exact sup_le_sup_right hsub i)⟩
      have h2 : standardIdealRel I (y ⊓ z) (x ⊓ z) :=
        standardIdealRel_inf_right hI (standardIdealRel_symm I (Or.inr ⟨i, hi, heq1⟩))
      have hk₂ : ∃ k₂ ∈ I, z ≤ (x ⊓ z) ⊔ k₂ := by
        rcases h2 with heq | ⟨i₂, hi₂, hrel⟩
        · refine ⟨j, hj, ?_⟩
          calc z ≤ y ⊔ z := le_sup_right
            _ = (y ⊓ z) ⊔ j := heq2
            _ = (x ⊓ z) ⊔ j := by rw [heq]
        · have hsub : y ⊓ z ≤ (x ⊓ z) ⊔ i₂ :=
            (le_sup_left : y ⊓ z ≤ (y ⊓ z) ⊔ (x ⊓ z)).trans
              (hrel.le.trans (sup_le_sup_right inf_le_right i₂))
          exact ⟨i₂ ⊔ j, I.sup_mem hi₂ hj,
            (le_sup_right.trans heq2.le).trans (by
              rw [← sup_assoc]
              exact sup_le_sup_right hsub j)⟩
      obtain ⟨k₁, hk₁I, hxk₁⟩ := hk₁
      obtain ⟨k₂, hk₂I, hzk₂⟩ := hk₂
      have hle : x ⊔ z ≤ (x ⊓ z) ⊔ (k₁ ⊔ k₂) := sup_le
        (hxk₁.trans (sup_le_sup_left le_sup_left _))
        (hzk₂.trans (sup_le_sup_left le_sup_right _))
      exact standardIdealRel_of_sup_le hI (I.sup_mem hk₁I hk₂I) hle

private lemma standardIdealRel_sup_right {I : Order.Ideal L} (hI : IsStandardLatticeIdeal I)
    {a b c : L} (hab : standardIdealRel I a b) : standardIdealRel I (a ⊔ c) (b ⊔ c) := by
  rcases hab with rfl | ⟨i, hi, heq⟩
  · exact standardIdealRel_refl I _
  · have hle : (a ⊔ c) ⊔ (b ⊔ c) ≤ ((a ⊔ c) ⊓ (b ⊔ c)) ⊔ i := by
      calc (a ⊔ c) ⊔ (b ⊔ c)
          = (a ⊔ b) ⊔ c := by rw [sup_sup_sup_comm, sup_idem]
        _ = ((a ⊓ b) ⊔ i) ⊔ c := by rw [heq]
        _ = ((a ⊓ b) ⊔ c) ⊔ i := by rw [sup_assoc, sup_comm i c, ← sup_assoc]
        _ ≤ ((a ⊔ c) ⊓ (b ⊔ c)) ⊔ i := by
            refine sup_le_sup_right (sup_le ?_ (le_inf le_sup_right le_sup_right)) i
            exact le_inf (inf_le_left.trans le_sup_left) (inf_le_right.trans le_sup_left)
    exact standardIdealRel_of_sup_le hI hi hle

/-- A relation satisfying `IsLatticeCongr r` identifies `x` and `y` iff it identifies `x ⊓ y`
and `x ⊔ y`. -/
theorem IsLatticeCongr.inf_sup_iff {r : L → L → Prop} (hr : IsLatticeCongr r) {x y : L} :
    r (x ⊓ y) (x ⊔ y) ↔ r x y :=
  let c : LatticeCon L :=
    { r := r
      iseqv := hr.1
      sup := fun h₁ h₂ ↦ hr.2.1 _ _ _ _ h₁ h₂
      inf := fun h₁ h₂ ↦ hr.2.2 _ _ _ _ h₁ h₂ }
  c.r_inf_sup_iff

/-- **Grätzer–Schmidt Congruence Kernel Theorem**: An ideal `I : Order.Ideal L` is standard if
and only if `standardIdealRel I` is a lattice congruence on `L`. -/
theorem grätzerSchmidt_standardIdeal_congrKernel (I : Order.Ideal L) :
    IsStandardLatticeIdeal I ↔ IsLatticeCongr (standardIdealRel I) := by
  constructor
  · intro hI
    refine ⟨⟨standardIdealRel_refl I, fun h ↦ standardIdealRel_symm I h,
      fun h₁ h₂ ↦ standardIdealRel_trans hI h₁ h₂⟩, ?_, ?_⟩
    · intro a b c d hab hcd
      have h1 : standardIdealRel I (a ⊔ c) (b ⊔ c) := standardIdealRel_sup_right hI hab
      have h2 : standardIdealRel I (b ⊔ c) (b ⊔ d) := by
        rw [sup_comm b c, sup_comm b d]
        exact standardIdealRel_sup_right hI hcd
      exact standardIdealRel_trans hI h1 h2
    · intro a b c d hab hcd
      have h1 : standardIdealRel I (a ⊓ c) (b ⊓ c) := standardIdealRel_inf_right hI hab
      have h2 : standardIdealRel I (b ⊓ c) (b ⊓ d) := by
        rw [inf_comm b c, inf_comm b d]
        exact standardIdealRel_inf_right hI hcd
      exact standardIdealRel_trans hI h1 h2
  · rintro ⟨⟨hrefl, hsymm, _⟩, hsup, hinf⟩
    rw [isStandardLatticeIdeal_iff_elementwise]
    intro x y i hi hxy
    let j : L := (x ⊓ y) ⊓ i
    have hj : j ∈ I := I.lower inf_le_right hi
    have hjle : j ≤ i := inf_le_right
    have hrji : standardIdealRel I j i :=
      Or.inr ⟨i, hi, by rw [inf_eq_left.mpr hjle, sup_eq_right.mpr hjle]⟩
    have hry : standardIdealRel I (y ⊔ j) (y ⊔ i) := hsup y y j i (hrefl y) hrji
    have hyj : y ⊔ j = y := sup_eq_left.mpr (inf_le_left.trans inf_le_right)
    rw [hyj] at hry
    have hrx : standardIdealRel I (x ⊓ y) (x ⊓ (y ⊔ i)) := hinf x x y (y ⊔ i) (hrefl x) hry
    rw [inf_eq_left.mpr hxy] at hrx
    rcases hsymm hrx with heq | ⟨i', hi', heq⟩
    · exact Or.inl (inf_eq_left.mp heq.symm)
    · rw [sup_eq_left.mpr (inf_le_left : x ⊓ y ≤ x),
        inf_eq_right.mpr (inf_le_left : x ⊓ y ≤ x)] at heq
      exact Or.inr ⟨i', hi', heq⟩

/-- `[OrderBot L]` version of `grätzerSchmidt_standardIdeal_congrKernel`: `I` is standard iff
`fun x y ↦ ∃ i ∈ I, x ⊔ y = (x ⊓ y) ⊔ i` is a lattice congruence on `L`. -/
theorem grätzerSchmidt_standardIdeal_congrKernel_bot [OrderBot L] (I : Order.Ideal L) :
    IsStandardLatticeIdeal I ↔ IsLatticeCongr (fun x y : L ↦ ∃ i ∈ I, x ⊔ y = (x ⊓ y) ⊔ i) := by
  rw [grätzerSchmidt_standardIdeal_congrKernel]
  have heqv : (fun x y : L ↦ ∃ i ∈ I, x ⊔ y = (x ⊓ y) ⊔ i) = standardIdealRel I := by
    ext x y
    exact (standardIdealRel_iff_of_orderBot I x y).symm
  rw [heqv]

/-- For any element `i₀ ∈ I`, the `standardIdealRel I`-equivalence class of `i₀` is `I` itself. -/
theorem standardIdealRel_class_eq (I : Order.Ideal L) {i₀ : L} (hi₀ : i₀ ∈ I) :
    {x : L | standardIdealRel I x i₀} = (I : Set L) := by
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rcases hx with rfl | ⟨i, hi, heq⟩
    · exact hi₀
    · have h1 : x ⊓ i₀ ∈ I := I.lower inf_le_right hi₀
      have h2 : (x ⊓ i₀) ⊔ i ∈ I := I.sup_mem h1 hi
      exact I.lower (le_sup_left.trans heq.le) h2
  · exact Or.inr ⟨x ⊔ i₀, I.sup_mem hx hi₀,
      (sup_eq_right.mpr (inf_le_left.trans le_sup_left)).symm⟩

/-- In a lattice with bottom, `{x | standardIdealRel I x ⊥} = I`. -/
theorem standardIdealRel_class_bot [OrderBot L] (I : Order.Ideal L) :
    {x : L | standardIdealRel I x ⊥} = (I : Set L) :=
  standardIdealRel_class_eq I I.bot_mem

/-- `standardIdealRel I` is contained in every lattice congruence collapsing `I`. -/
theorem standardIdealRel_le_of_isLatticeCongr (I : Order.Ideal L) {r : L → L → Prop}
    (hr : IsLatticeCongr r) (hI : ∀ a ∈ I, ∀ b ∈ I, r a b) {x y : L}
    (hxy : standardIdealRel I x y) : r x y := by
  rcases hr with ⟨⟨hrefl, hsymm, htrans⟩, hsup, hinf⟩
  rcases hxy with rfl | ⟨i, hi, heq⟩
  · exact hrefl _
  · let j : L := (x ⊓ y) ⊓ i
    have hj : j ∈ I := I.lower inf_le_right hi
    have hji : r j i := hI j hj i hi
    have h1 : r ((x ⊓ y) ⊔ j) ((x ⊓ y) ⊔ i) := hsup _ _ j i (hrefl _) hji
    have hjle : j ≤ x ⊓ y := inf_le_left
    rw [sup_eq_left.mpr hjle, ← heq] at h1
    have hx : r (x ⊓ y) x := by
      have h2 := hinf (x ⊓ y) (x ⊔ y) x x h1 (hrefl x)
      have h1' : (x ⊓ y) ⊓ x = x ⊓ y := inf_eq_left.mpr inf_le_left
      have h2' : (x ⊔ y) ⊓ x = x := inf_eq_right.mpr le_sup_left
      rwa [h1', h2'] at h2
    have hy : r (x ⊓ y) y := by
      have h2 := hinf (x ⊓ y) (x ⊔ y) y y h1 (hrefl y)
      have h1' : (x ⊓ y) ⊓ y = x ⊓ y := inf_eq_left.mpr inf_le_right
      have h2' : (x ⊔ y) ⊓ y = y := inf_eq_right.mpr le_sup_right
      rwa [h1', h2'] at h2
    exact htrans (hsymm hx) hy

/-- Full Grätzer–Schmidt congruence theorem for a standard ideal `I`: `standardIdealRel I` is a
lattice congruence having `I` as a congruence class and is the smallest lattice congruence
collapsing `I`. -/
theorem grätzerSchmidt_standardIdeal_smallestCongr {I : Order.Ideal L}
    (hI : IsStandardLatticeIdeal I) :
    IsLatticeCongr (standardIdealRel I) ∧
      (∀ i₀ ∈ I, {x : L | standardIdealRel I x i₀} = (I : Set L)) ∧
      (∀ r : L → L → Prop, IsLatticeCongr r → (∀ a ∈ I, ∀ b ∈ I, r a b) →
        ∀ x y : L, standardIdealRel I x y → r x y) :=
  ⟨(grätzerSchmidt_standardIdeal_congrKernel I).mp hI,
    fun _ hi₀ ↦ standardIdealRel_class_eq I hi₀,
    fun _ hr hcol _ _ hxy ↦ standardIdealRel_le_of_isLatticeCongr I hr hcol hxy⟩

end CongruenceKernel

section PentagonWitnesses

/-- The five-element non-modular pentagon lattice $N_5$ with chain `bot < a < b < top` and
complementary element `c` satisfying `bot < c < top`. -/
inductive PentagonLattice : Type
  /-- Bottom element $0$. -/
  | bot : PentagonLattice
  /-- Lower element $a$ of the two-element chain $a < b$. -/
  | a : PentagonLattice
  /-- Upper element $b$ of the two-element chain $a < b$. -/
  | b : PentagonLattice
  /-- Isolated complement $c$ incomparable with $a$ and $b$. -/
  | c : PentagonLattice
  /-- Top element $1$. -/
  | top : PentagonLattice

namespace PentagonLattice

/-- Computable decidable equality on `PentagonLattice`. -/
instance instDecidableEq : DecidableEq PentagonLattice
  | .bot, .bot => isTrue rfl
  | .bot, .a => isFalse (fun h ↦ nomatch h)
  | .bot, .b => isFalse (fun h ↦ nomatch h)
  | .bot, .c => isFalse (fun h ↦ nomatch h)
  | .bot, .top => isFalse (fun h ↦ nomatch h)
  | .a, .bot => isFalse (fun h ↦ nomatch h)
  | .a, .a => isTrue rfl
  | .a, .b => isFalse (fun h ↦ nomatch h)
  | .a, .c => isFalse (fun h ↦ nomatch h)
  | .a, .top => isFalse (fun h ↦ nomatch h)
  | .b, .bot => isFalse (fun h ↦ nomatch h)
  | .b, .a => isFalse (fun h ↦ nomatch h)
  | .b, .b => isTrue rfl
  | .b, .c => isFalse (fun h ↦ nomatch h)
  | .b, .top => isFalse (fun h ↦ nomatch h)
  | .c, .bot => isFalse (fun h ↦ nomatch h)
  | .c, .a => isFalse (fun h ↦ nomatch h)
  | .c, .b => isFalse (fun h ↦ nomatch h)
  | .c, .c => isTrue rfl
  | .c, .top => isFalse (fun h ↦ nomatch h)
  | .top, .bot => isFalse (fun h ↦ nomatch h)
  | .top, .a => isFalse (fun h ↦ nomatch h)
  | .top, .b => isFalse (fun h ↦ nomatch h)
  | .top, .c => isFalse (fun h ↦ nomatch h)
  | .top, .top => isTrue rfl

/-- Boolean order table for `PentagonLattice`. -/
@[expose] def leBool : PentagonLattice → PentagonLattice → Bool
  | .bot, _ => true
  | _, .top => true
  | .a, .a => true
  | .a, .b => true
  | .b, .b => true
  | .c, .c => true
  | _, _ => false

/-- Bottom element of `PentagonLattice`. -/
instance instBot : Bot PentagonLattice := ⟨.bot⟩

/-- Top element of `PentagonLattice`. -/
instance instTop : Top PentagonLattice := ⟨.top⟩

/-- Partial order on `PentagonLattice`. -/
instance instPartialOrder : PartialOrder PentagonLattice where
  le x y := leBool x y = true
  le_refl x := by cases x <;> rfl
  le_trans x y z hxy hyz := by
    cases x <;> cases y <;> cases z <;> simp_all [leBool]
  le_antisymm x y hxy hyx := by
    cases x <;> cases y <;> simp_all [leBool]

/-- Computable decidability of `≤` on `PentagonLattice`. -/
instance instDecidableLE :
    DecidableRel (· ≤ · : PentagonLattice → PentagonLattice → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (leBool x y = true))

/-- Bounded order structure on `PentagonLattice`. -/
instance instBoundedOrder : BoundedOrder PentagonLattice where
  bot := .bot
  bot_le x := by cases x <;> rfl
  top := .top
  le_top x := by cases x <;> rfl

/-- Nontriviality of `PentagonLattice`. -/
instance instNontrivial : Nontrivial PentagonLattice :=
  ⟨⟨.bot, .top, fun h ↦ nomatch h⟩⟩

/-- Join table on `PentagonLattice`. -/
@[expose] def supOp : PentagonLattice → PentagonLattice → PentagonLattice
  | .bot, y => y
  | x, .bot => x
  | .top, _ => .top
  | _, .top => .top
  | .a, .a => .a
  | .a, .b => .b
  | .b, .a => .b
  | .b, .b => .b
  | .c, .c => .c
  | _, _ => .top

/-- Meet table on `PentagonLattice`. -/
@[expose] def infOp : PentagonLattice → PentagonLattice → PentagonLattice
  | .bot, _ => .bot
  | _, .bot => .bot
  | .top, y => y
  | x, .top => x
  | .a, .a => .a
  | .a, .b => .a
  | .b, .a => .a
  | .b, .b => .b
  | .c, .c => .c
  | _, _ => .bot

/-- Lattice structure on `PentagonLattice`. -/
instance instLattice : Lattice PentagonLattice where
  sup := supOp
  le_sup_left x y := by cases x <;> cases y <;> decide
  le_sup_right x y := by cases x <;> cases y <;> decide
  sup_le x y z h₁ h₂ := by cases x <;> cases y <;> cases z <;> simp_all [supOp, LE.le, leBool]
  inf := infOp
  inf_le_left x y := by cases x <;> cases y <;> decide
  inf_le_right x y := by cases x <;> cases y <;> decide
  le_inf x y z h₁ h₂ := by cases x <;> cases y <;> cases z <;> simp_all [infOp, LE.le, leBool]

@[simp] theorem bot_eq : (⊥ : PentagonLattice) = .bot := rfl

@[simp] theorem top_eq : (⊤ : PentagonLattice) = .top := rfl

theorem sup_def (x y : PentagonLattice) : x ⊔ y = supOp x y := rfl

theorem inf_def (x y : PentagonLattice) : x ⊓ y = infOp x y := rfl

private lemma principal_eq_of_mem {I : Order.Ideal PentagonLattice} {x : PentagonLattice}
    (hx : x ∈ I) (hle : ∀ y : PentagonLattice, y ∈ I → y ≤ x) :
    I = Order.Ideal.principal x :=
  Order.Ideal.ext <| Set.ext fun y ↦
    ⟨fun hy ↦ Order.Ideal.mem_principal.mpr (hle y hy),
      fun hy ↦ I.lower (Order.Ideal.mem_principal.mp hy) hx⟩

private theorem ideal_eq_principal (I : Order.Ideal PentagonLattice) :
    ∃ x : PentagonLattice, I = Order.Ideal.principal x := by
  by_cases htop : PentagonLattice.top ∈ I
  · exact ⟨.top, principal_eq_of_mem htop fun _ _ ↦ le_top⟩
  · by_cases hb : PentagonLattice.b ∈ I
    · refine ⟨.b, principal_eq_of_mem hb fun y hy ↦ ?_⟩
      cases y <;> first | decide | exact absurd hy htop | exact absurd (I.sup_mem hb hy) htop
    · by_cases hc : PentagonLattice.c ∈ I
      · refine ⟨.c, principal_eq_of_mem hc fun y hy ↦ ?_⟩
        cases y <;> first
          | decide
          | exact absurd hy htop
          | exact absurd hy hb
          | exact absurd (I.sup_mem hy hc) htop
      · by_cases ha : PentagonLattice.a ∈ I
        · refine ⟨.a, principal_eq_of_mem ha fun y hy ↦ ?_⟩
          cases y <;> first
            | decide
            | exact absurd hy htop
            | exact absurd hy hb
            | exact absurd hy hc
        · refine ⟨.bot, principal_eq_of_mem I.bot_mem fun y hy ↦ ?_⟩
          cases y <;> first
            | decide
            | exact absurd hy htop
            | exact absurd hy hb
            | exact absurd hy hc
            | exact absurd hy ha

end PentagonLattice

/-- `PentagonLattice` is not modular. -/
theorem not_isModularLattice_pentagonLattice : ¬ IsModularLattice PentagonLattice := by
  intro h
  have hmod := h.sup_inf_le_assoc_of_le PentagonLattice.c
    (by decide : PentagonLattice.a ≤ .b)
  exact absurd hmod (by decide)

private lemma principal_inf_principal_eq {M : Type*} [Lattice M] (x y : M) :
    Order.Ideal.principal x ⊓ Order.Ideal.principal y = Order.Ideal.principal (x ⊓ y) :=
  principal_inf_principal x y

/-- In `PentagonLattice`, the principal ideal `(b]` is standard (hence distributive). -/
theorem isStandardLatticeIdeal_pentagon_b :
    IsStandardLatticeIdeal (Order.Ideal.principal PentagonLattice.b) := by
  intro J K
  obtain ⟨y, rfl⟩ := PentagonLattice.ideal_eq_principal J
  obtain ⟨z, rfl⟩ := PentagonLattice.ideal_eq_principal K
  simp only [PaperLib.Order.Ideal.principal_sup_principal, principal_inf_principal_eq]
  congr 1
  cases y <;> cases z <;> decide

/-- In `PentagonLattice`, `(b]` is distributive (as a consequence of being standard). -/
theorem isDistributiveLatticeIdeal_pentagon_b :
    IsDistributiveLatticeIdeal (Order.Ideal.principal PentagonLattice.b) :=
  isStandardLatticeIdeal_pentagon_b.isDistributive

/-- In `PentagonLattice`, `(b]` is not neutral. -/
theorem not_isNeutralLatticeIdeal_pentagon_b :
    ¬ IsNeutralLatticeIdeal (Order.Ideal.principal PentagonLattice.b) := by
  intro h
  have heq := h (Order.Ideal.principal .a) (Order.Ideal.principal .c)
  simp only [PaperLib.Order.Ideal.principal_sup_principal, principal_inf_principal_eq] at heq
  have hinj := Order.Ideal.principal_injective heq
  have hne : (PentagonLattice.b ⊓ .a) ⊔ (.a ⊓ .c) ⊔ (.c ⊓ .b) ≠
      (PentagonLattice.b ⊔ .a) ⊓ (.a ⊔ .c) ⊓ (.c ⊔ .b) := by decide
  exact hne hinj

/-- In `PentagonLattice`, `(c]` is distributive. -/
theorem isDistributiveLatticeIdeal_pentagon_c :
    IsDistributiveLatticeIdeal (Order.Ideal.principal PentagonLattice.c) := by
  intro J K
  obtain ⟨y, rfl⟩ := PentagonLattice.ideal_eq_principal J
  obtain ⟨z, rfl⟩ := PentagonLattice.ideal_eq_principal K
  simp only [PaperLib.Order.Ideal.principal_sup_principal, principal_inf_principal_eq]
  congr 1
  cases y <;> cases z <;> decide

/-- In `PentagonLattice`, `(c]` is not standard. -/
theorem not_isStandardLatticeIdeal_pentagon_c :
    ¬ IsStandardLatticeIdeal (Order.Ideal.principal PentagonLattice.c) := by
  intro h
  have heq := h (Order.Ideal.principal .b) (Order.Ideal.principal .a)
  simp only [PaperLib.Order.Ideal.principal_sup_principal, principal_inf_principal_eq] at heq
  have hinj := Order.Ideal.principal_injective heq
  have hne : PentagonLattice.b ⊓ (.c ⊔ .a) ≠
      (PentagonLattice.b ⊓ .c) ⊔ (PentagonLattice.b ⊓ .a) := by decide
  exact hne hinj

/-- In `PentagonLattice`, `(a]` satisfies `I ⊓ (J ⊔ K) = (I ⊓ J) ⊔ (I ⊓ K)` for all ideals
`J, K`, illustrating why standardness puts `I` on the inside of the join. -/
theorem pentagon_a_inf_sup_eq (J K : Order.Ideal PentagonLattice) :
    Order.Ideal.principal PentagonLattice.a ⊓ (J ⊔ K) =
      (Order.Ideal.principal PentagonLattice.a ⊓ J) ⊔
        (Order.Ideal.principal PentagonLattice.a ⊓ K) := by
  obtain ⟨y, rfl⟩ := PentagonLattice.ideal_eq_principal J
  obtain ⟨z, rfl⟩ := PentagonLattice.ideal_eq_principal K
  simp only [PaperLib.Order.Ideal.principal_sup_principal, principal_inf_principal_eq]
  congr 1
  cases y <;> cases z <;> decide

/-- In `PentagonLattice`, `(a]` is not distributive. -/
theorem not_isDistributiveLatticeIdeal_pentagon_a :
    ¬ IsDistributiveLatticeIdeal (Order.Ideal.principal PentagonLattice.a) := by
  intro h
  have heq := h (Order.Ideal.principal .b) (Order.Ideal.principal .c)
  simp only [PaperLib.Order.Ideal.principal_sup_principal, principal_inf_principal_eq] at heq
  have hinj := Order.Ideal.principal_injective heq
  have hne : PentagonLattice.a ⊔ (.b ⊓ .c) ≠
      (PentagonLattice.a ⊔ .b) ⊓ (PentagonLattice.a ⊔ .c) := by decide
  exact hne hinj

/-- In `PentagonLattice`, `(a]` is not standard. -/
theorem not_isStandardLatticeIdeal_pentagon_a :
    ¬ IsStandardLatticeIdeal (Order.Ideal.principal PentagonLattice.a) :=
  fun h ↦ not_isDistributiveLatticeIdeal_pentagon_a h.isDistributive

/-- In `PentagonLattice`, `standardIdealRel (Order.Ideal.principal .a)` is not a lattice
congruence. -/
theorem not_isLatticeCongr_standardIdealRel_pentagon_a :
    ¬ IsLatticeCongr (standardIdealRel (Order.Ideal.principal PentagonLattice.a)) := by
  rw [← grätzerSchmidt_standardIdeal_congrKernel]
  exact not_isStandardLatticeIdeal_pentagon_a

/-- In `PentagonLattice`, `⊥` is a neutral ideal. -/
theorem isNeutralLatticeIdeal_pentagon_bot :
    IsNeutralLatticeIdeal (⊥ : Order.Ideal PentagonLattice) :=
  isNeutralLatticeIdeal_bot

/-- In `PentagonLattice`, `⊤` is a neutral ideal. -/
theorem isNeutralLatticeIdeal_pentagon_top :
    IsNeutralLatticeIdeal (⊤ : Order.Ideal PentagonLattice) :=
  isNeutralLatticeIdeal_top

/-- Witness of a standard ideal that is not neutral. -/
theorem exists_isStandardLatticeIdeal_not_isNeutralLatticeIdeal :
    ∃ (L : Type) (_ : Lattice L) (I : Order.Ideal L),
      IsStandardLatticeIdeal I ∧ ¬ IsNeutralLatticeIdeal I :=
  ⟨PentagonLattice, inferInstance, Order.Ideal.principal .b,
    isStandardLatticeIdeal_pentagon_b, not_isNeutralLatticeIdeal_pentagon_b⟩

/-- Witness of a distributive ideal that is not standard. -/
theorem exists_isDistributiveLatticeIdeal_not_isStandardLatticeIdeal :
    ∃ (L : Type) (_ : Lattice L) (I : Order.Ideal L),
      IsDistributiveLatticeIdeal I ∧ ¬ IsStandardLatticeIdeal I :=
  ⟨PentagonLattice, inferInstance, Order.Ideal.principal .c,
    isDistributiveLatticeIdeal_pentagon_c, not_isStandardLatticeIdeal_pentagon_c⟩

/-- Witness of a lattice ideal that is not distributive. -/
theorem exists_not_isDistributiveLatticeIdeal :
    ∃ (L : Type) (_ : Lattice L) (I : Order.Ideal L), ¬ IsDistributiveLatticeIdeal I :=
  ⟨PentagonLattice, inferInstance, Order.Ideal.principal .a,
    not_isDistributiveLatticeIdeal_pentagon_a⟩

/-- In `Fin 3`, the principal ideal `(1]` is proper, nontrivial (`≠ ⊥`, `≠ ⊤`), and neutral. -/
theorem isNeutralLatticeIdeal_fin_three_one :
    let I : Order.Ideal (Fin 3) := Order.Ideal.principal 1
    I ≠ ⊥ ∧ I ≠ ⊤ ∧ IsNeutralLatticeIdeal I := by
  refine ⟨?_, ?_, isNeutralLatticeIdeal_of_distribLattice _⟩
  · intro h
    have hmem : (1 : Fin 3) ∈ (⊥ : Order.Ideal (Fin 3)) := h ▸ Order.Ideal.mem_principal_self
    have hle : (1 : Fin 3) ≤ 0 :=
      Order.Ideal.mem_principal.mp (Order.Ideal.principal_bot (P := Fin 3) ▸ hmem)
    exact absurd hle (by decide)
  · intro h
    have htop : (2 : Fin 3) ∈ (⊤ : Order.Ideal (Fin 3)) := trivial
    have hmem : (2 : Fin 3) ∈ Order.Ideal.principal (1 : Fin 3) := h ▸ htop
    exact absurd (Order.Ideal.mem_principal.mp hmem) (by decide)

/-- In `Bool × Bool`, the principal ideal `((true, false)]` is proper, nontrivial, and neutral. -/
theorem isNeutralLatticeIdeal_bool_prod_bool :
    let I : Order.Ideal (Bool × Bool) := Order.Ideal.principal (true, false)
    I ≠ ⊥ ∧ I ≠ ⊤ ∧ IsNeutralLatticeIdeal I := by
  refine ⟨?_, ?_, isNeutralLatticeIdeal_of_distribLattice _⟩
  · intro h
    have hmem : (true, false) ∈ (⊥ : Order.Ideal (Bool × Bool)) :=
      h ▸ Order.Ideal.mem_principal_self
    have hle : (true, false) ≤ (false, false) :=
      Order.Ideal.mem_principal.mp (Order.Ideal.principal_bot (P := Bool × Bool) ▸ hmem)
    exact absurd hle (by decide)
  · intro h
    have htop : (true, true) ∈ (⊤ : Order.Ideal (Bool × Bool)) := trivial
    have hmem : (true, true) ∈ Order.Ideal.principal (true, false) := h ▸ htop
    exact absurd (Order.Ideal.mem_principal.mp hmem) (by decide)

/-- Existence witness of a proper nontrivial (`≠ ⊥`, `≠ ⊤`) neutral ideal. -/
theorem exists_proper_nontrivial_isNeutralLatticeIdeal :
    ∃ (L : Type) (_ : Lattice L) (_ : BoundedOrder L) (I : Order.Ideal L),
      I ≠ ⊥ ∧ I ≠ ⊤ ∧ IsNeutralLatticeIdeal I :=
  ⟨Fin 3, inferInstance, inferInstance, Order.Ideal.principal 1,
    isNeutralLatticeIdeal_fin_three_one⟩

end PentagonWitnesses

section IdealFrame

private def idealSpanUnion {L : Type*} [Lattice L] [OrderBot L] (S : Set (Order.Ideal L)) :
    Order.Ideal L where
  carrier := {x : L | ∃ s : Finset L, (∀ a ∈ s, ∃ I ∈ S, a ∈ I) ∧ x ≤ s.sup id}
  lower' := fun _ _ hyx ⟨s, hs, hxs⟩ ↦ ⟨s, hs, hyx.trans hxs⟩
  nonempty' := ⟨⊥, ∅, fun _ ha ↦ absurd ha (Finset.notMem_empty _), by simp⟩
  directed' := by
    classical
    rintro x ⟨s₁, hs₁, hx⟩ y ⟨s₂, hs₂, hy⟩
    refine ⟨x ⊔ y, ⟨s₁ ∪ s₂, fun a ha ↦ ?_, ?_⟩, le_sup_left, le_sup_right⟩
    · exact (Finset.mem_union.mp ha).elim (hs₁ a) (hs₂ a)
    · rw [Finset.sup_union]
      exact sup_le_sup hx hy

private lemma sSup_eq_idealSpanUnion {L : Type*} [Lattice L] [OrderBot L]
    (S : Set (Order.Ideal L)) : sSup S = idealSpanUnion S := by
  refine le_antisymm (sSup_le fun I hI x hx ↦ ⟨{x}, fun a ha ↦ ?_, by simp⟩) ?_
  · rw [Finset.mem_singleton.mp ha]
    exact ⟨I, hI, hx⟩
  · rintro x ⟨s, hs, hxs⟩
    have hmem : s.sup id ∈ sSup S := by
      rw [Order.Ideal.finsetSup_mem_iff]
      intro a ha
      obtain ⟨I, hI, haI⟩ := hs a ha
      exact le_sSup hI haI
    exact (sSup S).lower hxs hmem

/-- Explicit membership characterization for arbitrary joins `sSup S` in `Order.Ideal L`: an
element belongs to `sSup S` if and only if it is bounded by a finite join of elements from ideals
in `S`. -/
theorem mem_sSup_ideal_iff {L : Type*} [Lattice L] [OrderBot L] {S : Set (Order.Ideal L)}
    {x : L} :
    x ∈ sSup S ↔ ∃ s : Finset L, (∀ a ∈ s, ∃ I ∈ S, a ∈ I) ∧ x ≤ s.sup id := by
  rw [sSup_eq_idealSpanUnion]
  rfl

/-- Infinite frame distributive law in the ideal lattice of a distributive lattice with bottom:
`I ⊓ sSup S = ⨆ J ∈ S, I ⊓ J`. -/
theorem inf_sSup_ideal_eq {L : Type*} [DistribLattice L] [OrderBot L]
    (I : Order.Ideal L) (S : Set (Order.Ideal L)) :
    I ⊓ sSup S = ⨆ J ∈ S, I ⊓ J := by
  refine le_antisymm ?_ (iSup₂_le fun J hJ ↦ inf_le_inf_left I (le_sSup hJ))
  intro x ⟨hxI, hxS⟩
  change x ∈ sSup S at hxS
  rw [mem_sSup_ideal_iff] at hxS
  obtain ⟨s, hs, hxs⟩ := hxS
  have hdist : x ≤ s.sup (fun a ↦ x ⊓ a) :=
    (le_inf le_rfl hxs).trans_eq (s.sup_inf_distrib_left id x)
  refine (⨆ J ∈ S, I ⊓ J).lower hdist ?_
  change s.sup (fun a ↦ x ⊓ a) ∈ ⨆ J ∈ S, I ⊓ J
  rw [Order.Ideal.finsetSup_mem_iff]
  intro a ha
  obtain ⟨J, hJ, haJ⟩ := hs a ha
  exact le_biSup (fun K ↦ I ⊓ K) hJ ⟨I.lower inf_le_left hxI, J.lower inf_le_right haJ⟩

/-- The `Order.Frame` structure on `Order.Ideal L` for a distributive lattice `L` with bottom,
defined explicitly (not as a global orphan instance). -/
@[expose, instance_reducible] noncomputable def idealFrame {L : Type*}
    [DistribLattice L] [OrderBot L] : Order.Frame (Order.Ideal L) :=
  Order.Frame.ofMinimalAxioms
    { inf_sSup_le_iSup_inf := fun I S ↦ (inf_sSup_ideal_eq I S).le }

/-- `idealFrame` extends the canonical `CompleteLattice (Order.Ideal L)` instance. -/
theorem idealFrame_toCompleteLattice_eq {L : Type*} [DistribLattice L] [OrderBot L] :
    (idealFrame (L := L)).toCompleteLattice =
      (inferInstance : CompleteLattice (Order.Ideal L)) :=
  rfl

/-- Every principal ideal in `Order.Ideal L` is a compact element whenever `L` is a lattice with
bottom. -/
theorem isCompactElement_ideal_principal {L : Type*} [Lattice L] [OrderBot L] (a : L) :
    IsCompactElement (Order.Ideal.principal a) := by
  rw [isCompactElement_iff_le_of_directed_sSup_le]
  intro S hne hdir hle
  let C : Set (Set L) := (fun I : Order.Ideal L ↦ (I : Set L)) '' S
  have hidl : ∀ U ∈ C, Order.IsIdeal U := by
    rintro _ ⟨I, _, rfl⟩
    exact I.isIdeal
  have hCdir : DirectedOn (· ⊆ ·) C := by
    rintro _ ⟨I, hI, rfl⟩ _ ⟨J, hJ, rfl⟩
    obtain ⟨K, hK, hIK, hJK⟩ := hdir I hI J hJ
    exact ⟨(K : Set L), ⟨K, hK, rfl⟩, Order.Ideal.coe_subset_coe.mpr hIK,
      Order.Ideal.coe_subset_coe.mpr hJK⟩
  have hCne : C.Nonempty := hne.image _
  let supIdeal : Order.Ideal L := (Order.isIdeal_sUnion_of_directedOn hidl hCdir hCne).toIdeal
  have hsup : sSup S ≤ supIdeal := sSup_le fun I hI x hx ↦
    (Order.Ideal.mem_toIdeal _).mpr (Set.mem_sUnion.mpr ⟨(I : Set L), ⟨I, hI, rfl⟩, hx⟩)
  have ha : a ∈ supIdeal := hsup (hle Order.Ideal.mem_principal_self)
  obtain ⟨_, ⟨I, hI, rfl⟩, haI⟩ := Set.mem_sUnion.mp ((Order.Ideal.mem_toIdeal _).mp ha)
  exact ⟨I, hI, Order.Ideal.principal_le_iff.mpr haI⟩

/-- An ideal `I : Order.Ideal L` is a compact element if and only if `I` is principal. -/
theorem isCompactElement_ideal_iff_principal {L : Type*} [Lattice L] [OrderBot L]
    (I : Order.Ideal L) : IsCompactElement I ↔ ∃ a : L, I = Order.Ideal.principal a := by
  refine ⟨fun hI ↦ ?_, fun ⟨a, ha⟩ ↦ ha ▸ isCompactElement_ideal_principal a⟩
  let D : Set (Order.Ideal L) := {Order.Ideal.principal a | a ∈ I}
  have hne : D.Nonempty := ⟨Order.Ideal.principal ⊥, ⊥, I.bot_mem, rfl⟩
  have hdir : DirectedOn (· ≤ ·) D := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    refine ⟨Order.Ideal.principal (a ⊔ b), ⟨a ⊔ b, I.sup_mem ha hb, rfl⟩, ?_, ?_⟩
    · simp only [Order.Ideal.principal_le_iff, Order.Ideal.mem_principal, le_sup_left]
    · simp only [Order.Ideal.principal_le_iff, Order.Ideal.mem_principal, le_sup_right]
  have hle : I ≤ sSup D := fun x hx ↦ le_sSup (s := D) ⟨x, hx, rfl⟩ Order.Ideal.mem_principal_self
  obtain ⟨_, ⟨a, haI, rfl⟩, hIa⟩ :=
    (isCompactElement_iff_le_of_directed_sSup_le I).mp hI D hne hdir hle
  exact ⟨a, le_antisymm hIa (Order.Ideal.principal_le_iff.mpr haI)⟩

/-- `Order.Ideal L` is compactly generated (algebraic) for every lattice `L` with bottom. -/
theorem isCompactlyGenerated_ideal {L : Type*} [Lattice L] [OrderBot L] :
    IsCompactlyGenerated (Order.Ideal L) :=
  ⟨fun I ↦ ⟨{Order.Ideal.principal a | a ∈ I},
    by rintro _ ⟨a, _, rfl⟩; exact isCompactElement_ideal_principal a,
    ⟨by rintro _ ⟨a, ha, rfl⟩; exact Order.Ideal.principal_le_iff.mpr ha,
      fun _ hJ x hx ↦ hJ ⟨x, hx, rfl⟩ Order.Ideal.mem_principal_self⟩⟩⟩

/-- Compact elements in `Order.Ideal L` are closed under binary meets. -/
theorem isCompactElement_ideal_inf {L : Type*} [Lattice L] [OrderBot L]
    {I J : Order.Ideal L} (hI : IsCompactElement I) (hJ : IsCompactElement J) :
    IsCompactElement (I ⊓ J) := by
  obtain ⟨a, rfl⟩ := (isCompactElement_ideal_iff_principal I).mp hI
  obtain ⟨b, rfl⟩ := (isCompactElement_ideal_iff_principal J).mp hJ
  rw [principal_inf_principal]
  exact isCompactElement_ideal_principal (a ⊓ b)

/-- In a bounded lattice `L`, the top ideal `⊤ : Order.Ideal L` is a compact element. -/
theorem isCompactElement_ideal_top {L : Type*} [Lattice L] [BoundedOrder L] :
    IsCompactElement (⊤ : Order.Ideal L) := by
  rw [← Order.Ideal.principal_top (P := L)]
  exact isCompactElement_ideal_principal (⊤ : L)

/-- For any distributive lattice `L` with bottom, `Order.Ideal L` is an algebraic frame whose
compact elements are the principal ideals and are closed under binary meets. -/
theorem distributiveLattice_idealLattice_frame_orderBot (L : Type*)
    [DistribLattice L] [OrderBot L] :
    (∃ F : Order.Frame (Order.Ideal L),
      F.toCompleteLattice = (inferInstance : CompleteLattice (Order.Ideal L))) ∧
    (∀ (I : Order.Ideal L) (S : Set (Order.Ideal L)), I ⊓ sSup S = ⨆ J ∈ S, I ⊓ J) ∧
    IsCompactlyGenerated (Order.Ideal L) ∧
    (∀ I : Order.Ideal L, IsCompactElement I ↔ ∃ a : L, I = Order.Ideal.principal a) ∧
    (∀ I J : Order.Ideal L, IsCompactElement I → IsCompactElement J → IsCompactElement (I ⊓ J)) :=
  ⟨⟨idealFrame, idealFrame_toCompleteLattice_eq⟩,
    inf_sSup_ideal_eq,
    isCompactlyGenerated_ideal,
    isCompactElement_ideal_iff_principal,
    fun _ _ hI hJ ↦ isCompactElement_ideal_inf hI hJ⟩

/-- **Ideal Lattice of a Bounded Distributive Lattice**: `Order.Ideal L` is an algebraic coherent
frame extending the canonical `CompleteLattice`, with compact elements precisely the principal
ideals. -/
theorem distributiveLattice_idealLattice_frame (L : Type*)
    [DistribLattice L] [BoundedOrder L] :
    (∃ F : Order.Frame (Order.Ideal L),
      F.toCompleteLattice = (inferInstance : CompleteLattice (Order.Ideal L))) ∧
    (∀ (I : Order.Ideal L) (S : Set (Order.Ideal L)), I ⊓ sSup S = ⨆ J ∈ S, I ⊓ J) ∧
    IsCompactlyGenerated (Order.Ideal L) ∧
    (∀ I : Order.Ideal L, IsCompactElement I ↔ ∃ a : L, I = Order.Ideal.principal a) ∧
    (∀ I J : Order.Ideal L, IsCompactElement I → IsCompactElement J → IsCompactElement (I ⊓ J)) ∧
    IsCompactElement (⊤ : Order.Ideal L) :=
  ⟨⟨idealFrame, idealFrame_toCompleteLattice_eq⟩,
    inf_sSup_ideal_eq,
    isCompactlyGenerated_ideal,
    isCompactElement_ideal_iff_principal,
    fun _ _ hI hJ ↦ isCompactElement_ideal_inf hI hJ,
    isCompactElement_ideal_top⟩

/-- Non-vacuity witness for `distributiveLattice_idealLattice_frame` on `Fin 3`. -/
theorem idealFrame_fin_three_witness :
    Nontrivial (Order.Ideal (Fin 3)) ∧
    (∃ F : Order.Frame (Order.Ideal (Fin 3)),
      F.toCompleteLattice = (inferInstance : CompleteLattice (Order.Ideal (Fin 3)))) ∧
    IsCompactlyGenerated (Order.Ideal (Fin 3)) ∧
    IsCompactElement (⊤ : Order.Ideal (Fin 3)) :=
  ⟨⟨⟨⊥, ⊤, fun h ↦ by
      have htop : (1 : Fin 3) ∈ (⊤ : Order.Ideal (Fin 3)) := trivial
      have hm : (1 : Fin 3) ∈ (⊥ : Order.Ideal (Fin 3)) := h ▸ htop
      have hle : (1 : Fin 3) ≤ 0 :=
        Order.Ideal.mem_principal.mp (Order.Ideal.principal_bot (P := Fin 3) ▸ hm)
      exact absurd hle (by decide)⟩⟩,
    ⟨idealFrame, idealFrame_toCompleteLattice_eq⟩,
    isCompactlyGenerated_ideal,
    isCompactElement_ideal_top⟩

/-- Non-vacuity witness for `distributiveLattice_idealLattice_frame` on `Bool`. -/
theorem idealFrame_bool_witness :
    Nontrivial (Order.Ideal Bool) ∧
    (∃ F : Order.Frame (Order.Ideal Bool),
      F.toCompleteLattice = (inferInstance : CompleteLattice (Order.Ideal Bool))) ∧
    IsCompactlyGenerated (Order.Ideal Bool) ∧
    IsCompactElement (⊤ : Order.Ideal Bool) :=
  ⟨⟨⟨⊥, ⊤, fun h ↦ by
      have htop : true ∈ (⊤ : Order.Ideal Bool) := trivial
      have hm : true ∈ (⊥ : Order.Ideal Bool) := h ▸ htop
      have hle : true ≤ false :=
        Order.Ideal.mem_principal.mp (Order.Ideal.principal_bot (P := Bool) ▸ hm)
      exact absurd hle (by decide)⟩⟩,
    ⟨idealFrame, idealFrame_toCompleteLattice_eq⟩,
    isCompactlyGenerated_ideal,
    isCompactElement_ideal_top⟩

end IdealFrame

end Order.DavisBekicPriestley
