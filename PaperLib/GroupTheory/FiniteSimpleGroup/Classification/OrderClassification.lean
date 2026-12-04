module

public import PaperLib.GroupTheory.FiniteSimpleGroup.ExpectedOrder

import PaperLib.GroupTheory.FiniteSimpleGroup.Classification.Basic
import PaperLib.Meta.Megatheorem
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Order-Preserving Classification of Finite Simple Groups

Canonical pillar module stating the order-preserving bidirectional Classification of Finite Simple
Groups (`PaperLib.GroupTheory.FiniteSimpleGroup.finite_isSimpleGroup_and_natCard_eq_iff`), together
with boundary cases ($n = 0, 1$) and base-case and hypothesis-sharpness checks proved under
standard Lean axioms.

## Main results

- `PaperLib.GroupTheory.FiniteSimpleGroup.finite_isSimpleGroup_and_natCard_eq_iff`: a group $G$ is
  a finite simple group of order $n$ if and only if $G$ is isomorphic to an explicit carrier
  `i.Group` indexed by `TauCeti.CFSGIndex` with `i.expectedOrder = n`.
- `PaperLib.GroupTheory.FiniteSimpleGroup.finite_isSimpleGroup_and_natCard_eq_iff_zero`:
  unconditional proof (under standard Lean axioms) of the boundary case $n = 0$.
- `PaperLib.GroupTheory.FiniteSimpleGroup.finite_isSimpleGroup_and_natCard_eq_iff_one`:
  unconditional proof (under standard Lean axioms) of the boundary case $n = 1$.

## References

- D. Gorenstein, R. Lyons, and R. Solomon, *The Classification of the Finite Simple Groups*,
  Mathematical Surveys and Monographs, Vol. 40, Number 1, American Mathematical Society (1994),
  Main Theorem, p. 1, and §2.2, pp. 42–49. DOI: `10.1090/surv/040.1`, ISBN: `978-0-8218-0334-9`.
- R. A. Wilson, *The Finite Simple Groups*, Graduate Texts in Mathematics, Vol. 251, Springer
  (2009), Theorem 1.1, p. 3, and Tables 1.1–1.2. DOI: `10.1007/978-1-84800-988-2`,
  ISBN: `978-1-84800-987-5`.
- J. H. Conway, R. T. Curtis, S. P. Norton, R. A. Parker, and R. A. Wilson, *ATLAS of Finite
  Groups*, Oxford University Press / Clarendon Press (1985), pp. vii–xxiv.
  ISBN: `978-0-19-853199-9`.
-/

public section

namespace PaperLib.GroupTheory.FiniteSimpleGroup

universe u

/-- **Order-Preserving Classification of Finite Simple Groups**: for every group $G$ and every
natural number $n$, $G$ is a finite simple group of cardinality $n$ if and only if $G$ is
isomorphic to one of the explicit carriers `i.Group` indexed by `TauCeti.CFSGIndex` — a
prime-order cyclic group $\mathbb{Z}/p\mathbb{Z}$, an alternating group $A_m$ ($m \ge 5$), a
finite simple group of Lie type (untwisted Chevalley, twisted Steinberg, Suzuki, Ree, or the Tits
group ${}^2 F_4(2)'$), or one of the $26$ sporadic simple groups — with `i.expectedOrder = n`.

References:
- D. Gorenstein, R. Lyons, and R. Solomon, *The Classification of the Finite Simple Groups*,
  Mathematical Surveys and Monographs, Vol. 40, Number 1, American Mathematical Society (1994),
  Main Theorem, p. 1, and §2.2, pp. 42–49. DOI: `10.1090/surv/040.1`, ISBN: `978-0-8218-0334-9`.
- R. A. Wilson, *The Finite Simple Groups*, Graduate Texts in Mathematics, Vol. 251, Springer
  (2009), Theorem 1.1, p. 3. DOI: `10.1007/978-1-84800-988-2`, ISBN: `978-1-84800-987-5`.
- J. H. Conway, R. T. Curtis, S. P. Norton, R. A. Parker, and R. A. Wilson, *ATLAS of Finite
  Groups*, Oxford University Press / Clarendon Press (1985), pp. vii–xxiv.
  ISBN: `978-0-19-853199-9`. -/
megatheorem finite_isSimpleGroup_and_natCard_eq_iff (G : Type u) [Group G] (n : ℕ) :
    (Finite G ∧ IsSimpleGroup G ∧ Nat.card G = n) ↔
      ∃ i : TauCeti.CFSGIndex, Nonempty (G ≃* i.Group) ∧ i.expectedOrder = n

/-- Boundary case $n = 0$ of `finite_isSimpleGroup_and_natCard_eq_iff`, proved unconditionally
under standard Lean axioms: every finite group has positive cardinality and every classification
index has positive expected order. -/
theorem finite_isSimpleGroup_and_natCard_eq_iff_zero (G : Type u) [Group G] :
    (Finite G ∧ IsSimpleGroup G ∧ Nat.card G = 0) ↔
      ∃ i : TauCeti.CFSGIndex, Nonempty (G ≃* i.Group) ∧ i.expectedOrder = 0 := by
  constructor
  · rintro ⟨hfin, _, hcard⟩
    exact absurd hcard (Nat.ne_of_gt Nat.card_pos)
  · rintro ⟨i, _, hord⟩
    exact absurd hord (Nat.ne_of_gt i.expectedOrder_pos)

/-- Boundary case $n = 1$ of `finite_isSimpleGroup_and_natCard_eq_iff`, proved unconditionally
under standard Lean axioms: every finite simple group is nontrivial (hence has order $> 1$), and
every classification index has expected order at least $2$. -/
theorem finite_isSimpleGroup_and_natCard_eq_iff_one (G : Type u) [Group G] :
    (Finite G ∧ IsSimpleGroup G ∧ Nat.card G = 1) ↔
      ∃ i : TauCeti.CFSGIndex, Nonempty (G ≃* i.Group) ∧ i.expectedOrder = 1 := by
  constructor
  · rintro ⟨_, hsimp, hcard⟩
    have hnt : Nontrivial G := hsimp.toNontrivial
    have hgt : 1 < Nat.card G := Finite.one_lt_card
    omega
  · rintro ⟨i, _, hord⟩
    cases i with
    | cyclic p hp =>
      have h2 : 2 ≤ p := hp.two_le
      simp only [TauCeti.CFSGIndex.expectedOrder_cyclic] at hord
      omega
    | alternating m hm =>
      have h60 := (TauCeti.CFSGIndex.alternating m hm).sixty_le_expectedOrder_of_not_isCyclicFamily
        (by simp)
      omega
    | lie d =>
      have h60 := (TauCeti.CFSGIndex.lie d).sixty_le_expectedOrder_of_not_isCyclicFamily (by simp)
      omega
    | sporadic s =>
      have h60 := (TauCeti.CFSGIndex.sporadic s).sixty_le_expectedOrder_of_not_isCyclicFamily
        (by simp)
      omega

/-! ### Base-case and hypothesis-sharpness checks (standard Lean axioms) -/

private theorem base_cyclic_zmod_two :
    (Finite (Multiplicative (ZMod 2)) ∧ IsSimpleGroup (Multiplicative (ZMod 2)) ∧
        Nat.card (Multiplicative (ZMod 2)) = 2) ∧
      (∃ i : TauCeti.CFSGIndex,
        Nonempty (Multiplicative (ZMod 2) ≃* i.Group) ∧ i.expectedOrder = 2) := by
  refine ⟨⟨inferInstance, ?_, ?_⟩, ⟨.cyclic 2 Nat.prime_two, ⟨MulEquiv.refl _⟩, rfl⟩⟩
  · exact (TauCeti.CFSGIndex.isPrimeCyclicSimple_cyclic 2 Nat.prime_two).isSimpleGroup
  · exact TauCeti.CFSGIndex.natCard_group_eq_expectedOrder_cyclic 2 Nat.prime_two

private theorem base_alternating_fin_five :
    (Finite (alternatingGroup (Fin 5)) ∧ IsSimpleGroup (alternatingGroup (Fin 5)) ∧
        Nat.card (alternatingGroup (Fin 5)) = 60) ∧
      (∃ i : TauCeti.CFSGIndex,
        Nonempty (alternatingGroup (Fin 5) ≃* i.Group) ∧ i.expectedOrder = 60) := by
  refine ⟨⟨inferInstance, ?_, ?_⟩, ⟨.alternating 5 (by decide), ⟨MulEquiv.refl _⟩, by decide⟩⟩
  · exact (TauCeti.CFSGIndex.instIsNonabelianSimpleAlternating 5 (by decide)).toIsSimpleGroup
  · exact (TauCeti.CFSGIndex.natCard_group_eq_expectedOrder_alternating 5 (by decide)).trans
      (by decide)

private theorem base_sporadic_M11 :
    (Finite TauCeti.SporadicName.M11.Group ∧ IsSimpleGroup TauCeti.SporadicName.M11.Group ∧
        Nat.card TauCeti.SporadicName.M11.Group = 7920) ∧
      (∃ i : TauCeti.CFSGIndex,
        Nonempty (TauCeti.SporadicName.M11.Group ≃* i.Group) ∧ i.expectedOrder = 7920) := by
  refine ⟨⟨TauCeti.CFSGIndex.instFiniteSporadicM11, ?_, ?_⟩,
    ⟨.sporadic .M11, ⟨MulEquiv.refl _⟩, by norm_num⟩⟩
  · exact TauCeti.SporadicName.instIsNonabelianSimpleGroupM11.toIsSimpleGroup
  · exact TauCeti.CFSGIndex.natCard_group_eq_expectedOrder_M11.trans (by norm_num)

private theorem sharpness_drop_isSimpleGroup :
    Finite (Multiplicative (ZMod 4)) ∧ Nat.card (Multiplicative (ZMod 4)) = 4 ∧
      ¬ (∃ i : TauCeti.CFSGIndex,
        Nonempty (Multiplicative (ZMod 4) ≃* i.Group) ∧ i.expectedOrder = 4) := by
  refine ⟨inferInstance, ?_, ?_⟩
  · rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  · rintro ⟨i, _, hord⟩
    cases i with
    | cyclic p hp =>
      simp only [TauCeti.CFSGIndex.expectedOrder_cyclic] at hord
      exact absurd (hord ▸ hp) (by decide)
    | alternating m hm =>
      have h60 := (TauCeti.CFSGIndex.alternating m hm).sixty_le_expectedOrder_of_not_isCyclicFamily
        (by simp)
      omega
    | lie d =>
      have h60 := (TauCeti.CFSGIndex.lie d).sixty_le_expectedOrder_of_not_isCyclicFamily (by simp)
      omega
    | sporadic s =>
      have h60 := (TauCeti.CFSGIndex.sporadic s).sixty_le_expectedOrder_of_not_isCyclicFamily
        (by simp)
      omega

private theorem sharpness_drop_finite :
    IsSimpleGroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℚ) ∧
      ¬ (∃ i : TauCeti.CFSGIndex,
        Nonempty (Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℚ ≃* i.Group) ∧
          i.expectedOrder = 0) :=
  ⟨Matrix.ProjectiveSpecialLinearGroup.isSimpleGroup_of_sq_ne_one (a := (2 : ℚ))
      (by norm_num) (by norm_num),
    fun ⟨i, _, hord⟩ ↦ absurd hord (Nat.ne_of_gt i.expectedOrder_pos)⟩

private theorem sharpness_drop_natCard_lhs :
    Finite (Multiplicative (ZMod 2)) ∧ IsSimpleGroup (Multiplicative (ZMod 2)) ∧
      ¬ (∃ i : TauCeti.CFSGIndex,
        Nonempty (Multiplicative (ZMod 2) ≃* i.Group) ∧ i.expectedOrder = 0) :=
  ⟨base_cyclic_zmod_two.1.1, base_cyclic_zmod_two.1.2.1,
    fun ⟨i, _, hord⟩ ↦ absurd hord (Nat.ne_of_gt i.expectedOrder_pos)⟩

private theorem sharpness_drop_expectedOrder_rhs :
    (∃ i : TauCeti.CFSGIndex, Nonempty (Multiplicative (ZMod 2) ≃* i.Group)) ∧
      ¬ (Finite (Multiplicative (ZMod 2)) ∧ IsSimpleGroup (Multiplicative (ZMod 2)) ∧
        Nat.card (Multiplicative (ZMod 2)) = 3) := by
  refine ⟨⟨.cyclic 2 Nat.prime_two, ⟨MulEquiv.refl _⟩⟩, ?_⟩
  rintro ⟨_, _, hcard⟩
  have h2 := base_cyclic_zmod_two.1.2.2
  omega

end PaperLib.GroupTheory.FiniteSimpleGroup
