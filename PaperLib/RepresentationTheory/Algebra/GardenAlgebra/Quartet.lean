module

public import PaperLib.RepresentationTheory.Algebra.GardenAlgebra.Basic
public import PaperLib.RepresentationTheory.Algebra.GardenAlgebra.Adinkra
public import PaperLib.Combinatorics.SignedPermutation.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Cycle.Concrete
public import Mathlib.GroupTheory.Perm.Fin

import Mathlib.Tactic.FinCases

/-!
# Klein Four-Subgroup Coset Quartets and Hodge Duality

Disaggregation of four-color, four-dimensional signed-permutation Garden algebras into the six
cosets of the normal Klein four-subgroup $V_4 \trianglelefteq \mathfrak{S}_4$, together with
cycle-reversal (Hodge star) duality:

1. **Klein four-subgroup $V_4 \trianglelefteq \mathfrak{S}_4$ and the six permutation quartets**:
   `PaperLib.GardenAlgebra.kleinFourSubgroup` defines the normal Klein four-subgroup
   $V_4 = \{1, (0\,1)(2\,3), (0\,2)(1\,3), (0\,3)(1\,2)\} \trianglelefteq \mathfrak{S}_4$
   (`PaperLib.GardenAlgebra.kleinFourSubgroup_normal`,
   `PaperLib.GardenAlgebra.card_kleinFourSubgroup`), and `PaperLib.GardenAlgebra.permQuartet`
   defines the six $4$-element coset quartets `permQuartet 0` through `permQuartet 5`, proving
   pairwise disjointness (`PaperLib.GardenAlgebra.pairwise_disjoint_permQuartet`), full partition
   of $\mathfrak{S}_4$ (`PaperLib.GardenAlgebra.biUnion_permQuartet_eq_univ`), and the right-coset
   equivalence `PaperLib.GardenAlgebra.same_permQuartet_iff_mul_inv_mem_kleinFour`.
2. **Skew-symmetric signed-permutation matrices**:
   Reusing `PaperLib.GardenAlgebra.signedPermToMatrix ℝ` from `Adinkra`,
   `PaperLib.GardenAlgebra.skew_signedPermToMatrix_iff` characterizes skew-symmetry
   $M^{\mathsf{T}} = -M$ (equivalently $M^2 = -I_4$) by $w.\mathrm{perm} \in V_4 \setminus
   \{1\}$ and opposite signs on each transposition pair.
3. **Quartet disaggregation and converse realizability**:
   `PaperLib.GardenAlgebra.gardenAlgebra_signedPerm_quartet` proves that any $(4, 4)$
   signed-permutation Garden algebra `(L, Rsp)` satisfies $R_i = L_i^{-1}$, has pairwise distinct
   underlying permutations, and spans a unique quartet `permQuartet k`. Conversely,
   `PaperLib.GardenAlgebra.exists_gardenAlgebra_in_permQuartet` constructs a signed-permutation
   Garden algebra realizing every quartet `permQuartet k`, illustrated by the four-dimensional
   chiral supermultiplet witness `PaperLib.GardenAlgebra.chiralMultipletSignedPerm` in
   `permQuartet 0`.
4. **Hodge star / cycle-reversal duality**:
   `PaperLib.GardenAlgebra.hodgeStarPerm` ($\sigma \mapsto \sigma^{-1}$) and
   `PaperLib.GardenAlgebra.hodgeStarQuartet` exchange `permQuartet 0` and `permQuartet 1` while
   fixing `permQuartet 2` through `permQuartet 5`, and
   `PaperLib.GardenAlgebra.hodgeStarQuartet_realized_by_inv` shows that inverting (transposing) a
   Garden algebra realization maps a realization of `permQuartet k` to a realization of
   `hodgeStarQuartet (permQuartet k)`.

## Main declarations

- `PaperLib.GardenAlgebra.kleinFourSubgroup`, `PaperLib.GardenAlgebra.mem_kleinFourSubgroup_iff`,
  `PaperLib.GardenAlgebra.kleinFourSubgroup_normal`,
  `PaperLib.GardenAlgebra.card_kleinFourSubgroup`.
- `PaperLib.GardenAlgebra.permQuartet`, `PaperLib.GardenAlgebra.permQuartet_zero`,
  `PaperLib.GardenAlgebra.permQuartet_one`, `PaperLib.GardenAlgebra.permQuartet_two`,
  `PaperLib.GardenAlgebra.permQuartet_three`, `PaperLib.GardenAlgebra.permQuartet_four`,
  `PaperLib.GardenAlgebra.permQuartet_five`, `PaperLib.GardenAlgebra.card_permQuartet`,
  `PaperLib.GardenAlgebra.pairwise_disjoint_permQuartet`,
  `PaperLib.GardenAlgebra.biUnion_permQuartet_eq_univ`,
  `PaperLib.GardenAlgebra.same_permQuartet_iff_mul_inv_mem_kleinFour`.
- `PaperLib.GardenAlgebra.skew_signedPermToMatrix_iff`,
  `PaperLib.GardenAlgebra.signedPermToMatrix_sq_eq_neg_one_iff`,
  `PaperLib.GardenAlgebra.exists_skew_signedPermToMatrix`,
  `PaperLib.GardenAlgebra.not_skew_signedPermToMatrix_one`,
  `PaperLib.GardenAlgebra.gardenAlgebra_signedPerm_quartet`,
  `PaperLib.GardenAlgebra.exists_gardenAlgebra_in_permQuartet`,
  `PaperLib.GardenAlgebra.chiralMultiplet_quartet`,
  `PaperLib.GardenAlgebra.chiralMultiplet_dual_quartet`.
- `PaperLib.GardenAlgebra.hodgeStarPerm`, `PaperLib.GardenAlgebra.hodgeStarPerm_apply`,
  `PaperLib.GardenAlgebra.hodgeStarQuartet`, `PaperLib.GardenAlgebra.mem_hodgeStarQuartet_iff`,
  `PaperLib.GardenAlgebra.hodgeStarQuartet_permQuartet_zero`,
  `PaperLib.GardenAlgebra.hodgeStarQuartet_permQuartet_one`,
  `PaperLib.GardenAlgebra.hodgeStarQuartet_permQuartet_two`,
  `PaperLib.GardenAlgebra.hodgeStarQuartet_permQuartet_three`,
  `PaperLib.GardenAlgebra.hodgeStarQuartet_permQuartet_four`,
  `PaperLib.GardenAlgebra.hodgeStarQuartet_permQuartet_five`,
  `PaperLib.GardenAlgebra.hodgeStarQuartet_realized_by_inv`.

## References

- Michael Faux and S. James Gates, Jr., *Adinkras: A graphical technology for supersymmetric
  representation theory*, Phys. Rev. D **71** (2005), 065002,
  DOI `10.1103/physrevd.71.065002`.
- Charles F. Doran, Michael G. Faux, S. James Gates, Jr., Tristan Hübsch, Kevin M. Iga, and
  Gregory D. Landweber, *Relating doubly-even error-correcting codes, graphs, and irreducible
  representations of $N$-extended supersymmetry*, Discrete and Computational Mathematics, 2008,
  DOI `10.48550/arxiv.0806.0051`.
- H. Blaine Lawson, Jr. and Marie-Louise Michelsohn, *Spin Geometry*, Princeton Mathematical Series
  **38**, Princeton University Press, 1989, ISBN `0-691-08542-0`.
- Jean-Pierre Serre, *Linear Representations of Finite Groups*, Graduate Texts in Mathematics
  **42**, Springer, 1977, DOI `10.1007/978-1-4684-9458-7`.
-/

public section

namespace PaperLib.GardenAlgebra

open Matrix

/-! ### 1. Klein Four-Subgroup V₄ ◁ S₄ and the Six Permutation Quartets -/

private theorem swap_mul_swap_mem_kleinFour_aux {a b c d : Fin 4}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    Equiv.swap a b * Equiv.swap c d = c[0, 1] * c[2, 3] ∨
      Equiv.swap a b * Equiv.swap c d = c[0, 2] * c[1, 3] ∨
      Equiv.swap a b * Equiv.swap c d = c[0, 3] * c[1, 2] := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    first
    | exact absurd rfl hab
    | exact absurd rfl hac
    | exact absurd rfl had
    | exact absurd rfl hbc
    | exact absurd rfl hbd
    | exact absurd rfl hcd
    | decide

private theorem conj_swap_eq (g : Equiv.Perm (Fin 4)) (a b : Fin 4) :
    g * Equiv.swap a b * g⁻¹ = Equiv.swap (g a) (g b) := by
  rw [Equiv.Perm.ext_iff]
  intro x
  simp only [Equiv.Perm.mul_apply]
  by_cases ha : x = g a
  · subst ha
    simp
  · by_cases hb : x = g b
    · subst hb
      simp
    · have ha' : g⁻¹ x ≠ a := fun h ↦ ha (by simpa using congrArg g h)
      have hb' : g⁻¹ x ≠ b := fun h ↦ hb (by simpa using congrArg g h)
      rw [Equiv.swap_apply_of_ne_of_ne ha' hb', Equiv.swap_apply_of_ne_of_ne ha hb]
      exact g.apply_symm_apply x

/-- The normal Klein four-subgroup $V_4 = \{1, (0\,1)(2\,3), (0\,2)(1\,3), (0\,3)(1\,2)\}$ of
`Equiv.Perm (Fin 4)`. -/
def kleinFourSubgroup : Subgroup (Equiv.Perm (Fin 4)) where
  carrier := {1, c[0, 1] * c[2, 3], c[0, 2] * c[1, 3], c[0, 3] * c[1, 2]}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb ⊢
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> decide
  inv_mem' {a} ha := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha ⊢
    rcases ha with rfl | rfl | rfl | rfl <;> decide

/-- Membership characterization for `PaperLib.GardenAlgebra.kleinFourSubgroup`. -/
theorem mem_kleinFourSubgroup_iff (σ : Equiv.Perm (Fin 4)) :
    σ ∈ kleinFourSubgroup ↔
      σ = 1 ∨ σ = c[0, 1] * c[2, 3] ∨ σ = c[0, 2] * c[1, 3] ∨ σ = c[0, 3] * c[1, 2] := by
  rfl

/-- Decidability of membership in `PaperLib.GardenAlgebra.kleinFourSubgroup`. -/
instance instDecidablePredMemKleinFourSubgroup :
    DecidablePred (· ∈ kleinFourSubgroup) :=
  fun σ ↦ decidable_of_iff
    (σ = 1 ∨ σ = c[0, 1] * c[2, 3] ∨ σ = c[0, 2] * c[1, 3] ∨ σ = c[0, 3] * c[1, 2])
    (mem_kleinFourSubgroup_iff σ).symm

private theorem conj_double_transposition_mem (g σ : Equiv.Perm (Fin 4)) (a b c d : Fin 4)
    (hσ : σ = Equiv.swap a b * Equiv.swap c d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    g * σ * g⁻¹ ∈ kleinFourSubgroup := by
  subst hσ
  have hconj : g * (Equiv.swap a b * Equiv.swap c d) * g⁻¹ =
      Equiv.swap (g a) (g b) * Equiv.swap (g c) (g d) := by
    calc
      g * (Equiv.swap a b * Equiv.swap c d) * g⁻¹
        = (g * Equiv.swap a b * g⁻¹) * (g * Equiv.swap c d * g⁻¹) := by
            simp only [mul_assoc, inv_mul_cancel_left]
      _ = Equiv.swap (g a) (g b) * Equiv.swap (g c) (g d) := by
            rw [conj_swap_eq g a b, conj_swap_eq g c d]
  rw [hconj, mem_kleinFourSubgroup_iff]
  right
  exact swap_mul_swap_mem_kleinFour_aux (g.injective.ne hab) (g.injective.ne hac)
    (g.injective.ne had) (g.injective.ne hbc) (g.injective.ne hbd) (g.injective.ne hcd)

/-- `PaperLib.GardenAlgebra.kleinFourSubgroup` is a normal subgroup of `Equiv.Perm (Fin 4)`. -/
theorem kleinFourSubgroup_normal : kleinFourSubgroup.Normal where
  conj_mem a ha g := by
    rcases (mem_kleinFourSubgroup_iff a).mp ha with rfl | rfl | rfl | rfl
    · simp
    · exact conj_double_transposition_mem g _ 0 1 2 3 (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact conj_double_transposition_mem g _ 0 2 1 3 (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact conj_double_transposition_mem g _ 0 3 1 2 (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Every element of `PaperLib.GardenAlgebra.kleinFourSubgroup` squares to `1`. -/
theorem kleinFourSubgroup_mul_self (σ : Equiv.Perm (Fin 4)) (hσ : σ ∈ kleinFourSubgroup) :
    σ * σ = 1 := by
  rcases (mem_kleinFourSubgroup_iff σ).mp hσ with rfl | rfl | rfl | rfl <;> decide

/-- Every element of `PaperLib.GardenAlgebra.kleinFourSubgroup` is self-inverse. -/
theorem kleinFourSubgroup_inv_eq (σ : Equiv.Perm (Fin 4)) (hσ : σ ∈ kleinFourSubgroup) :
    σ⁻¹ = σ :=
  inv_eq_iff_mul_eq_one.mpr (kleinFourSubgroup_mul_self σ hσ)

/-- The six unordered permutation quartets $\{\mathcal{P}_{[1]}\}, \dots, \{\mathcal{P}_{[6]}\}$
partitioning $\mathfrak{S}_4$ into $4$-element cosets of $V_4$. -/
def permQuartet (k : Fin 6) : Finset (Equiv.Perm (Fin 4)) :=
  match k with
  | 0 => {c[0, 1, 2], c[0, 2, 3], c[0, 3, 1], c[1, 3, 2]}
  | 1 => {c[0, 1, 3], c[0, 2, 1], c[0, 3, 2], c[1, 2, 3]}
  | 2 => {c[0, 3], c[1, 2], c[0, 1, 3, 2], c[0, 2, 3, 1]}
  | 3 => {c[0, 2], c[1, 3], c[0, 1, 2, 3], c[0, 3, 2, 1]}
  | 4 => {c[0, 1], c[2, 3], c[0, 2, 1, 3], c[0, 3, 1, 2]}
  | 5 => {1, c[0, 1] * c[2, 3], c[0, 2] * c[1, 3], c[0, 3] * c[1, 2]}

/-- Explicit elements of `permQuartet 0`. -/
@[simp, grind =]
theorem permQuartet_zero :
    permQuartet 0 = {c[0, 1, 2], c[0, 2, 3], c[0, 3, 1], c[1, 3, 2]} := by
  rfl

/-- Explicit elements of `permQuartet 1`. -/
@[simp, grind =]
theorem permQuartet_one :
    permQuartet 1 = {c[0, 1, 3], c[0, 2, 1], c[0, 3, 2], c[1, 2, 3]} := by
  rfl

/-- Explicit elements of `permQuartet 2`. -/
@[simp, grind =]
theorem permQuartet_two :
    permQuartet 2 = {c[0, 3], c[1, 2], c[0, 1, 3, 2], c[0, 2, 3, 1]} := by
  rfl

/-- Explicit elements of `permQuartet 3`. -/
@[simp, grind =]
theorem permQuartet_three :
    permQuartet 3 = {c[0, 2], c[1, 3], c[0, 1, 2, 3], c[0, 3, 2, 1]} := by
  rfl

/-- Explicit elements of `permQuartet 4`. -/
@[simp, grind =]
theorem permQuartet_four :
    permQuartet 4 = {c[0, 1], c[2, 3], c[0, 2, 1, 3], c[0, 3, 1, 2]} := by
  rfl

/-- Explicit elements of `permQuartet 5` (the underlying set of `kleinFourSubgroup`). -/
@[simp, grind =]
theorem permQuartet_five :
    permQuartet 5 = {1, c[0, 1] * c[2, 3], c[0, 2] * c[1, 3], c[0, 3] * c[1, 2]} := by
  rfl

/-- Membership in `permQuartet 5` coincides with membership in `kleinFourSubgroup`. -/
theorem mem_permQuartet_five_iff (σ : Equiv.Perm (Fin 4)) :
    σ ∈ permQuartet 5 ↔ σ ∈ kleinFourSubgroup := by
  simp only [permQuartet_five, Finset.mem_insert, Finset.mem_singleton, mem_kleinFourSubgroup_iff]

/-- Every permutation quartet `permQuartet k` has cardinality `4`. -/
theorem card_permQuartet (k : Fin 6) : (permQuartet k).card = 4 := by
  fin_cases k <;> decide

/-- The Klein four-subgroup `kleinFourSubgroup` has order `4`. -/
theorem card_kleinFourSubgroup : Fintype.card kleinFourSubgroup = 4 := by
  rw [Fintype.card_of_subtype (permQuartet 5) mem_permQuartet_five_iff, card_permQuartet 5]

/-- Distinct permutation quartets `permQuartet j` and `permQuartet k` (`j ≠ k`) are disjoint. -/
theorem pairwise_disjoint_permQuartet :
    Pairwise fun j k ↦ Disjoint (permQuartet j) (permQuartet k) := by
  intro j k hjk
  fin_cases j <;> fin_cases k <;> first | exact absurd rfl hjk | decide

/-- The six permutation quartets cover all of `Equiv.Perm (Fin 4)`. -/
theorem biUnion_permQuartet_eq_univ :
    Finset.univ.biUnion permQuartet = Finset.univ := by
  apply Finset.eq_univ_of_card
  rw [Finset.card_biUnion (fun j _ k _ hjk ↦ pairwise_disjoint_permQuartet hjk)]
  simp only [card_permQuartet, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, Fintype.card_perm]
  decide

/-- Every permutation `σ : Equiv.Perm (Fin 4)` belongs to a unique quartet `permQuartet k`. -/
theorem existsUnique_permQuartet_mem (σ : Equiv.Perm (Fin 4)) :
    ∃! k : Fin 6, σ ∈ permQuartet k := by
  have hmem : σ ∈ Finset.univ.biUnion permQuartet := by
    rw [biUnion_permQuartet_eq_univ]
    exact Finset.mem_univ σ
  obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hmem
  refine ⟨k, hk, fun j hj ↦ ?_⟩
  by_contra hne
  exact Finset.disjoint_left.mp (pairwise_disjoint_permQuartet hne) hj hk

private def permQuartetRep : Fin 6 → Equiv.Perm (Fin 4)
  | 0 => c[0, 1, 2]
  | 1 => c[0, 1, 3]
  | 2 => c[0, 3]
  | 3 => c[0, 2]
  | 4 => c[0, 1]
  | 5 => 1

private theorem permQuartet_eq_image_rep (k : Fin 6) :
    permQuartet k = (permQuartet 5).image (· * permQuartetRep k) := by
  fin_cases k <;> decide

private theorem mem_permQuartet_iff_mul_inv_mem_kleinFour (k : Fin 6)
    (σ : Equiv.Perm (Fin 4)) :
    σ ∈ permQuartet k ↔ σ * (permQuartetRep k)⁻¹ ∈ kleinFourSubgroup := by
  rw [permQuartet_eq_image_rep k, Finset.mem_image]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [mem_permQuartet_five_iff] at hv
    simpa [mul_assoc] using hv
  · intro h
    refine ⟨σ * (permQuartetRep k)⁻¹, (mem_permQuartet_five_iff _).mpr h, ?_⟩
    simp [mul_assoc]

/-- Two permutations `σ, τ : Equiv.Perm (Fin 4)` lie in the same quartet `permQuartet k` if and
only if `σ * τ⁻¹ ∈ kleinFourSubgroup`. -/
theorem same_permQuartet_iff_mul_inv_mem_kleinFour (σ τ : Equiv.Perm (Fin 4)) :
    (∃ k : Fin 6, σ ∈ permQuartet k ∧ τ ∈ permQuartet k) ↔
      σ * τ⁻¹ ∈ kleinFourSubgroup := by
  constructor
  · rintro ⟨k, hσ, hτ⟩
    rw [mem_permQuartet_iff_mul_inv_mem_kleinFour] at hσ hτ
    have hmul : (σ * (permQuartetRep k)⁻¹) * (τ * (permQuartetRep k)⁻¹)⁻¹ ∈
        kleinFourSubgroup :=
      kleinFourSubgroup.mul_mem hσ (kleinFourSubgroup.inv_mem hτ)
    simpa [mul_assoc] using hmul
  · intro hστ
    obtain ⟨k, hτ, _⟩ := existsUnique_permQuartet_mem τ
    refine ⟨k, ?_, hτ⟩
    rw [mem_permQuartet_iff_mul_inv_mem_kleinFour] at hτ ⊢
    have hmul : (σ * τ⁻¹) * (τ * (permQuartetRep k)⁻¹) ∈ kleinFourSubgroup :=
      kleinFourSubgroup.mul_mem hστ hτ
    simpa [mul_assoc] using hmul

/-! ### 2. Skew-Symmetric Signed-Permutation Matrices and Quartet Disaggregation -/

private theorem signedPermToMatrix_apply_eq (w : SignedPerm 4) {r c : Fin 4}
    (h : r = w.perm c) : signedPermToMatrix ℝ w r c = if w.sign c then (-1 : ℝ) else 1 := by
  simp [signedPermToMatrix_apply, h.symm]

private theorem signedPermToMatrix_apply_ne (w : SignedPerm 4) {r c : Fin 4}
    (h : r ≠ w.perm c) : signedPermToMatrix ℝ w r c = 0 := by
  simp [signedPermToMatrix_apply, Ne.symm h]

private theorem perm_fin4_eq_of_values {σ τ : Equiv.Perm (Fin 4)}
    (h0 : σ 0 = τ 0) (h1 : σ 1 = τ 1) (h2 : σ 2 = τ 2) (h3 : σ 3 = τ 3) :
    σ = τ := by
  rw [Equiv.Perm.ext_iff]
  intro i
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
    assumption

private theorem fixedPointFree_involution_mem_kleinFour (σ : Equiv.Perm (Fin 4))
    (hinv : ∀ i : Fin 4, σ (σ i) = i) (hfp : ∀ i : Fin 4, σ i ≠ i) :
    σ ∈ kleinFourSubgroup ∧ σ ≠ 1 := by
  have hne : σ ≠ 1 := fun h ↦ hfp 0 (by simp [h])
  refine ⟨?_, hne⟩
  rw [mem_kleinFourSubgroup_iff]
  right
  rcases (by omega : σ 0 = 0 ∨ σ 0 = 1 ∨ σ 0 = 2 ∨ σ 0 = 3) with h0 | h0 | h0 | h0
  · exact absurd h0 (hfp 0)
  · have h1 : σ 1 = 0 := by simpa [h0] using hinv 0
    have h20 : σ 2 ≠ 0 := fun h ↦ absurd (σ.injective (h.trans h1.symm)) (by decide)
    have h21 : σ 2 ≠ 1 := fun h ↦ absurd (σ.injective (h.trans h0.symm)) (by decide)
    have h22 : σ 2 ≠ 2 := hfp 2
    have h2 : σ 2 = 3 := by omega
    have h3 : σ 3 = 2 := by simpa [h2] using hinv 2
    exact Or.inl (perm_fin4_eq_of_values (by rw [h0]; decide) (by rw [h1]; decide)
      (by rw [h2]; decide) (by rw [h3]; decide))
  · have h2 : σ 2 = 0 := by simpa [h0] using hinv 0
    have h10 : σ 1 ≠ 0 := fun h ↦ absurd (σ.injective (h.trans h2.symm)) (by decide)
    have h12 : σ 1 ≠ 2 := fun h ↦ absurd (σ.injective (h.trans h0.symm)) (by decide)
    have h11 : σ 1 ≠ 1 := hfp 1
    have h1 : σ 1 = 3 := by omega
    have h3 : σ 3 = 1 := by simpa [h1] using hinv 1
    exact Or.inr (Or.inl (perm_fin4_eq_of_values (by rw [h0]; decide) (by rw [h1]; decide)
      (by rw [h2]; decide) (by rw [h3]; decide)))
  · have h3 : σ 3 = 0 := by simpa [h0] using hinv 0
    have h10 : σ 1 ≠ 0 := fun h ↦ absurd (σ.injective (h.trans h3.symm)) (by decide)
    have h13 : σ 1 ≠ 3 := fun h ↦ absurd (σ.injective (h.trans h0.symm)) (by decide)
    have h11 : σ 1 ≠ 1 := hfp 1
    have h1 : σ 1 = 2 := by omega
    have h2 : σ 2 = 1 := by simpa [h1] using hinv 1
    exact Or.inr (Or.inr (perm_fin4_eq_of_values (by rw [h0]; decide) (by rw [h1]; decide)
      (by rw [h2]; decide) (by rw [h3]; decide)))

/-- Skew-symmetry characterization in `SignedPerm 4`: `signedPermToMatrix ℝ w` is skew-symmetric
($M^{\mathsf{T}} = -M$) if and only if `w.perm ∈ kleinFourSubgroup`, `w.perm ≠ 1`, and
`w.sign (w.perm i) = !w.sign i` for every `i : Fin 4`. -/
theorem skew_signedPermToMatrix_iff (w : SignedPerm 4) :
    (signedPermToMatrix ℝ w)ᵀ = - signedPermToMatrix ℝ w ↔
      w.perm ∈ kleinFourSubgroup ∧ w.perm ≠ 1 ∧ ∀ i : Fin 4, w.sign (w.perm i) = !w.sign i := by
  constructor
  · intro hskew
    have hinv : ∀ i : Fin 4, w.perm (w.perm i) = i := by
      intro i
      have hrc := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ ↦ M (w.perm i) i) hskew
      rw [Matrix.transpose_apply, Matrix.neg_apply, signedPermToMatrix_apply_eq w rfl] at hrc
      by_contra hne
      rw [signedPermToMatrix_apply_ne w (fun h ↦ hne h.symm)] at hrc
      cases hs : w.sign i <;> simp [hs] at hrc
    have hfp : ∀ i : Fin 4, w.perm i ≠ i := by
      intro i hi
      have hrc := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ ↦ M i i) hskew
      rw [Matrix.transpose_apply, Matrix.neg_apply,
        signedPermToMatrix_apply_eq w hi.symm] at hrc
      cases hs : w.sign i <;> simp [hs] at hrc <;> norm_num at hrc
    obtain ⟨hmem, hne⟩ := fixedPointFree_involution_mem_kleinFour w.perm hinv hfp
    refine ⟨hmem, hne, fun i ↦ ?_⟩
    have hrc := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ ↦ M (w.perm i) i) hskew
    rw [Matrix.transpose_apply, Matrix.neg_apply,
      signedPermToMatrix_apply_eq w (hinv i).symm,
      signedPermToMatrix_apply_eq w rfl] at hrc
    cases h1 : w.sign (w.perm i) <;> cases h2 : w.sign i
    · simp [h1, h2] at hrc
      norm_num at hrc
    · rfl
    · rfl
    · simp [h1, h2] at hrc
      norm_num at hrc
  · rintro ⟨hmem, _, hsign⟩
    have hinv_perm : w.perm⁻¹ = w.perm := kleinFourSubgroup_inv_eq w.perm hmem
    ext r c
    rw [Matrix.transpose_apply, Matrix.neg_apply]
    by_cases hrc : r = w.perm c
    · have hcr : c = w.perm r := by
        calc
          c = w.perm⁻¹ (w.perm c) := (w.perm.symm_apply_apply c).symm
          _ = w.perm r := by rw [← hrc, hinv_perm]
      rw [signedPermToMatrix_apply_eq w hcr, signedPermToMatrix_apply_eq w hrc,
        hrc, hsign c]
      cases hs : w.sign c <;> simp
    · have hcr : c ≠ w.perm r := by
        intro h
        apply hrc
        calc
          r = w.perm⁻¹ (w.perm r) := (w.perm.symm_apply_apply r).symm
          _ = w.perm c := by rw [← h, hinv_perm]
      rw [signedPermToMatrix_apply_ne w hcr, signedPermToMatrix_apply_ne w hrc, neg_zero]

/-- For any `w : SignedPerm 4`, `signedPermToMatrix ℝ w` squares to `-1` if and only if it is
skew-symmetric. -/
theorem signedPermToMatrix_sq_eq_neg_one_iff (w : SignedPerm 4) :
    signedPermToMatrix ℝ w * signedPermToMatrix ℝ w = -1 ↔
      (signedPermToMatrix ℝ w)ᵀ = - signedPermToMatrix ℝ w := by
  constructor
  · intro hsq
    calc
      (signedPermToMatrix ℝ w)ᵀ
        = 1 * (signedPermToMatrix ℝ w)ᵀ := (Matrix.one_mul _).symm
      _ = (-(signedPermToMatrix ℝ w * signedPermToMatrix ℝ w)) *
            (signedPermToMatrix ℝ w)ᵀ := by
            rw [hsq, neg_neg]
      _ = -(signedPermToMatrix ℝ w *
            (signedPermToMatrix ℝ w * (signedPermToMatrix ℝ w)ᵀ)) := by
            simp only [Matrix.neg_mul, mul_assoc]
      _ = - signedPermToMatrix ℝ w := by
            rw [signedPermToMatrix_mul_transpose ℝ, Matrix.mul_one]
  · intro hskew
    calc
      signedPermToMatrix ℝ w * signedPermToMatrix ℝ w
        = -(signedPermToMatrix ℝ w * (- signedPermToMatrix ℝ w)) := by
            simp only [Matrix.mul_neg, neg_neg]
      _ = -(signedPermToMatrix ℝ w * (signedPermToMatrix ℝ w)ᵀ) := by
            rw [hskew]
      _ = -1 := by
            rw [signedPermToMatrix_mul_transpose ℝ]

/-- Non-vacuity witness: `quatSignedPerm 1` yields a skew-symmetric signed-permutation matrix. -/
theorem exists_skew_signedPermToMatrix :
    ∃ w : SignedPerm 4, (signedPermToMatrix ℝ w)ᵀ = - signedPermToMatrix ℝ w := by
  refine ⟨⟨c[0, 1] * c[2, 3], ![false, true, false, true]⟩, ?_⟩
  rw [skew_signedPermToMatrix_iff]
  refine ⟨by simp [mem_kleinFourSubgroup_iff], by decide, fun i ↦ ?_⟩
  fin_cases i <;> decide

/-- Non-tautology witness: the identity signed permutation is not skew-symmetric. -/
theorem not_skew_signedPermToMatrix_one :
    ¬ ((signedPermToMatrix ℝ (1 : SignedPerm 4))ᵀ = - signedPermToMatrix ℝ 1) := by
  rw [skew_signedPermToMatrix_iff]
  rintro ⟨_, hne, _⟩
  exact hne rfl

/-- **Main Quartet Disaggregation Theorem**: for any `(4, 4)` signed-permutation Garden algebra
`(L, Rsp)` over `ℝ`,
1. `Rsp i = (L i)⁻¹` for every `i : Fin 4`,
2. the underlying permutations `fun i ↦ (L i).perm` are pairwise distinct, and
3. the image `Finset.image (fun i ↦ (L i).perm) Finset.univ` equals `permQuartet k` for a unique
   quartet index `k : Fin 6`. -/
theorem gardenAlgebra_signedPerm_quartet
    (L Rsp : Fin 4 → SignedPerm 4)
    (h : IsGardenAlgebra 4 4 (fun i ↦ signedPermToMatrix ℝ (L i))
      (fun i ↦ signedPermToMatrix ℝ (Rsp i))) :
    (∀ i : Fin 4, Rsp i = (L i)⁻¹) ∧
      Function.Injective (fun i ↦ (L i).perm) ∧
      (∃! k : Fin 6, Finset.image (fun i ↦ (L i).perm) Finset.univ = permQuartet k) := by
  have hRsp : ∀ i : Fin 4, Rsp i = (L i)⁻¹ := by
    intro i
    have hinv := (h.right_eq_inv two_ne_zero i).1
    rw [signedPermToMatrix_inv ℝ] at hinv
    exact signedPermToMatrix_injective ℝ two_ne_zero hinv
  have hpair : ∀ i j : Fin 4, i ≠ j →
      (L i).perm * (L j).perm⁻¹ ∈ kleinFourSubgroup ∧ (L i).perm * (L j).perm⁻¹ ≠ 1 := by
    intro i j hij
    have hanti := h.left_mul_right_anticomm hij
    rw [hRsp i, hRsp j] at hanti
    let w : SignedPerm 4 := L i * (L j)⁻¹
    have hwinv : w⁻¹ = L j * (L i)⁻¹ :=
      inv_eq_iff_mul_eq_one.mpr (by simp [w, mul_assoc])
    have hskew : (signedPermToMatrix ℝ w)ᵀ = - signedPermToMatrix ℝ w := by
      rw [← signedPermToMatrix_inv_eq_transpose, hwinv]
      simp only [w, map_mul (signedPermToMatrix ℝ)]
      exact eq_neg_of_add_eq_zero_right hanti
    obtain ⟨hmem, hne, _⟩ := (skew_signedPermToMatrix_iff w).mp hskew
    simpa [w] using ⟨hmem, hne⟩
  have hinj : Function.Injective (fun i ↦ (L i).perm) := by
    intro i j hij
    dsimp only at hij
    by_contra hne
    have h1 := (hpair i j hne).2
    apply h1
    rw [hij, mul_inv_cancel]
  refine ⟨hRsp, hinj, ?_⟩
  obtain ⟨k, hk0, _⟩ := existsUnique_permQuartet_mem (L 0).perm
  refine ⟨k, ?_, fun k' hk' ↦ ?_⟩
  · apply Finset.eq_of_subset_of_card_le
    · intro σ hσ
      rw [Finset.mem_image] at hσ
      obtain ⟨i, _, rfl⟩ := hσ
      by_cases hi : i = 0
      · subst hi
        exact hk0
      · have hmem : (L i).perm * (L 0).perm⁻¹ ∈ kleinFourSubgroup := (hpair i 0 hi).1
        obtain ⟨k', hki, hk0'⟩ := (same_permQuartet_iff_mul_inv_mem_kleinFour _ _).mpr hmem
        have hkk' : k' = k := by
          by_contra hne
          exact Finset.disjoint_left.mp (pairwise_disjoint_permQuartet hne) hk0' hk0
        exact hkk' ▸ hki
    · rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_fin, card_permQuartet k]
  · have hmem0 : (L 0).perm ∈ Finset.image (fun i ↦ (L i).perm) Finset.univ :=
      Finset.mem_image_of_mem _ (Finset.mem_univ 0)
    have hk0' : (L 0).perm ∈ permQuartet k' := hk' ▸ hmem0
    by_contra hne
    exact Finset.disjoint_left.mp (pairwise_disjoint_permQuartet hne) hk0' hk0

private theorem signedPermToMatrix_antidiag_eq_zero {a b : SignedPerm 4}
    (hperm : (a * b⁻¹).perm = (b * a⁻¹).perm)
    (hsign : ∀ c : Fin 4, (a * b⁻¹).sign c = !(b * a⁻¹).sign c) :
    signedPermToMatrix ℝ a * signedPermToMatrix ℝ b⁻¹ +
      signedPermToMatrix ℝ b * signedPermToMatrix ℝ a⁻¹ = 0 := by
  rw [← map_mul (signedPermToMatrix ℝ), ← map_mul (signedPermToMatrix ℝ)]
  ext r c
  rw [Matrix.add_apply, Matrix.zero_apply, signedPermToMatrix_apply,
    signedPermToMatrix_apply, hperm, hsign]
  cases hs : (b * a⁻¹).sign c <;> simp

private def quatSignedPerm : Fin 4 → SignedPerm 4
  | 0 => ⟨1, ![false, false, false, false]⟩
  | 1 => ⟨c[0, 1] * c[2, 3], ![false, true, false, true]⟩
  | 2 => ⟨c[0, 2] * c[1, 3], ![false, true, true, false]⟩
  | 3 => ⟨c[0, 3] * c[1, 2], ![false, false, true, true]⟩

private theorem quatSignedPerm_isGardenAlgebra :
    IsGardenAlgebra 4 4 (fun i ↦ signedPermToMatrix ℝ (quatSignedPerm i))
      (fun i ↦ signedPermToMatrix ℝ (quatSignedPerm i)⁻¹) := by
  rw [isGardenAlgebra_iff_left_mul_right two_ne_zero]
  intro i j
  by_cases hij : i = j
  · subst hij
    rw [← map_mul (signedPermToMatrix ℝ), mul_inv_cancel, map_one (signedPermToMatrix ℝ)]
    simp [two_smul]
  · simp only [hij, ↓reduceIte, zero_smul]
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | exact signedPermToMatrix_antidiag_eq_zero (by decide) (by decide)

private theorem quatSignedPerm_quartet :
    Finset.image (fun i ↦ (quatSignedPerm i).perm) Finset.univ = permQuartet 5 := by
  decide

/-- **Converse Realizability Theorem**: for every quartet index `k : Fin 6`, there exists a
`4`-tuple `L : Fin 4 → SignedPerm 4` such that `(L, fun i ↦ (L i)⁻¹)` forms a $(4, 4)$
signed-permutation Garden algebra whose underlying permutations equal `permQuartet k`. -/
theorem exists_gardenAlgebra_in_permQuartet (k : Fin 6) :
    ∃ L : Fin 4 → SignedPerm 4,
      IsGardenAlgebra 4 4 (fun i ↦ signedPermToMatrix ℝ (L i))
        (fun i ↦ signedPermToMatrix ℝ (L i)⁻¹) ∧
      Finset.image (fun i ↦ (L i).perm) Finset.univ = permQuartet k := by
  let g : SignedPerm 4 := ⟨permQuartetRep k, fun _ ↦ false⟩
  let L : Fin 4 → SignedPerm 4 := fun i ↦ quatSignedPerm i * g
  refine ⟨L, ?_, ?_⟩
  · let V : Matrix (Fin 4) (Fin 4) ℝ := signedPermToMatrix ℝ g⁻¹
    have hVg : V * signedPermToMatrix ℝ g = 1 := by
      rw [← map_mul (signedPermToMatrix ℝ), inv_mul_cancel, map_one (signedPermToMatrix ℝ)]
    have hgV : signedPermToMatrix ℝ g * V = 1 := by
      rw [← map_mul (signedPermToMatrix ℝ), mul_inv_cancel, map_one (signedPermToMatrix ℝ)]
    have hV : IsUnit V := ⟨⟨V, signedPermToMatrix ℝ g, hVg, hgV⟩, rfl⟩
    have hVinv : V⁻¹ = signedPermToMatrix ℝ g :=
      Matrix.inv_eq_right_inv hVg
    have hconj := quatSignedPerm_isGardenAlgebra.conj isUnit_one hV
    have hL : (fun i ↦ (1 : Matrix (Fin 4) (Fin 4) ℝ) *
        signedPermToMatrix ℝ (quatSignedPerm i) * V⁻¹) =
        (fun i ↦ signedPermToMatrix ℝ (L i)) := by
      ext i r c
      rw [Matrix.one_mul, hVinv, ← map_mul (signedPermToMatrix ℝ)]
    have hR : (fun i ↦ V * signedPermToMatrix ℝ (quatSignedPerm i)⁻¹ *
        (1 : Matrix (Fin 4) (Fin 4) ℝ)⁻¹) =
        (fun i ↦ signedPermToMatrix ℝ (L i)⁻¹) := by
      ext i r c
      have hinv : g⁻¹ * (quatSignedPerm i)⁻¹ = (L i)⁻¹ :=
        (inv_eq_iff_mul_eq_one.mpr (by
          dsimp only [L]
          rw [mul_assoc, mul_inv_cancel_left, mul_inv_cancel])).symm
      rw [inv_one, Matrix.mul_one, ← map_mul (signedPermToMatrix ℝ), hinv]
    rwa [hL, hR] at hconj
  · have himg : Finset.image (fun i ↦ (L i).perm) Finset.univ =
        (Finset.image (fun i ↦ (quatSignedPerm i).perm) Finset.univ).image
          (· * permQuartetRep k) := by
      rw [Finset.image_image]
      rfl
    rw [himg, quatSignedPerm_quartet, ← permQuartet_eq_image_rep k]

/-- The underlying permutations of `PaperLib.GardenAlgebra.chiralMultipletSignedPerm` realize
`permQuartet 0`. -/
theorem chiralMultiplet_quartet :
    Finset.image (fun i ↦ (chiralMultipletSignedPerm i).perm) Finset.univ = permQuartet 0 := by
  decide

/-! ### 3. Hodge Star / Cycle-Reversal Duality -/

/-- Cycle-reversal (Hodge star) involution on `Equiv.Perm (Fin 4)`, given by group inversion
$\sigma^* = \sigma^{-1}$. -/
def hodgeStarPerm (σ : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 4) :=
  σ⁻¹

/-- Evaluation of `PaperLib.GardenAlgebra.hodgeStarPerm`. -/
theorem hodgeStarPerm_apply (σ : Equiv.Perm (Fin 4)) :
    hodgeStarPerm σ = σ⁻¹ := by
  rfl

/-- `PaperLib.GardenAlgebra.hodgeStarPerm` is an involution on `Equiv.Perm (Fin 4)`. -/
theorem hodgeStarPerm_involutive :
    Function.Involutive hodgeStarPerm := by
  exact inv_involutive

/-- Elementwise cycle-reversal (Hodge star) involution on finite subsets of `Equiv.Perm (Fin 4)`. -/
def hodgeStarQuartet (S : Finset (Equiv.Perm (Fin 4))) : Finset (Equiv.Perm (Fin 4)) :=
  S.image hodgeStarPerm

/-- Membership characterization for `PaperLib.GardenAlgebra.hodgeStarQuartet`. -/
@[simp, grind =]
theorem mem_hodgeStarQuartet_iff (S : Finset (Equiv.Perm (Fin 4))) (σ : Equiv.Perm (Fin 4)) :
    σ ∈ hodgeStarQuartet S ↔ σ⁻¹ ∈ S := by
  unfold hodgeStarQuartet hodgeStarPerm
  rw [Finset.mem_image]
  exact ⟨fun ⟨τ, hτ, h⟩ ↦ h ▸ (inv_inv τ).symm ▸ hτ, fun h ↦ ⟨σ⁻¹, h, inv_inv σ⟩⟩

/-- `PaperLib.GardenAlgebra.hodgeStarQuartet` is an involution on `Finset (Equiv.Perm (Fin 4))`. -/
theorem hodgeStarQuartet_involutive :
    Function.Involutive hodgeStarQuartet := by
  intro S
  ext σ
  simp [mem_hodgeStarQuartet_iff]

/-- Cycle reversal maps `permQuartet 0` to `permQuartet 1`. -/
theorem hodgeStarQuartet_permQuartet_zero :
    hodgeStarQuartet (permQuartet 0) = permQuartet 1 := by
  decide

/-- Cycle reversal maps `permQuartet 1` to `permQuartet 0`. -/
theorem hodgeStarQuartet_permQuartet_one :
    hodgeStarQuartet (permQuartet 1) = permQuartet 0 := by
  decide

/-- Cycle reversal fixes `permQuartet 2`. -/
theorem hodgeStarQuartet_permQuartet_two :
    hodgeStarQuartet (permQuartet 2) = permQuartet 2 := by
  decide

/-- Cycle reversal fixes `permQuartet 3`. -/
theorem hodgeStarQuartet_permQuartet_three :
    hodgeStarQuartet (permQuartet 3) = permQuartet 3 := by
  decide

/-- Cycle reversal fixes `permQuartet 4`. -/
theorem hodgeStarQuartet_permQuartet_four :
    hodgeStarQuartet (permQuartet 4) = permQuartet 4 := by
  decide

/-- Cycle reversal fixes `permQuartet 5` ($V_4$). -/
theorem hodgeStarQuartet_permQuartet_five :
    hodgeStarQuartet (permQuartet 5) = permQuartet 5 := by
  decide

/-- If `L : Fin 4 → SignedPerm 4` realizes quartet `k`, then the inverted family
`fun i ↦ (L i)⁻¹` (corresponding to transposed matrices $R_i = L_i^{\mathsf{T}}$) realizes
`hodgeStarQuartet (permQuartet k)`. -/
theorem hodgeStarQuartet_realized_by_inv (k : Fin 6) (L : Fin 4 → SignedPerm 4)
    (hGA : IsGardenAlgebra 4 4 (fun i ↦ signedPermToMatrix ℝ (L i))
      (fun i ↦ signedPermToMatrix ℝ (L i)⁻¹))
    (hQ : Finset.image (fun i ↦ (L i).perm) Finset.univ = permQuartet k) :
    IsGardenAlgebra 4 4 (fun i ↦ signedPermToMatrix ℝ (L i)⁻¹)
      (fun i ↦ signedPermToMatrix ℝ ((L i)⁻¹)⁻¹) ∧
      Finset.image (fun i ↦ ((L i)⁻¹).perm) Finset.univ =
        hodgeStarQuartet (permQuartet k) := by
  refine ⟨?_, ?_⟩
  · rw [isGardenAlgebra_iff] at hGA ⊢
    refine ⟨?_, ?_⟩
    · intro i j
      simpa only [inv_inv] using hGA.2 i j
    · intro i j
      simpa only [inv_inv] using hGA.1 i j
  · unfold hodgeStarQuartet
    rw [← hQ, Finset.image_image]
    rfl

/-- Inverting the chiral supermultiplet realization yields a Garden algebra realizing the
Hodge-dual quartet `permQuartet 1`. -/
theorem chiralMultiplet_dual_quartet :
    IsGardenAlgebra 4 4 (fun i ↦ signedPermToMatrix ℝ (chiralMultipletSignedPerm i)⁻¹)
      (fun i ↦ signedPermToMatrix ℝ ((chiralMultipletSignedPerm i)⁻¹)⁻¹) ∧
      Finset.image (fun i ↦ ((chiralMultipletSignedPerm i)⁻¹).perm) Finset.univ =
        permQuartet 1 := by
  have hGA :
      IsGardenAlgebra 4 4 (fun i ↦ signedPermToMatrix ℝ (chiralMultipletSignedPerm i))
        (fun i ↦ signedPermToMatrix ℝ (chiralMultipletSignedPerm i)⁻¹) := by
    simpa only [← signedPermToMatrix_inv_eq_transpose] using
      chiralMultipletSignedPerm_isGardenAlgebra
  simpa only [hodgeStarQuartet_permQuartet_zero] using
    hodgeStarQuartet_realized_by_inv 0 chiralMultipletSignedPerm hGA chiralMultiplet_quartet

end PaperLib.GardenAlgebra
