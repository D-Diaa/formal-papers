module

public import PaperLib.Combinatorics.PermutationTriple.SingleCycle.Generation
import Mathlib.GroupTheory.GroupAction.Jordan
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# Sharpness Witnesses for Genus-Zero Single-Cycle Permutation Triples

This module provides explicit compiling witnesses establishing the sharpness of every exception
and hypothesis in `PaperLib.Combinatorics.PermutationTriple.SingleCycle.Commutator` and
`PaperLib.Combinatorics.PermutationTriple.SingleCycle.Generation`:

1. **Type `(3; 3, 2, 2)`**: `iteratedCommutator = 1` and `iteratedCommutatorNormalClosure = ⊥`,
   showing the exclusion `(d, e₁) ≠ (3, 3)` is sharp for both commutator nontriviality and normal
   closure generation.
2. **Type `(4; 3, 3, 3)`**: `monodromyGroup = alternatingGroup (Fin 4)` and
   `iteratedCommutator ≠ 1`, yet `Nat.card iteratedCommutatorNormalClosure = 4 < 12` (the Klein
   four-group `V₄`), showing the exclusion `(d, e₁) ≠ (4, 3)` is sharp for the normal closure
   theorem.
3. **Type `(6; 4, 4, 5)`**: `IsPrimitive` holds unconditionally, yet the monodromy group preserves
   a 1-factorization of `K₆` into five perfect matchings, yielding an explicit isomorphism
   `monodromyGroup ≃* Perm (Fin 5)` of order `120 < 360 = |A₆|`, hence
   `¬ alternatingGroup (Fin 6) ≤ monodromyGroup` and
   `iteratedCommutatorNormalClosure ≠ alternatingGroup (Fin 6)`.
4. **Imprimitive degree-4 non-single-cycle witness**: `ofTwo (finRotate 4) (finRotate 4)` is
   connected with nontrivial block `{0, 2}`, proving `¬ IsPrimitive` when the single-cycle
   hypothesis is dropped.

## Main declarations

* `TauCeti.PermutationTriple.iteratedCommutator_singleCycleTriple_3_3_2_2`,
  `TauCeti.PermutationTriple.iteratedCommutatorNormalClosure_singleCycleTriple_3_3_2_2`:
  `(3; 3, 2, 2)` trivial-commutator witness.
* `TauCeti.PermutationTriple.monodromyGroup_singleCycleTriple_4_3_3_3`,
  `TauCeti.PermutationTriple.iteratedCommutator_singleCycleTriple_4_3_3_3_ne_one`,
  `TauCeti.PermutationTriple.card_iteratedCommutatorNormalClosure_singleCycleTriple_4_3_3_3`,
  `TauCeti.PermutationTriple.iteratedCommutatorNormalClosure_singleCycleTriple_4_3_3_3_ne`:
  `(4; 3, 3, 3)` Klein four-group witness.
* `TauCeti.PermutationTriple.isPrimitive_singleCycleTriple_6_4_4_5`,
  `TauCeti.PermutationTriple.monodromyGroupSingleCycleTriple6445MulEquiv`,
  `TauCeti.PermutationTriple.card_monodromyGroup_singleCycleTriple_6_4_4_5`,
  `TauCeti.PermutationTriple.not_alternatingGroup_le_monodromyGroup_singleCycleTriple_6_4_4_5`,
  `TauCeti.PermutationTriple.iteratedCommutatorNormalClosure_singleCycleTriple_6_4_4_5_ne`:
  `(6; 4, 4, 5)` primitive `PGL₂(5) ≅ S₅` witness.
* `TauCeti.PermutationTriple.not_isPrimitive_ofTwo_finRotate_four`: connected imprimitive
  non-single-cycle witness.
-/

public section

namespace TauCeti

namespace PermutationTriple

open Equiv Equiv.Perm Finset _root_.MulAction Subgroup
open scoped commutatorElement Pointwise

/-! ### Witness 1: `(3; 3, 2, 2)` trivial iterated commutator -/

/-- Genus-zero single-cycle data witness for `(3; 3, 2, 2)`. -/
theorem isGenusZeroSingleCycleData_3_3_2_2 : IsGenusZeroSingleCycleData 3 3 2 2 := by
  rw [isGenusZeroSingleCycleData_iff]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- For type `(3; 3, 2, 2)`, the iterated commutator is trivial. -/
theorem iteratedCommutator_singleCycleTriple_3_3_2_2 :
    (singleCycleTriple 3 3 2 2 isGenusZeroSingleCycleData_3_3_2_2).iteratedCommutator = 1 := by
  by_contra hne
  exact ((iteratedCommutator_ne_one_iff isGenusZeroSingleCycleData_3_3_2_2
    (isConnected_singleCycleTriple _) (isSingleCycleOfLengths_singleCycleTriple _)).mp hne)
    ⟨rfl, rfl⟩

/-- For type `(3; 3, 2, 2)`, the normal closure of the iterated commutator is `⊥`. -/
theorem iteratedCommutatorNormalClosure_singleCycleTriple_3_3_2_2 :
    (singleCycleTriple 3 3 2 2 isGenusZeroSingleCycleData_3_3_2_2).iteratedCommutatorNormalClosure =
      ⊥ := by
  rw [iteratedCommutatorNormalClosure_eq_closure_conjugates,
    iteratedCommutator_singleCycleTriple_3_3_2_2]
  rw [eq_bot_iff, closure_le]
  rintro σ ⟨g, -, rfl⟩
  simp

/-! ### Witness 2: `(4; 3, 3, 3)` Klein four-group normal closure -/

/-- Genus-zero single-cycle data witness for `(4; 3, 3, 3)`. -/
theorem isGenusZeroSingleCycleData_4_3_3_3 : IsGenusZeroSingleCycleData 4 3 3 3 := by
  rw [isGenusZeroSingleCycleData_iff]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- For type `(4; 3, 3, 3)`, the monodromy group equals `A₄`. -/
theorem monodromyGroup_singleCycleTriple_4_3_3_3 :
    (singleCycleTriple 4 3 3 3 isGenusZeroSingleCycleData_4_3_3_3).monodromyGroup =
      alternatingGroup (Fin 4) :=
  monodromyGroup_eq_alternatingGroup_of_odd isGenusZeroSingleCycleData_4_3_3_3
    (isConnected_singleCycleTriple _) (isSingleCycleOfLengths_singleCycleTriple _)
    ⟨1, rfl⟩ ⟨1, rfl⟩ ⟨1, rfl⟩

/-- For type `(4; 3, 3, 3)`, the iterated commutator is nontrivial. -/
theorem iteratedCommutator_singleCycleTriple_4_3_3_3_ne_one :
    (singleCycleTriple 4 3 3 3 isGenusZeroSingleCycleData_4_3_3_3).iteratedCommutator ≠ 1 :=
  (iteratedCommutator_ne_one_iff isGenusZeroSingleCycleData_4_3_3_3
    (isConnected_singleCycleTriple _) (isSingleCycleOfLengths_singleCycleTriple _)).mpr
    (by decide)

/-- The Klein four-subgroup of `Perm (Fin 4)` consisting of `1` and the three double
transpositions. -/
private def kleinFourSubgroup : Subgroup (Perm (Fin 4)) where
  carrier := {σ : Perm (Fin 4) | σ = 1 ∨ σ = swap 0 1 * swap 2 3 ∨
    σ = swap 0 2 * swap 1 3 ∨ σ = swap 0 3 * swap 1 2}
  one_mem' := Or.inl rfl
  mul_mem' {a b} ha hb := by
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
    all_goals first
      | exact Or.inl (by decide)
      | exact Or.inr (Or.inl (by decide))
      | exact Or.inr (Or.inr (Or.inl (by decide)))
      | exact Or.inr (Or.inr (Or.inr (by decide)))
  inv_mem' {a} ha := by
    rcases ha with rfl | rfl | rfl | rfl
    · exact Or.inl (by decide)
    · exact Or.inr (Or.inl (by decide))
    · exact Or.inr (Or.inr (Or.inl (by decide)))
    · exact Or.inr (Or.inr (Or.inr (by decide)))

private theorem kleinFourSubgroup_normal : kleinFourSubgroup.Normal := by
  refine ⟨fun σ hσ g => ?_⟩
  let N : Subgroup (Perm (Fin 4)) :=
    { carrier := {g : Perm (Fin 4) | ∀ τ ∈ kleinFourSubgroup, g * τ * g⁻¹ ∈ kleinFourSubgroup}
      one_mem' := fun τ hτ => by simpa using hτ
      mul_mem' := fun {x y} hx hy τ hτ => by
        have : (x * y) * τ * (x * y)⁻¹ = x * (y * τ * y⁻¹) * x⁻¹ := by group
        rw [this]; exact hx _ (hy τ hτ)
      inv_mem' := fun {x} hx τ hτ => by
        have h24 : x ^ 24 = 1 := by
          have hdvd : orderOf x ∣ 24 := by
            have := orderOf_dvd_natCard x
            rwa [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin] at this
          rcases hdvd with ⟨k, hk⟩
          rw [hk, pow_mul, pow_orderOf_eq_one, one_pow]
        have hinv : x⁻¹ = x ^ 23 := by
          apply mul_left_cancel (a := x)
          rw [mul_inv_cancel, ← pow_succ', h24]
        have hpow : ∀ m : ℕ, ∀ ρ ∈ kleinFourSubgroup,
            (x ^ m) * ρ * (x ^ m)⁻¹ ∈ kleinFourSubgroup := by
          intro m
          induction m with
          | zero => intro ρ hρ; simpa using hρ
          | succ m ih =>
            intro ρ hρ
            have : (x ^ (m + 1)) * ρ * (x ^ (m + 1))⁻¹ =
                x * ((x ^ m) * ρ * (x ^ m)⁻¹) * x⁻¹ := by
              rw [pow_succ']; group
            rw [this]; exact hx _ (ih ρ hρ)
        rw [hinv]; exact hpow 23 τ hτ }
  have hN_top : N = ⊤ := by
    rw [eq_top_iff, ← Equiv.Perm.closure_isSwap, closure_le]
    rintro s ⟨a, b, -, rfl⟩ τ hτ
    fin_cases a <;> fin_cases b <;> rcases hτ with rfl | rfl | rfl | rfl
    all_goals first
      | exact Or.inl (by decide)
      | exact Or.inr (Or.inl (by decide))
      | exact Or.inr (Or.inr (Or.inl (by decide)))
      | exact Or.inr (Or.inr (Or.inr (by decide)))
  have hgN : g ∈ N := by rw [hN_top]; trivial
  exact hgN σ hσ

/-- For type `(4; 3, 3, 3)`, the normal closure of `iteratedCommutator` in `monodromyGroup` has
cardinality `4` (it is the Klein four-group `V₄`, strictly smaller than `A₄` of order `12`). -/
theorem card_iteratedCommutatorNormalClosure_singleCycleTriple_4_3_3_3 :
    Nat.card (singleCycleTriple 4 3 3 3
      isGenusZeroSingleCycleData_4_3_3_3).iteratedCommutatorNormalClosure = 4 := by
  set s := singleCycleTriple 4 3 3 3 isGenusZeroSingleCycleData_4_3_3_3
  have hc := singleCycleTriple_comm_σ1_σinf_of_lt isGenusZeroSingleCycleData_4_3_3_3
    (by omega) (by omega) (by omega)
  have hs0_tab : ∀ x : Fin 4, s.σ0 x = (![3, 1, 0, 2] : Fin 4 → Fin 4) x := fun x => by
    fin_cases x <;> simp [s, singleCycleTriple_σ0_apply]
  have hcm : ⁅s.σ1, s.σinf⁆ = swap (0 : Fin 4) 1 * swap 2 3 := by rw [hc]; rfl
  have hβ : s.iteratedCommutator = swap (0 : Fin 4) 3 * swap 1 2 := by
    have hmul : s.σ0 * ⁅s.σ1, s.σinf⁆ =
        (swap (0 : Fin 4) 3 * swap 1 2) * ⁅s.σ1, s.σinf⁆ * s.σ0 := by
      rw [hcm]
      ext x; simp only [Perm.mul_apply, hs0_tab]; fin_cases x <;> rfl
    rw [iteratedCommutator_def, commutatorElement_def, hmul]; group
  have hβ_mem_V4 : s.iteratedCommutator ∈ kleinFourSubgroup := by
    rw [hβ]; exact Or.inr (Or.inr (Or.inr rfl))
  have hle : s.iteratedCommutatorNormalClosure ≤ kleinFourSubgroup := by
    rw [iteratedCommutatorNormalClosure_eq_closure_conjugates, closure_le]
    rintro σ ⟨g, -, rfl⟩
    exact kleinFourSubgroup_normal.conj_mem _ hβ_mem_V4 g
  have hge : kleinFourSubgroup ≤ s.iteratedCommutatorNormalClosure := by
    have h1_mem : swap (0 : Fin 4) 3 * swap 1 2 ∈ s.iteratedCommutatorNormalClosure :=
      hβ ▸ s.iteratedCommutator_mem_iteratedCommutatorNormalClosure
    have h2_eq : s.σ0 * s.iteratedCommutator * s.σ0⁻¹ = swap (0 : Fin 4) 1 * swap 2 3 := by
      have hmul : s.σ0 * s.iteratedCommutator = (swap (0 : Fin 4) 1 * swap 2 3) * s.σ0 := by
        rw [hβ]; ext x; simp only [Perm.mul_apply, hs0_tab]; fin_cases x <;> rfl
      rw [hmul]; group
    have h3_eq : s.σ0 * (swap (0 : Fin 4) 1 * swap 2 3) * s.σ0⁻¹ =
        swap (0 : Fin 4) 2 * swap 1 3 := by
      have hmul : s.σ0 * (swap (0 : Fin 4) 1 * swap 2 3) =
          (swap (0 : Fin 4) 2 * swap 1 3) * s.σ0 := by
        ext x; simp only [Perm.mul_apply, hs0_tab]; fin_cases x <;> rfl
      rw [hmul]; group
    have h2_mem : swap (0 : Fin 4) 1 * swap 2 3 ∈ s.iteratedCommutatorNormalClosure :=
      h2_eq ▸ conj_mem_iteratedCommutatorNormalClosure s.σ0_mem_monodromyGroup
        s.iteratedCommutator_mem_iteratedCommutatorNormalClosure
    have h3_mem : swap (0 : Fin 4) 2 * swap 1 3 ∈ s.iteratedCommutatorNormalClosure :=
      h3_eq ▸ conj_mem_iteratedCommutatorNormalClosure s.σ0_mem_monodromyGroup h2_mem
    intro σ hσ
    rcases hσ with rfl | rfl | rfl | rfl
    · exact one_mem _
    · exact h2_mem
    · exact h3_mem
    · exact h1_mem
  have heq : s.iteratedCommutatorNormalClosure = kleinFourSubgroup := le_antisymm hle hge
  rw [heq]
  -- `kleinFourSubgroup` acts regularly on `Fin 4`, so `σ ↦ σ 0` is a bijection `V₄ ≃ Fin 4`.
  have hbij : Function.Bijective (fun σ : kleinFourSubgroup => (σ : Perm (Fin 4)) 0) := by
    constructor
    · intro a b hab
      apply Subtype.ext
      have hab0 : (a : Perm (Fin 4)) 0 = (b : Perm (Fin 4)) 0 := hab
      rcases a.2 with ha | ha | ha | ha <;> rcases b.2 with hb | hb | hb | hb
      all_goals rw [ha, hb] at hab0 ⊢
      all_goals exact absurd hab0 (by decide)
    · intro y
      fin_cases y
      · exact ⟨⟨1, Or.inl rfl⟩, rfl⟩
      · exact ⟨⟨swap 0 1 * swap 2 3, Or.inr (Or.inl rfl)⟩, by decide⟩
      · exact ⟨⟨swap 0 2 * swap 1 3, Or.inr (Or.inr (Or.inl rfl))⟩, by decide⟩
      · exact ⟨⟨swap 0 3 * swap 1 2, Or.inr (Or.inr (Or.inr rfl))⟩, by decide⟩
  simpa using Nat.card_congr (Equiv.ofBijective _ hbij)

/-- For type `(4; 3, 3, 3)`, the normal closure of `iteratedCommutator` is strictly smaller than
`alternatingGroup (Fin 4)`. -/
theorem iteratedCommutatorNormalClosure_singleCycleTriple_4_3_3_3_ne :
    (singleCycleTriple 4 3 3 3 isGenusZeroSingleCycleData_4_3_3_3).iteratedCommutatorNormalClosure ≠
      alternatingGroup (Fin 4) := by
  intro heq
  have h4 := card_iteratedCommutatorNormalClosure_singleCycleTriple_4_3_3_3
  rw [heq, nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin] at h4
  norm_num [Nat.factorial] at h4

/-! ### Witness 3: `(6; 4, 4, 5)` primitive `PGL₂(5) ≅ S₅` witness -/

/-- Genus-zero single-cycle data witness for `(6; 4, 4, 5)`. -/
theorem isGenusZeroSingleCycleData_6_4_4_5 : IsGenusZeroSingleCycleData 6 4 4 5 := by
  rw [isGenusZeroSingleCycleData_iff]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- Type `(6; 4, 4, 5)` is still **primitive** (a sharp demonstration that `(6; 4, 4, 5)` fails
`alternatingGroup ≤ monodromyGroup` for `PGL₂(5) ≅ S₅` reasons, not imprimitivity). -/
theorem isPrimitive_singleCycleTriple_6_4_4_5 :
    (singleCycleTriple 6 4 4 5 isGenusZeroSingleCycleData_6_4_4_5).IsPrimitive :=
  isPrimitive_singleCycleTriple isGenusZeroSingleCycleData_6_4_4_5

/-- The five fixed-point-free involutions in `Perm (Fin 6)` forming a 1-factorization of `K₆`
preserved by the monodromy group of `singleCycleTriple 6 4 4 5`. -/
private def k6Matching : Fin 5 → Perm (Fin 6)
  | 0 => swap 0 1 * swap 2 4 * swap 3 5
  | 1 => swap 0 2 * swap 1 5 * swap 3 4
  | 2 => swap 0 3 * swap 1 2 * swap 4 5
  | 3 => swap 0 4 * swap 1 3 * swap 2 5
  | 4 => swap 0 5 * swap 1 4 * swap 2 3

private theorem k6Matching_injective : Function.Injective k6Matching := by
  intro i j hij
  have h0 := congrArg (fun g : Perm (Fin 6) => g 0) hij
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h0 (by decide)

private theorem k6Matching_centralizer_eq_one (g : Perm (Fin 6))
    (hcomm : ∀ i : Fin 5, g * k6Matching i * g⁻¹ = k6Matching i) : g = 1 := by
  have hmul : ∀ i : Fin 5, ∀ x : Fin 6, g (k6Matching i x) = k6Matching i (g x) := by
    intro i x
    have h1 : g * k6Matching i = k6Matching i * g := by
      have := congrArg (fun π => π * g) (hcomm i)
      simpa [mul_assoc] using this
    simpa [Perm.mul_apply] using congrArg (fun π : Perm (Fin 6) => π x) h1
  have h1 : g 1 = k6Matching 0 (g 0) := by
    have := hmul 0 0; rwa [show k6Matching 0 0 = 1 by decide] at this
  have h2 : g 2 = k6Matching 1 (g 0) := by
    have := hmul 1 0; rwa [show k6Matching 1 0 = 2 by decide] at this
  have h3 : g 3 = k6Matching 2 (g 0) := by
    have := hmul 2 0; rwa [show k6Matching 2 0 = 3 by decide] at this
  have h4 : g 4 = k6Matching 3 (g 0) := by
    have := hmul 3 0; rwa [show k6Matching 3 0 = 4 by decide] at this
  have h5 : g 5 = k6Matching 4 (g 0) := by
    have := hmul 4 0; rwa [show k6Matching 4 0 = 5 by decide] at this
  have hc01 := hmul 0 2
  have hc10 := hmul 1 1
  rw [show k6Matching 0 2 = 4 by decide, h4, h2] at hc01
  rw [show k6Matching 1 1 = 5 by decide, h5, h1] at hc10
  generalize h0 : g 0 = v
  rw [h0] at h1 h2 h3 h4 h5 hc01 hc10
  fin_cases v
  · ext x
    fin_cases x
    · exact congrArg Fin.val h0
    · exact congrArg Fin.val (h1.trans (by decide))
    · exact congrArg Fin.val (h2.trans (by decide))
    · exact congrArg Fin.val (h3.trans (by decide))
    · exact congrArg Fin.val (h4.trans (by decide))
    · exact congrArg Fin.val (h5.trans (by decide))
  · exact absurd hc10 (by decide)
  · exact absurd hc01 (by decide)
  · exact absurd hc01 (by decide)
  · exact absurd hc01 (by decide)
  · exact absurd hc01 (by decide)

/-- Explicit isomorphism `(singleCycleTriple 6 4 4 5 _).monodromyGroup ≃* Perm (Fin 5)` induced by
the conjugation action on the 5-matching 1-factorization `k6Matching` of `K₆`. -/
noncomputable def monodromyGroupSingleCycleTriple6445MulEquiv :
    (singleCycleTriple 6 4 4 5 isGenusZeroSingleCycleData_6_4_4_5).monodromyGroup ≃*
      Perm (Fin 5) := by
  set s := singleCycleTriple 6 4 4 5 isGenusZeroSingleCycleData_6_4_4_5
  let π0 : Perm (Fin 5) := swap 0 3 * swap 0 2 * swap 0 1
  let π1 : Perm (Fin 5) := swap 1 4 * swap 1 3 * swap 1 2
  have h0 : ∀ x : Fin 6, s.σ0 x = (![1, 5, 2, 3, 0, 4] : Fin 6 → Fin 6) x := fun x => by
    fin_cases x <;> simp [s, singleCycleTriple_σ0_apply]
  have h1 : ∀ x : Fin 6, s.σ1 x = (![0, 1, 3, 4, 5, 2] : Fin 6 → Fin 6) x := fun x => by
    fin_cases x <;> simp [s, singleCycleTriple_σ1_apply]
  have hs0 : ∀ i : Fin 5, s.σ0 * k6Matching i * s.σ0⁻¹ = k6Matching (π0 i) := by
    intro i
    have hmul : s.σ0 * k6Matching i = k6Matching (π0 i) * s.σ0 := by
      ext x; simp only [Perm.mul_apply, h0]; fin_cases i <;> fin_cases x <;> decide
    rw [hmul]; group
  have hs1 : ∀ i : Fin 5, s.σ1 * k6Matching i * s.σ1⁻¹ = k6Matching (π1 i) := by
    intro i
    have hmul : s.σ1 * k6Matching i = k6Matching (π1 i) * s.σ1 := by
      ext x; simp only [Perm.mul_apply, h1]; fin_cases i <;> fin_cases x <;> decide
    rw [hmul]; group
  -- Every element `g ∈ s.monodromyGroup` permutes `{k6Matching i}` by conjugation.
  let P : Subgroup (Perm (Fin 6)) :=
    { carrier := {g : Perm (Fin 6) |
        ∃ π : Perm (Fin 5), ∀ i, g * k6Matching i * g⁻¹ = k6Matching (π i)}
      one_mem' := ⟨1, fun i => by simp⟩
      mul_mem' := fun {a b} ⟨πa, ha⟩ ⟨πb, hb⟩ => ⟨πa * πb, fun i => by
        calc
          (a * b) * k6Matching i * (a * b)⁻¹ = a * (b * k6Matching i * b⁻¹) * a⁻¹ := by group
          _ = a * k6Matching (πb i) * a⁻¹ := by rw [hb]
          _ = k6Matching ((πa * πb) i) := by rw [ha, Perm.mul_apply]⟩
      inv_mem' := fun {a} ⟨πa, ha⟩ => ⟨πa⁻¹, fun i => by
        have h := ha (πa⁻¹ i)
        have hπ : πa (πa⁻¹ i) = i := πa.apply_symm_apply i
        rw [hπ] at h
        calc
          a⁻¹ * k6Matching i * a⁻¹⁻¹ = a⁻¹ * (a * k6Matching (πa⁻¹ i) * a⁻¹) * a := by
            rw [h, inv_inv]
          _ = k6Matching (πa⁻¹ i) := by group⟩ }
  have hleP : s.monodromyGroup ≤ P := by
    rw [← s.closure_pair_eq_monodromyGroup, closure_le]
    rintro g (rfl | rfl)
    · exact ⟨π0, hs0⟩
    · exact ⟨π1, hs1⟩
  have huniq : ∀ g : s.monodromyGroup,
      ∃! π : Perm (Fin 5), ∀ i, (g : Perm (Fin 6)) * k6Matching i * (g : Perm (Fin 6))⁻¹ =
        k6Matching (π i) := by
    intro g
    obtain ⟨π, hπ⟩ := hleP g.2
    refine ⟨π, hπ, fun π' hπ' =>
      Equiv.ext fun i => k6Matching_injective ((hπ' i).symm.trans (hπ i))⟩
  let φ_fun : s.monodromyGroup → Perm (Fin 5) := fun g => Classical.choose (huniq g)
  have hφ_spec : ∀ (g : s.monodromyGroup) (i : Fin 5),
      (g : Perm (Fin 6)) * k6Matching i * (g : Perm (Fin 6))⁻¹ = k6Matching (φ_fun g i) :=
    fun g => (Classical.choose_spec (huniq g)).1
  let φ : s.monodromyGroup →* Perm (Fin 5) :=
    { toFun := φ_fun
      map_one' := Equiv.ext fun i => k6Matching_injective (by simpa using (hφ_spec 1 i).symm)
      map_mul' := fun a b => Equiv.ext fun i => k6Matching_injective <| by
        have hab := (hφ_spec (a * b) i).symm
        calc
          k6Matching (φ_fun (a * b) i) =
              ((a : Perm (Fin 6)) * b) * k6Matching i * ((a : Perm (Fin 6)) * b)⁻¹ := hab
          _ = (a : Perm (Fin 6)) * ((b : Perm (Fin 6)) * k6Matching i * (b : Perm (Fin 6))⁻¹) *
                (a : Perm (Fin 6))⁻¹ := by group
          _ = (a : Perm (Fin 6)) * k6Matching (φ_fun b i) * (a : Perm (Fin 6))⁻¹ := by
                rw [hφ_spec b i]
          _ = k6Matching ((φ_fun a * φ_fun b) i) := by rw [hφ_spec a, Perm.mul_apply] }
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    intro g hg
    apply Subtype.ext
    refine k6Matching_centralizer_eq_one g.1 fun i => ?_
    have hgi : φ_fun g i = i := congrArg (fun π : Perm (Fin 5) => π i) hg
    simpa [hgi] using hφ_spec g i
  have hφ0 : φ ⟨s.σ0, s.σ0_mem_monodromyGroup⟩ = π0 :=
    Equiv.ext fun i => k6Matching_injective ((hφ_spec ⟨s.σ0, s.σ0_mem_monodromyGroup⟩ i).symm.trans
      (hs0 i))
  have hφ1 : φ ⟨s.σ1, s.σ1_mem_monodromyGroup⟩ = π1 :=
    Equiv.ext fun i => k6Matching_injective ((hφ_spec ⟨s.σ1, s.σ1_mem_monodromyGroup⟩ i).symm.trans
      (hs1 i))
  -- `range φ` contains a 5-cycle `πinf = (π1 * π0)⁻¹`, a 3-cycle `π0 * π1⁻¹`, and an odd 4-cycle
  -- `π0`, so `range φ = ⊤`.
  have hφ_surj : Function.Surjective φ := by
    rw [← MonoidHom.range_eq_top]
    have hπ0_mem : π0 ∈ φ.range := ⟨⟨s.σ0, s.σ0_mem_monodromyGroup⟩, hφ0⟩
    have hπ1_mem : π1 ∈ φ.range := ⟨⟨s.σ1, s.σ1_mem_monodromyGroup⟩, hφ1⟩
    have h5_mem : (π1 * π0)⁻¹ ∈ φ.range := inv_mem (mul_mem hπ1_mem hπ0_mem)
    have htrans : IsPretransitive φ.range (Fin 5) := by
      refine ⟨fun x y => ?_⟩
      have horb : ∀ z : Fin 5, ∃ k : ℕ, (((π1 * π0)⁻¹ : Perm (Fin 5)) ^ k) 0 = z := by
        intro z
        fin_cases z
        · exact ⟨0, by decide⟩
        · exact ⟨2, by decide⟩
        · exact ⟨4, by decide⟩
        · exact ⟨1, by decide⟩
        · exact ⟨3, by decide⟩
      obtain ⟨kx, hkx⟩ := horb x
      obtain ⟨ky, hky⟩ := horb y
      refine ⟨⟨((π1 * π0)⁻¹) ^ ky * (((π1 * π0)⁻¹) ^ kx)⁻¹,
        mul_mem (pow_mem h5_mem ky) (inv_mem (pow_mem h5_mem kx))⟩, ?_⟩
      change (((π1 * π0)⁻¹) ^ ky * (((π1 * π0)⁻¹) ^ kx)⁻¹) x = y
      rw [← hkx, ← Perm.mul_apply, mul_assoc, inv_mul_cancel, mul_one, hky]
    have hprim : IsPreprimitive φ.range (Fin 5) :=
      IsPreprimitive.of_prime_card (by simpa using Nat.prime_five)
    have h3_mem : π0 * π1⁻¹ ∈ φ.range := mul_mem hπ0_mem (inv_mem hπ1_mem)
    have h3c : (π0 * π1⁻¹).IsThreeCycle :=
      card_support_eq_three_iff.mp (by decide)
    have halt : alternatingGroup (Fin 5) ≤ φ.range :=
      alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hprim h3c h3_mem
    have hsign0 : Perm.sign π0 = -1 := by decide
    rw [eq_top_iff]
    intro σ _
    rcases Int.units_eq_one_or (Perm.sign σ) with h1' | hm1
    · exact halt (mem_alternatingGroup.mpr h1')
    · have hprod : π0⁻¹ * σ ∈ alternatingGroup (Fin 5) := by
        rw [mem_alternatingGroup, map_mul, map_inv, hsign0, hm1]; decide
      have := mul_mem hπ0_mem (halt hprod)
      simpa [mul_assoc] using this
  exact MulEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩

/-- For type `(6; 4, 4, 5)`, the monodromy group has order `120 = 5!`. -/
theorem card_monodromyGroup_singleCycleTriple_6_4_4_5 :
    Nat.card (singleCycleTriple 6 4 4 5 isGenusZeroSingleCycleData_6_4_4_5).monodromyGroup =
      120 := by
  rw [Nat.card_congr monodromyGroupSingleCycleTriple6445MulEquiv.toEquiv, Nat.card_perm,
    Nat.card_eq_fintype_card, Fintype.card_fin]
  decide

/-- For type `(6; 4, 4, 5)`, `alternatingGroup (Fin 6)` (of order `360`) is NOT contained in the
monodromy group (of order `120`). -/
theorem not_alternatingGroup_le_monodromyGroup_singleCycleTriple_6_4_4_5 :
    ¬ alternatingGroup (Fin 6) ≤
      (singleCycleTriple 6 4 4 5 isGenusZeroSingleCycleData_6_4_4_5).monodromyGroup := by
  intro hle
  have hdvd := Subgroup.card_dvd_of_le hle
  rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin,
    card_monodromyGroup_singleCycleTriple_6_4_4_5] at hdvd
  norm_num [Nat.factorial] at hdvd

/-- For type `(6; 4, 4, 5)`, the normal closure of `iteratedCommutator` does not equal
`alternatingGroup (Fin 6)`. -/
theorem iteratedCommutatorNormalClosure_singleCycleTriple_6_4_4_5_ne :
    (singleCycleTriple 6 4 4 5 isGenusZeroSingleCycleData_6_4_4_5).iteratedCommutatorNormalClosure ≠
      alternatingGroup (Fin 6) := by
  intro heq
  apply not_alternatingGroup_le_monodromyGroup_singleCycleTriple_6_4_4_5
  rw [← heq]
  exact (singleCycleTriple 6 4 4 5
    isGenusZeroSingleCycleData_6_4_4_5).iteratedCommutatorNormalClosure_le_monodromyGroup

/-! ### Witness 4: Connected imprimitive non-single-cycle triple -/

/-- The degree-4 connected triple `ofTwo (finRotate 4) (finRotate 4)` (whose third component
`σinf = (0 2)(1 3)` is a product of two disjoint transpositions, hence not a single cycle) preserves
the nontrivial block `{0, 2}` and is therefore NOT primitive. -/
theorem not_isPrimitive_ofTwo_finRotate_four :
    (ofTwo (finRotate 4) (finRotate 4)).IsConnected ∧
      ¬ (ofTwo (finRotate 4) (finRotate 4)).IsPrimitive := by
  set t := ofTwo (finRotate 4) (finRotate 4)
  constructor
  · rw [isConnected_iff]
    refine ⟨by omega, ⟨fun x y => ?_⟩⟩
    have horb : ∀ z : Fin 4, ∃ k : ℕ, (finRotate 4 ^ k) 0 = z := by
      intro z; fin_cases z
      · exact ⟨0, by decide⟩
      · exact ⟨1, by decide⟩
      · exact ⟨2, by decide⟩
      · exact ⟨3, by decide⟩
    obtain ⟨kx, hkx⟩ := horb x
    obtain ⟨ky, hky⟩ := horb y
    have hmem : finRotate 4 ∈ t.monodromyGroup := t.σ0_mem_monodromyGroup
    refine ⟨⟨finRotate 4 ^ ky * (finRotate 4 ^ kx)⁻¹,
      mul_mem (pow_mem hmem ky) (inv_mem (pow_mem hmem kx))⟩, ?_⟩
    change (finRotate 4 ^ ky * (finRotate 4 ^ kx)⁻¹) x = y
    rw [← hkx, ← Perm.mul_apply, mul_assoc, inv_mul_cancel, mul_one, hky]
  · intro hprim
    rw [isPrimitive_iff] at hprim
    let B : Set (Fin 4) := {0, 2}
    let C : Set (Fin 4) := {1, 3}
    have hBC_disj : Disjoint C B := by
      rw [Set.disjoint_left]
      intro x hxC hxB
      simp only [B, C, Set.mem_insert_iff, Set.mem_singleton_iff] at hxC hxB
      rcases hxC with rfl | rfl <;> rcases hxB with h | h <;> exact absurd h (by decide)
    have hrotB : finRotate 4 • B = C := by
      ext x
      simp only [B, C, Set.mem_smul_set, Set.mem_insert_iff, Set.mem_singleton_iff, Perm.smul_def]
      fin_cases x <;> decide
    have hrotC : finRotate 4 • C = B := by
      ext x
      simp only [B, C, Set.mem_smul_set, Set.mem_insert_iff, Set.mem_singleton_iff, Perm.smul_def]
      fin_cases x <;> decide
    have hrotinvB : (finRotate 4)⁻¹ • B = C := by
      rw [← hrotC, inv_smul_smul]
    have hrotinvC : (finRotate 4)⁻¹ • C = B := by
      rw [← hrotB, inv_smul_smul]
    have hB : IsBlock t.monodromyGroup B := by
      rw [isBlock_iff_smul_eq_or_disjoint]
      intro g
      have hg_zpow : (g : Perm (Fin 4)) ∈ Subgroup.zpowers (finRotate 4) := by
        have hle : t.monodromyGroup ≤ Subgroup.zpowers (finRotate 4) := by
          rw [← t.closure_pair_eq_monodromyGroup, closure_le]
          rintro σ (rfl | rfl) <;> exact mem_zpowers _
        exact hle g.2
      rcases mem_zpowers_iff.mp hg_zpow with ⟨k, hk⟩
      have hact : ∀ r : ℤ, (finRotate 4 ^ r) • B = B ∨ (finRotate 4 ^ r) • B = C := by
        intro r
        induction r using Int.induction_on with
        | zero => left; simp
        | succ n ih =>
          have hadd : (n : ℤ) + 1 = 1 + (n : ℤ) := by ring
          rw [hadd, zpow_add, zpow_one, mul_smul]
          rcases ih with hB' | hC'
          · right; rw [hB', hrotB]
          · left; rw [hC', hrotC]
        | pred n ih =>
          have hsub : -(n : ℤ) - 1 = (-1) + (-(n : ℤ)) := by ring
          rw [hsub, zpow_add, zpow_neg_one, mul_smul]
          rcases ih with hB' | hC'
          · right; rw [hB', hrotinvB]
          · left; rw [hC', hrotinvC]
      have hsmul : g • B = (finRotate 4 ^ k) • B := by
        ext x; simp [Subgroup.smul_def, hk]
      rw [hsmul]
      rcases hact k with hB' | hC'
      · exact Or.inl hB'
      · rw [hC']; exact Or.inr hBC_disj
    rcases hprim.isTrivialBlock_of_isBlock hB with hsub | huniv
    · have := hsub (by simp [B] : (0 : Fin 4) ∈ B) (by simp [B] : (2 : Fin 4) ∈ B)
      exact absurd this (by decide)
    · have : (1 : Fin 4) ∈ B := by rw [huniv]; trivial
      simp [B] at this

end PermutationTriple

end TauCeti
